(* Piece base-diverge-guard: CQL's divergence warning, the check that
   refuses an input before saturation starts.
   CQL's checkTermination (InitialAlgebra.java), called from the main
   constructor of InitialAlgebra after the entity-side collage `zzz` is
   built and before the decider is built and saturation runs:
     skip when diverge_warn is false, or the schema has more foreign keys
     than diverge_limit, or there are no generators, or the schema has
     any equation, or `zzz` has any equation;
     otherwise add each foreign key  src -> tgt  of the schema, in the
     schema's order, as the edge  tgt -> src  of a DAG; refuse as soon as
     an edge cannot be added because it would close a cycle.
   Also here: the two options (defaults, the reading of diverge_warn
   from text, an instance literal's options laid over the program's),
   and saturation of an instance literal with the check run first.
   Not here: saturation itself (base_saturate.v), zzz.validate(), every
   other instance check, the reading of an integer from text, the
   interpret_as_algebra route (which never reaches InitialAlgebra), and
   whether other operations (Sigma,...) run the check.
   Sources: CQL InitialAlgebra.java
   checkTermination and the five-argument constructor, DAG.java,
   CqlOptions.java, InstExpRaw.java, CqlHelp.java.*)

From Stdlib Require Import List PeanoNat ZArith String Ascii.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate.

(* ------------------------------------------------------------------ *)
(* CQL's message.                                                      *)
(* ------------------------------------------------------------------ *)

(* The text of the RuntimeException thrown by checkTermination. It does
   not name a foreign key. *)
Definition diverge_message : string :=
  "An instance with a cyclic schema, generators, and no equations may diverge.  Set diverge_warn=false to continue.  This warning may be the benign consequence of theory simplification; consider prover_simplify_max = 0 as well."%string.

(* ------------------------------------------------------------------ *)
(* The two options.                                                    *)
(* ------------------------------------------------------------------ *)

(* dv_warn   the option diverge_warn   (CQL: a Boolean)
   dv_limit  the option diverge_limit  (CQL: an Integer; any value,
             negative ones included) *)
Record diverge_opts : Type := mk_diverge_opts {
  dv_warn  : bool;
  dv_limit : Z
}.

(* CqlOptions.getDefault: `case diverge_limit -> 32;`
   `case diverge_warn -> true;`. *)
Definition diverge_opts_default : diverge_opts :=
  mk_diverge_opts true 32%Z.

(* The result of reading an option's text: the value, or the text that
   is neither (CQL: "In..., neither true nor false: " + s). *)
Inductive opt_read (A : Type) : Type :=
| or_ok (a : A)
| or_bad (text : string).

Arguments or_ok {A} a.
Arguments or_bad {A} text.

(* Lower case of one ASCII character: 'A'..'Z' to 'a'..'z', every other
   character unchanged. *)
Definition ascii_lower (c : ascii) : ascii :=
  let n := nat_of_ascii c in
  if andb (Nat.leb 65 n) (Nat.leb n 90) then ascii_of_nat (n + 32)
  else c.

Fixpoint string_lower (s : string) : string :=
  match s with
  | EmptyString => EmptyString
  | String c s' => String (ascii_lower c) (string_lower s')
  end.

(* CqlOption.getBoolean: the text lower-cased; "true" gives true,
   "false" gives false, anything else is refused. *)
Definition read_bool_option (s : string) : opt_read bool :=
  let l := string_lower s in
  if String.eqb l "true"%string then or_ok true
  else if String.eqb l "false"%string then or_ok false
  else or_bad s.

(* One option's value: the instance literal's if it sets the option,
   else the program's `options` block's if it sets it, else the default.
   CQL: new CqlOptions(map, defaults) puts each key of the map over a
   copy of the defaults; the literal's map is laid over env.defaults,
   which is the program's map laid over CqlOptions.initialOptions (no
   entries); getOrDefault falls back to getDefault. *)
Definition layer_option {A : Type} (lit prog : option A) (dflt : A) : A :=
  match lit with
  | Some a => a
  | None => match prog with Some a => a | None => dflt end
  end.

(* The two options in force for an instance literal.
     prog_warn, lit_warn    the text given for diverge_warn in the
                            program's options block and in the literal's
                            options, if any
     prog_limit, lit_limit  the integer given for diverge_limit there,
                            if any (already read as an integer)
   A diverge_warn text that is neither true nor false is refused; the
   program's is read first (the Program is built before any literal is
   evaluated). *)
Definition diverge_opts_of
    (prog_warn : option string) (prog_limit : option Z)
    (lit_warn : option string) (lit_limit : option Z)
  : opt_read diverge_opts :=
  let read (o : option string) : opt_read (option bool) :=
    match o with
    | None => or_ok None
    | Some s =>
        match read_bool_option s with
        | or_ok b => or_ok (Some b)
        | or_bad t => or_bad t
        end
    end in
  match read prog_warn with
  | or_bad t => or_bad t
  | or_ok pw =>
      match read lit_warn with
      | or_bad t => or_bad t
      | or_ok lw =>
          or_ok (mk_diverge_opts
                   (layer_option lw pw (dv_warn diverge_opts_default))
                   (layer_option lit_limit prog_limit
                      (dv_limit diverge_opts_default)))
      end
  end.

(* ------------------------------------------------------------------ *)
(* CQL's DAG: addEdge and hasPath.                                     *)
(* ------------------------------------------------------------------ *)

Section Dag.

  Variable En : Type.
  Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.

  (* The DAG's edges so far, each (origin, target), newest first.
     CQL: fOut. (fIn and the vertices added with a null value do not
     change any answer of hasPath.) *)
  Definition dag : Type := list (En * En).

  Fixpoint en_mem (x : En) (l : list En) : bool :=
    match l with
    | [] => false
    | y :: l' => if En_eq_dec x y then true else en_mem x l'
    end.

  (* The targets of the edges out of x. *)
  Definition dag_succs (g : dag) (x : En) : list En :=
    map snd (filter (fun e => if En_eq_dec (fst e) x then true else false) g).

  (* The vertices of l not in seen, each once, in order. *)
  Fixpoint new_vertices (seen l : list En) : list En :=
    match l with
    | [] => []
    | x :: l' =>
        if en_mem x seen then new_vertices seen l'
        else x :: new_vertices (x :: seen) l'
    end.

  (* Breadth-first search: at most n rounds, each adding the vertices one
     edge away from the last round's new ones. Returns every vertex
     found. *)
  Fixpoint dag_reach (n : nat) (g : dag) (seen frontier : list En)
    : list En :=
    match n with
    | O => seen
    | S n' =>
        match new_vertices seen (flat_map (dag_succs g) frontier) with
        | [] => seen
        | next => dag_reach n' g (seen ++ next) next
        end
    end.

  (* CQL: hasPath(start, end): true when start equals end, or a path of
     edges leads from start to end. The search is given as many rounds
     as there are edges, which is enough (a shortest path uses each
     edge at most once). *)
  Definition dag_has_path (g : dag) (start stop : En) : bool :=
    en_mem stop (dag_reach (List.length g) g [start] [start]).

  (* CQL: addEdge(origin, target): refused (None) when
     hasPath(target, origin); else the edge is added. *)
  Definition dag_add_edge (g : dag) (origin target : En) : option dag :=
    if dag_has_path g target origin then None
    else Some ((origin, target) :: g).

  (* A path in g from a to b, of any length, the empty path included. *)
  Inductive dag_path (g : dag) : En -> En -> Prop :=
  | dp_refl a : dag_path g a a
  | dp_step a b c : In (a, b) g -> dag_path g b c -> dag_path g a c.

End Dag.

Arguments dag En : clear implicits.
Arguments en_mem {En} En_eq_dec x l.
Arguments dag_succs {En} En_eq_dec g x.
Arguments new_vertices {En} En_eq_dec seen l.
Arguments dag_reach {En} En_eq_dec n g seen frontier.
Arguments dag_has_path {En} En_eq_dec g start stop.
Arguments dag_add_edge {En} En_eq_dec g origin target.
Arguments dag_path {En} g _ _.
Arguments dp_refl {En g} a.
Arguments dp_step {En g} a b c _ _.

(* ------------------------------------------------------------------ *)
(* The check.                                                          *)
(* ------------------------------------------------------------------ *)

Section Guard.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.

  Local Abbreviation sch := (schema V Ty En Sym Fk Att Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).

  (* What the check says.
       dv_ok              no refusal: the check was skipped, or every
                          foreign key's edge was added
       dv_may_diverge fk  refused (CQL throws diverge_message); fk is
                          the foreign key whose edge could not be added,
                          the first in the schema's order *)
  Inductive diverge_verdict : Type :=
  | dv_ok
  | dv_may_diverge (fk : Fk).

  (* The schema's foreign keys, each once, in the order CQL iterates
     c.fks.entrySet(): first entry of a key counts. *)
  Definition sch_fk_map (c : sch) : list (Fk * (En * En)) :=
    first_keys Fk_eq_dec (sch_fks c).

  (* The loop of checkTermination: for each foreign key
     fk: src -> tgt, in order, dag.addEdge(tgt, src). *)
  Fixpoint add_fk_edges (g : dag En) (fks : list (Fk * (En * En)))
    : diverge_verdict :=
    match fks with
    | [] => dv_ok
    | (fk, (src, tgt)) :: rest =>
        match dag_add_edge En_eq_dec g tgt src with
        | None => dv_may_diverge fk
        | Some g' => add_fk_edges g' rest
        end
    end.

  (* Does the schema have an equation?  CQL: c.eqs.size() > 0. *)
  Definition sch_has_eqs (c : sch) : bool :=
    match sch_eqs c with
    | [] => false
    | _ :: _ => true
    end.

  (* CQL: checkTermination(c, genSize, eqSize, check, limit).
     Skipped (dv_ok) when
       !check || c.fks.size() > limit || genSize == 0
       || c.eqs.size() > 0 || eqSize > 0. *)
  Definition check_termination (c : sch) (gen_size eq_size : nat)
      (check : bool) (limit : Z) : diverge_verdict :=
    if negb check then dv_ok
    else if Z.gtb (Z.of_nat (List.length (sch_fk_map c))) limit then dv_ok
    else if Nat.eqb gen_size 0 then dv_ok
    else if sch_has_eqs c then dv_ok
    else if Nat.ltb 0 eq_size then dv_ok
    else add_fk_edges [] (sch_fk_map c).

  (* The check as InitialAlgebra's main constructor runs it, on the
     schema sc and the collage C it is given: build `zzz` (base-saturate's
     sat_en_collage; a variable where hasTypeType looks stops the work
     there, before the check, as in CQL), then
     checkTermination(schema, zzz.gens().size(), zzz.eqs().size(),
                      diverge_warn, diverge_limit). *)
  Definition diverge_guard (o : diverge_opts) (sc : sch) (C : col)
    : sat_run V Ty En Sym Fk Att Gen Sk Obj diverge_verdict :=
    match sat_en_collage sc C with
    | run_stop w => run_stop w
    | run_ok zzz =>
        run_ok (check_termination sc
                  (List.length (first_keys Gen_eq_dec (col_gens zzz)))
                  (List.length (col_eqs zzz))
                  (dv_warn o) (dv_limit o))
    end.

  (* Saturation with the check run first: refused by the check, or the
     result of saturation (base_saturate.v). *)
  Inductive guarded_run (A : Type) : Type :=
  | gr_may_diverge (fk : Fk)
  | gr_run (r : sat_run V Ty En Sym Fk Att Gen Sk Obj A).

  Arguments gr_may_diverge {A} fk.
  Arguments gr_run {A} r.

  Definition saturate_guarded
      (o : diverge_opts)
      (d : decider V Ty En Sym Fk Att Gen Sk Obj col)
      (fuel : nat) (sc : sch) (C : col)
    : guarded_run (sat_tables V Ty En Sym Fk Att Gen Sk Obj) :=
    match diverge_guard o sc C with
    | run_stop w => gr_run (run_stop w)
    | run_ok (dv_may_diverge fk) => gr_may_diverge fk
    | run_ok dv_ok =>
        gr_run (saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C)
    end.

  (* An instance literal: its schema and its collage, as
     InstExpRaw.eval0 hands them to InitialAlgebra, with the options in
     force for it (diverge_opts_of). *)
  Definition saturate_inst_guarded
      (o : diverge_opts)
      (d : decider V Ty En Sym Fk Att Gen Sk Obj col)
      (fuel : nat) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : guarded_run (sat_tables V Ty En Sym Fk Att Gen Sk Obj) :=
    saturate_guarded o d fuel (inst_sch I) (inst_collage I).

  (* ---------------------------------------------------------------- *)
  (* What the check means.                                             *)
  (* ---------------------------------------------------------------- *)

  (* The schema's foreign-key graph: an edge src -> tgt for each
     foreign key fk: src -> tgt. *)
  Definition fk_edges (c : sch) : list (En * En) :=
    map snd (sch_fk_map c).

  (* The foreign keys form a cycle: some foreign key fk: src -> tgt
     with a path (possibly empty) back from tgt to src. A foreign key
     from an entity to itself is a cycle. *)
  Definition fk_cyclic (c : sch) : Prop :=
    exists fk src tgt,
      In (fk, (src, tgt)) (sch_fk_map c) /\ dag_path (fk_edges c) tgt src.

  (* When the check refuses, as CqlHelp and the code describe it. *)
  Definition diverge_refuses (c : sch) (gen_size eq_size : nat)
      (check : bool) (limit : Z) : Prop :=
    check = true
    /\ (Z.of_nat (List.length (sch_fk_map c)) <= limit)%Z
    /\ gen_size <> 0
    /\ sch_eqs c = []
    /\ eq_size = 0
    /\ fk_cyclic c.

End Guard.

Arguments diverge_verdict Fk : clear implicits.
Arguments dv_ok {Fk}.
Arguments dv_may_diverge {Fk} fk.
Arguments sch_fk_map {V Ty En Sym Fk Att Obj} Fk_eq_dec c.
Arguments add_fk_edges {En Fk} En_eq_dec g fks.
Arguments sch_has_eqs {V Ty En Sym Fk Att Obj} c.
Arguments check_termination {V Ty En Sym Fk Att Obj} En_eq_dec Fk_eq_dec
  c gen_size eq_size check limit.
Arguments diverge_guard {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec Fk_eq_dec
  Gen_eq_dec o sc C.
Arguments guarded_run V Ty En Sym Fk Att Gen Sk Obj A : clear implicits.
Arguments gr_may_diverge {V Ty En Sym Fk Att Gen Sk Obj A} fk.
Arguments gr_run {V Ty En Sym Fk Att Gen Sk Obj A} r.
Arguments saturate_guarded {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec
  Fk_eq_dec Gen_eq_dec o d fuel sc C.
Arguments saturate_inst_guarded {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec
  Fk_eq_dec Gen_eq_dec o d fuel I.
Arguments fk_edges {V Ty En Sym Fk Att Obj} Fk_eq_dec c.
Arguments fk_cyclic {V Ty En Sym Fk Att Obj} Fk_eq_dec c.
Arguments diverge_refuses {V Ty En Sym Fk Att Obj} Fk_eq_dec
  c gen_size eq_size check limit.

(* ------------------------------------------------------------------ *)
(* Statements only; proofs in Proofs/base_diverge_guard.v.             *)
(* ------------------------------------------------------------------ *)

(* hasPath: the search finds exactly the vertices a path reaches. *)
Definition dag_has_path_correct : Prop :=
  forall (En : Type) (En_eq_dec : forall x y : En, {x = y} + {x <> y})
         (g : dag En) (a b : En),
    dag_has_path En_eq_dec g a b = true <-> dag_path g a b.

(* The check refuses exactly when it applies and the foreign keys form a
   cycle; the order in which they are added does not matter. *)
Definition check_termination_correct : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (En_eq_dec : forall x y : En, {x = y} + {x <> y})
         (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
         (c : schema V Ty En Sym Fk Att Obj)
         (gen_size eq_size : nat) (check : bool) (limit : Z),
    (exists fk, check_termination En_eq_dec Fk_eq_dec c gen_size eq_size
                                  check limit = dv_may_diverge fk)
    <-> diverge_refuses Fk_eq_dec c gen_size eq_size check limit.

(* The foreign key a refusal names lies on a cycle. *)
Definition check_termination_fk_on_cycle : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (En_eq_dec : forall x y : En, {x = y} + {x <> y})
         (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
         (c : schema V Ty En Sym Fk Att Obj)
         (gen_size eq_size : nat) (check : bool) (limit : Z) (fk : Fk),
    check_termination En_eq_dec Fk_eq_dec c gen_size eq_size check limit
      = dv_may_diverge fk ->
    exists src tgt,
      In (fk, (src, tgt)) (sch_fk_map Fk_eq_dec c)
      /\ dag_path (fk_edges Fk_eq_dec c) tgt src.

(* When the check passes, the guarded run is saturation's own run. *)
Definition saturate_guarded_passes : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (sc : schema V Ty En Sym Fk Att Obj)
         (C : collage V Ty En Sym Fk Att Gen Sk Obj),
    diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec o sc C = run_ok dv_ok ->
    saturate_guarded En_eq_dec Fk_eq_dec Gen_eq_dec o d fuel sc C
      = gr_run (saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C).
