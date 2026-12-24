(* Piece base-instance-check: reject an ill-formed instance presentation.
   The checks CQL makes on a literal instance presentation (base_instance.v)
   before any decider or saturation runs, as a function that answers "ok"
   or the reason for refusing, and what "well formed" means, stated
   without computing anything.
   What is checked, in this order:
     1. the generators in order; for each: its entity is a declared
        entity of the schema, then the generator is not already given a
        different entity (CQL: the generators loop of InstExpRaw.eval0,
        sort test then col.gens().put, whose NiceMap refuses
        "Conflict on x, was E now is F");
     2. the labelled nulls in order; for each: its type is a declared type
        of the typeside, then the null is not already given a different
        type (same loop, col.sks().put);
     3. the equations in order; for each: the left side has a sort, the
        right side has a sort, both in the EMPTY contexts (CQL: equations
        are read with an empty variable map and typed by Instance.type,
        that is Term.type with two empty maps, here term_type of
        base_term_type.v); the two sorts are the same (CQL:
        RawTerm.infer1x, and Instance.validateNoTalg "lhs sort is... but
        rhs sort is...").
   A name may be both a generator and a labelled null: they are two
   separate maps in CQL and two separate lists here, and this check does
   not compare them. In CQL the shared name matters once an equation
   uses it: an equation with two readings is refused while reading the
   text ("Cannot infer a unique well-sorted term"); that is row
   base-instance-read, not this check.
   Not here: the schema's own check (base-schema-check), diverge_warn
   (base-diverge-guard), require_consistency (base-consistency), anything
   that runs the decider or saturates (base-decide, base-saturate),
   imports, options, interpret_as_algebra.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance.

Section BaseInstanceCheck.

  (* What an instance presentation is built from (see base_instance.v),
     and
       Cls  what an external type is given as its class of values
            (CQL: a String naming a Java class). LEFT OPEN, as in
            base_term_type.v. *)
  Variables V Ty En Sym Fk Att Gen Sk Obj Cls : Type.

  Local Abbreviation IP  := (inst_pres V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation eqn := (inst_eq V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation tm  := (inst_term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (sort Ty En).
  Local Abbreviation reason :=
    (type_reason V Ty En Sym Fk Att Gen Sk Obj Cls).

  (* The external types of the typeside (js.java_tys) and the test of an
     external value against its class. LEFT OPEN: passed in, as for
     base_term_type.v; the typeside record has no field for them. *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  (* What Instance.type hands to Term.type besides the two (empty)
     contexts: the typeside's types and symbols, the external types, the
     schema's entities, attributes and foreign keys, and the
     presentation's generators and labelled nulls. *)
  Definition ic_decls (I : IP) : term_decls Ty En Sym Fk Att Gen Sk Cls :=
    Build_term_decls (ts_sig (sch_ts (inst_sch I))) java_tys
      (sch_ens (inst_sch I)) (sch_atts (inst_sch I)) (sch_fks (inst_sch I))
      (inst_gens I) (inst_sks I).

  (* ---------------------------------------------------------------- *)
  (* Well formed, stated without computing anything.                   *)
  (* ---------------------------------------------------------------- *)

  (* "t is a ground term of sort s over I": t has sort s with no variable
     standing for a type and none standing for an entity. *)
  Definition ic_has_sort (I : IP) (t : tm) (s : srt) : Prop :=
    has_sort obj_test (ic_decls I) [] [] t s.

  (* An equation is well formed when both sides have one and the same
     sort as ground terms. *)
  Definition ic_eq_wf (I : IP) (e : eqn) : Prop :=
    exists s, ic_has_sort I (ieq_lhs e) s /\ ic_has_sort I (ieq_rhs e) s.

  (* An instance presentation is well formed when
     (1) each generator is given one entity;
     (2) each labelled null is given one type;
     (3) every generator's entity is a declared entity of the schema;
     (4) every labelled null's type is a declared type of the typeside;
     (5) every equation is well formed. *)
  Definition inst_wf (I : IP) : Prop :=
    keys_agree (inst_gens I)
    /\ keys_agree (inst_sks I)
    /\ (forall g en, In (g, en) (inst_gens I) -> In en (sch_ens (inst_sch I)))
    /\ (forall k ty, In (k, ty) (inst_sks I) ->
          sig_has_sort (ts_sig (sch_ts (inst_sch I))) ty)
    /\ (forall e, In e (inst_eqs I) -> ic_eq_wf I e).

  (* ---------------------------------------------------------------- *)
  (* Reasons for refusing.                                             *)
  (* ---------------------------------------------------------------- *)

  Inductive inst_error : Type :=
  | ie_gen_entity_undeclared (g : Gen) (en : En)
      (* the generator g is given the entity en, which is not declared *)
  | ie_gen_conflict (g : Gen) (was now : En)
      (* g already has the entity `was` and is given `now` *)
  | ie_sk_type_undeclared (k : Sk) (ty : Ty)
      (* the labelled null k is given the type ty, which is not declared *)
  | ie_sk_conflict (k : Sk) (was now : Ty)
      (* k already has the type `was` and is given `now` *)
  | ie_lhs (e : eqn) (w : tm) (r : reason)
      (* the left side of e has no sort: term_type stops at w for r *)
  | ie_rhs (e : eqn) (w : tm) (r : reason)
      (* the right side of e has no sort: term_type stops at w for r *)
  | ie_sorts_differ (e : eqn) (lhs_sort rhs_sort : srt).
      (* the left side of e has sort lhs_sort, the right side rhs_sort *)

  Inductive inst_check_result : Type :=
  | inst_ok
  | inst_bad (err : inst_error).

  (* When a complaint is true of the presentation I. *)
  Definition inst_error_holds (I : IP) (err : inst_error) : Prop :=
    match err with
    | ie_gen_entity_undeclared g en =>
        In (g, en) (inst_gens I) /\ ~ In en (sch_ens (inst_sch I))
    | ie_gen_conflict g was now =>
        In (g, was) (inst_gens I) /\ In (g, now) (inst_gens I) /\ was <> now
    | ie_sk_type_undeclared k ty =>
        In (k, ty) (inst_sks I)
        /\ ~ sig_has_sort (ts_sig (sch_ts (inst_sch I))) ty
    | ie_sk_conflict k was now =>
        In (k, was) (inst_sks I) /\ In (k, now) (inst_sks I) /\ was <> now
    | ie_lhs e w r =>
        In e (inst_eqs I)
        /\ first_fault obj_test (ic_decls I) [] [] (ieq_lhs e) w r
    | ie_rhs e w r =>
        In e (inst_eqs I)
        /\ first_fault obj_test (ic_decls I) [] [] (ieq_rhs e) w r
    | ie_sorts_differ e l r =>
        In e (inst_eqs I)
        /\ ic_has_sort I (ieq_lhs e) l
        /\ ic_has_sort I (ieq_rhs e) r
        /\ l <> r
    end.

  (* ---------------------------------------------------------------- *)
  (* The check. It needs to compare variables, types, entities,        *)
  (* symbols, foreign keys, attributes, generators and labelled nulls, *)
  (* and the passed-in test of external values; nothing else. Every   *)
  (* loop goes down a list or a term once, so it always ends.          *)
  (* ---------------------------------------------------------------- *)

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.

  (* Step 1: the generators in order, remembering in `seen` the first
     entity given to each. For each entry: the entity must be declared;
     then an entry with the remembered entity is passed over (CQL holds
     the declarations as a set, and NiceMap.put accepts an equal value),
     and one with a different entity is a conflict. *)
  Fixpoint first_bad_gen (ens : list En) (seen gs : list (Gen * En))
    : option inst_error :=
    match gs with
    | [] => None
    | (g, en) :: gs' =>
        if mem_dec En_eq_dec en ens then
          match assoc_lookup Gen_eq_dec g seen with
          | Some en0 =>
              if En_eq_dec en0 en then first_bad_gen ens seen gs'
              else Some (ie_gen_conflict g en0 en)
          | None => first_bad_gen ens ((g, en) :: seen) gs'
          end
        else Some (ie_gen_entity_undeclared g en)
    end.

  (* Step 2: the labelled nulls, in the same way, against the types. *)
  Fixpoint first_bad_sk (tys : list Ty) (seen ks : list (Sk * Ty))
    : option inst_error :=
    match ks with
    | [] => None
    | (k, ty) :: ks' =>
        if mem_dec Ty_eq_dec ty tys then
          match assoc_lookup Sk_eq_dec k seen with
          | Some ty0 =>
              if Ty_eq_dec ty0 ty then first_bad_sk tys seen ks'
              else Some (ie_sk_conflict k ty0 ty)
          | None => first_bad_sk tys ((k, ty) :: seen) ks'
          end
        else Some (ie_sk_type_undeclared k ty)
    end.

  (* The sort of a ground term over I.  CQL: Instance.type, that is
     Term.type with two empty contexts. *)
  Definition ic_type (I : IP) (t : tm)
    : type_result V Ty En Sym Fk Att Gen Sk Obj Cls :=
    term_type obj_test (ic_decls I) [] []
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec t.

  (* Step 3 for one equation: the left side, the right side, then the
     two sorts compared. *)
  Definition check_inst_eq (I : IP) (e : eqn) : option inst_error :=
    match ic_type I (ieq_lhs e) with
    | type_bad w r => Some (ie_lhs e w r)
    | type_ok sl =>
        match ic_type I (ieq_rhs e) with
        | type_bad w r => Some (ie_rhs e w r)
        | type_ok sr =>
            if sort_eqb Ty_eq_dec En_eq_dec sl sr then None
            else Some (ie_sorts_differ e sl sr)
        end
    end.

  (* Step 3, over the equations in order. *)
  Fixpoint first_bad_inst_eq (I : IP) (es : list eqn) : option inst_error :=
    match es with
    | [] => None
    | e :: es' =>
        match check_inst_eq I e with
        | Some err => Some err
        | None => first_bad_inst_eq I es'
        end
    end.

  (* The check: steps 1 to 3. The first complaint is returned. *)
  Definition inst_check (I : IP) : inst_check_result :=
    match first_bad_gen (sch_ens (inst_sch I)) [] (inst_gens I) with
    | Some err => inst_bad err
    | None =>
    match first_bad_sk (sig_sorts (ts_sig (sch_ts (inst_sch I)))) []
                       (inst_sks I) with
    | Some err => inst_bad err
    | None =>
    match first_bad_inst_eq I (inst_eqs I) with
    | Some err => inst_bad err
    | None => inst_ok
    end end end.

End BaseInstanceCheck.

Arguments ic_decls {V Ty En Sym Fk Att Gen Sk Obj Cls} java_tys I.
Arguments ic_has_sort {V Ty En Sym Fk Att Gen Sk Obj Cls} java_tys obj_test I t s.
Arguments ic_eq_wf {V Ty En Sym Fk Att Gen Sk Obj Cls} java_tys obj_test I e.
Arguments inst_wf {V Ty En Sym Fk Att Gen Sk Obj Cls} java_tys obj_test I.
Arguments ie_gen_entity_undeclared {V Ty En Sym Fk Att Gen Sk Obj Cls} g en.
Arguments ie_gen_conflict {V Ty En Sym Fk Att Gen Sk Obj Cls} g was now.
Arguments ie_sk_type_undeclared {V Ty En Sym Fk Att Gen Sk Obj Cls} k ty.
Arguments ie_sk_conflict {V Ty En Sym Fk Att Gen Sk Obj Cls} k was now.
Arguments ie_lhs {V Ty En Sym Fk Att Gen Sk Obj Cls} e w r.
Arguments ie_rhs {V Ty En Sym Fk Att Gen Sk Obj Cls} e w r.
Arguments ie_sorts_differ {V Ty En Sym Fk Att Gen Sk Obj Cls} e lhs_sort rhs_sort.
Arguments inst_ok {V Ty En Sym Fk Att Gen Sk Obj Cls}.
Arguments inst_bad {V Ty En Sym Fk Att Gen Sk Obj Cls} err.
Arguments inst_error_holds {V Ty En Sym Fk Att Gen Sk Obj Cls}
  java_tys obj_test I err.
Arguments first_bad_gen {V Ty En Sym Fk Att Gen Sk Obj Cls}
  En_eq_dec Gen_eq_dec ens seen gs.
Arguments first_bad_sk {V Ty En Sym Fk Att Gen Sk Obj Cls}
  Ty_eq_dec Sk_eq_dec tys seen ks.
Arguments ic_type {V Ty En Sym Fk Att Gen Sk Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
  Gen_eq_dec Sk_eq_dec I t.
Arguments check_inst_eq {V Ty En Sym Fk Att Gen Sk Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
  Gen_eq_dec Sk_eq_dec I e.
Arguments first_bad_inst_eq {V Ty En Sym Fk Att Gen Sk Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
  Gen_eq_dec Sk_eq_dec I es.
Arguments inst_check {V Ty En Sym Fk Att Gen Sk Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
  Gen_eq_dec Sk_eq_dec I.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_instance_check.v). Statements only.   *)
(* ------------------------------------------------------------------ *)

(* The check accepts exactly the well-formed presentations. *)
Definition inst_check_correct : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj),
    inst_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
               Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec I = inst_ok
    <-> inst_wf java_tys obj_test I.

(* A complaint from the check is true of the presentation. *)
Definition inst_check_error_true : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (err : inst_error V Ty En Sym Fk Att Gen Sk Obj Cls),
    inst_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
               Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec I = inst_bad err
    -> inst_error_holds java_tys obj_test I err.

(* In a well-formed presentation the two sides of each equation have one
   sort, and only one: the paper's equation in the context Gamma, with
   Gamma the generators and labelled nulls. *)
Definition inst_wf_eq_sort_unique : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (e : inst_eq V Ty Sym Fk Att Gen Sk Obj),
    inst_wf java_tys obj_test I -> In e (inst_eqs I) ->
    exists s,
      ic_has_sort java_tys obj_test I (ieq_lhs e) s
      /\ ic_has_sort java_tys obj_test I (ieq_rhs e) s
      /\ forall s',
           ic_has_sort java_tys obj_test I (ieq_lhs e) s'
           \/ ic_has_sort java_tys obj_test I (ieq_rhs e) s'
           -> s' = s.

(* Does the term hold a variable anywhere? *)
Definition term_has_var {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : term V Ty Sym Fk Att Gen Sk Obj) : bool :=
  term_fold (fun _ => true) (fun _ _ => false)
            (fun _ bs => existsb (fun b => b) bs)
            (fun _ b => b) (fun _ b => b) (fun _ => false) (fun _ => false) t.

(* A term with a sort in the empty contexts holds no variable: an
   equation side written with a variable, at any depth, is refused. *)
Definition ic_has_sort_ground : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (t : inst_term V Ty Sym Fk Att Gen Sk Obj) (s : sort Ty En),
    ic_has_sort java_tys obj_test I t s -> term_has_var t = false.
