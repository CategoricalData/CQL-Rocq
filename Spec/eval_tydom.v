(* Piece eval-tydom: type-sorted FROM variables, what a type variable
   ranges over.
   Eval of a query Q: S -> T on an instance I (eval_inst.v) refuses a
   block with a FROM variable x: ty of a type ty of S's typeside. This
   file evaluates such blocks the way CQL does by default
   (active_domain = false): x ranges over CQL's model of the type ty
   (Instance.getModel / makeModel, reached through Instance.enOrTy from
   EvalAlgebra.extend):
     - seed: for every external (Java) type ty of the typeside with
       class c, every value of c (TypeSide.enumerate), each at type ty;
       a class whose values cannot be listed is refused ("Cannot
       enumerate"); then, for every generator of I's type algebra, its
       representative (reprT(Sk(y))). The seeds are put into a set
       without asking the decider (Instance.java 211-218): two seeds
       are merged only when they are the same term;
     - then pass after pass, every typeside function symbol applied to
       values already listed, a candidate kept only when I's decider
       says it equals none of the values already listed of its type;
       stop when a pass adds nothing;
     - every type of the typeside is listed together, as CQL does, so a
       type no FROM variable uses can refuse or keep the passes going.
   CQL's loop has no bound. Here it takes a step count, fuel: at most
   fuel passes; when they run out before a pass adds nothing, the run
   stops with "out of steps" and gives no answer.
   The listing is made at the first moment CQL makes it: when a
   type-sorted FROM variable is to be bound and there is at least one
   partial row to extend (CQL calls enOrTy once per partial row). After
   that, as in CQL's trans2 when I.model is set, the image of a FROM
   variable under a target foreign key that is a typeside symbol
   application is replaced by the first listed value the decider says
   it equals (Instance.talgNF).
   Everything else is eval_inst.v's, reused: the WHERE check, binding
   an entity-sorted variable, attributes, and every stop reason of eval.
   The passes are pi_inst.v's pi_rounds (Instance.makeModel there too),
   with its stop reasons; the seed step is written here (td_seeded),
   since pi_inst.v's seed step asks the decider.
   Not modelled: active_domain = true (see statement.md); the SQL route;
   external (Java) functions (js.reduce); a model left on I by an
   earlier command; the result's decider (eval_inst.v's eval_question
   reads foreign keys without the talgNF step).*)

From Stdlib Require Import List String.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_transform Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.pi_inst.
From CqlCoq Require Spec.base_sig Spec.base_typeside Spec.base_term_type.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Why there is no answer.                                             *)
(* ------------------------------------------------------------------ *)

(* td_eval w             one of eval's stops (eval_inst.v's eval_stop:
                         a lookup that fails, a WHERE question the
                         decider does not decide,...)
   td_list w             listing the values of the types stopped, with
                         pi_inst.v's reason. The listing gives only:
                           pis_cannot_list ty c   the external type ty,
                             of class c, cannot be listed (CQL: "Cannot
                             enumerate")
                           pis_list_no_type ty    ty is not a type of
                             the typeside where its list was looked for
                             (CQL: model.get(ty) is null)
                           pis_list_undecided u v why   the decider did
                             not decide whether u = v
                           pis_list_out_of_steps  the step count ran out
                             before a pass added nothing
                           pis_inst_no_repr x     row x of I has no
                             representative (reprT of x.att)
   td_nf_no_sym f        normalising a foreign key image f(..): f is not
                         a function symbol of the typeside (CQL: type(t)
                         fails)
   td_nf_undecided t u why   normalising the image t: the decider did not
                         decide whether t = u, u a listed value
   td_nf_none t          normalising the image t: no listed value of its
                         type is equal to it (CQL: Util.anomaly in
                         talgNF) *)
Inductive tydom_stop (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
  : Type :=
| td_eval (w : eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
| td_list (w : pi_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls)
| td_nf_no_sym (f : Sym)
| td_nf_undecided (t u : term V Ty Sym Fk1 Att1 Gen Sk Obj) (why : decide_reason)
| td_nf_none (t : term V Ty Sym Fk1 Att1 Gen Sk Obj).

(* An answer, or why there is none. Never a partial answer. *)
Inductive td_run (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A : Type)
  : Type :=
| td_ok (a : A)
| td_stop (why : tydom_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).

Arguments td_eval {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} w.
Arguments td_list {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} w.
Arguments td_nf_no_sym {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} f.
Arguments td_nf_undecided {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t u why.
Arguments td_nf_none {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t.
Arguments td_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A} a.
Arguments td_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A} why.

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* tdo_eval    the result, in eval_inst.v's form: rows of each target
               entity (a type-sorted FROM variable's cell is inr u, u a
               listed value), foreign keys, attributes, I's type algebra
   tdo_values  None when the values were never listed (no type-sorted
               FROM variable met a partial row); Some vs when they were:
               type of the typeside |-> its listed values, terms of I,
               in the order listed *)
Record tydom_out (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type) : Type :=
  mk_tydom_out {
  tdo_eval : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj;
  tdo_values : option (list (Ty * list (term V Ty Sym Fk1 Att1 Gen Sk Obj)))
}.

Arguments mk_tydom_out {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _.
Arguments tdo_eval {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments tdo_values {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.

Section Tydom.

  (* V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S (Q's source and
     I's schema); En2, Fk2, Att2 those of T (Q's target); Gen, Sk the
     generators and labelled nulls of I; Cls the external classes. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.

  (* The external (Java) types of the typeside, each with its class.
     CQL: CqlJs.java_tys, a Map<Ty, String>; here a list, read in
     order, every entry used. *)
  Variable java_tys : list (Ty * Cls).

  (* The values of an external class, as CQL's TypeSide.enumerate gives
     them: Some l, l every value of the class (an enum's constants;
     true, false; the unit value; no value), or None, the class cannot
     be listed (CQL: "Cannot enumerate"). *)
  Variable cls_enum : Cls -> option (list Obj).

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  (* Equality of external values (CQL: Object.equals, inside
     Term.equals), used only to merge a seed that is the same term as
     one already listed. *)
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation run A :=
    (td_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A).
  Local Abbreviation evr A :=
    (eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A).
  Local Abbreviation pir A :=
    (pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A).
  Local Abbreviation qry := (query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation blk := (q_block V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation qtm := (q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation tables := (sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att1 Obj).
  Local Abbreviation tm := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation qfn := (question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation cell := (eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation valsT := (list (Ty * list tm)).
  Local Abbreviation out := (tydom_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  (* ---------------------------------------------------------------- *)
  (* Plumbing.                                                         *)
  (* ---------------------------------------------------------------- *)

  Definition td_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | td_ok a => f a
    | td_stop w => td_stop w
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint td_map {A B : Type} (f : A -> run B) (l : list A) : run (list B) :=
    match l with
    | [] => td_ok []
    | a :: l' =>
        match f a with
        | td_stop w => td_stop w
        | td_ok b =>
            match td_map f l' with
            | td_stop w => td_stop w
            | td_ok bs => td_ok (b :: bs)
            end
        end
    end.

  (* An eval computation (eval_inst.v), its stop kept as td_eval. *)
  Definition td_of_ev {A : Type} (r : evr A) : run A :=
    match r with
    | ev_ok a => td_ok a
    | ev_stop w => td_stop (td_eval w)
    end.

  (* A listing computation (pi_inst.v), its stop kept as td_list. *)
  Definition td_of_pi {A : Type} (r : pir A) : run A :=
    match r with
    | pi_ok a => td_ok a
    | pi_fail w => td_stop (td_list w)
    end.

  (* ---------------------------------------------------------------- *)
  (* The values of every type (CQL: Instance.makeModel).              *)
  (* ---------------------------------------------------------------- *)

  (* The types of the typeside of Q's source schema.  CQL:
     schema().typeSide.tys. *)
  Definition td_tys (Q : qry) : list Ty :=
    Spec.base_sig.sig_sorts
      (Spec.base_typeside.ts_sig (sch_ts (q_src Q))).

  (* Its function symbols, each once (its first entry), in order.
     CQL: schema().typeSide.syms. *)
  Definition td_syms (Q : qry) : list (Sym * (list Ty * Ty)) :=
    Spec.base_saturate.first_keys Sym_eq_dec
      (Spec.base_sig.sig_syms
         (Spec.base_typeside.ts_sig (sch_ts (q_src Q)))).

  (* The external values: for each entry (ty, c) of java_tys in order,
     every value of the class c at type ty; the first class that cannot
     be listed is refused.  CQL: the loop over js.java_tys.keySet() with
     TypeSide.enumerate. *)
  Fixpoint td_java_all (js : list (Ty * Cls)) : pir (list (Obj * Ty)) :=
    match js with
    | [] => pi_ok []
    | (ty, c) :: js' =>
        match cls_enum c with
        | None => pi_fail (pis_cannot_list ty c)
        | Some os =>
            Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              (td_java_all js') (fun rest =>
            pi_ok (map (fun o => (o, ty)) os ++ rest))
        end
    end.

  (* The seed terms, each with its type, in order: first the external
     values (td_java_all, every value o at type ty as the term
     t_obj o ty; CQL: Term.Obj(o, ty)), then, for each generator y of
     A's type algebra with its type, its representative (pi_inst.v's
     pi_talg_value: a labelled null is itself, the value x.att is att
     applied to the representative of row x; CQL: reprT(Term.Sk(y)) for
     y in talg().sks). *)
  Definition td_seed_terms (T : tables) (A : ta) : pir (list (Ty * tm)) :=
    Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      (td_java_all java_tys) (fun js =>
    Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      (Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
         (fun p =>
            Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              (Spec.pi_inst.pi_talg_value V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
                 Sk Obj Cls T (fst p)) (fun u =>
            pi_ok (snd p, u)))
         (talg_sks A)) (fun gs =>
    pi_ok (map (fun p => (snd p, t_obj (fst p) (snd p))) js ++ gs))).

  (* Replace the listed values of type ty by l. *)
  Definition td_vals_set (ty : Ty) (l : list tm) (vs : valsT) : valsT :=
    map (fun p => if Ty_eq_dec (fst p) ty then (fst p, l) else p) vs.

  (* Put the seed u into the values of type ty: added at the end unless
     the very same term is already there (CQL: THashSet.add, which
     compares with Term.equals; the decider is not asked). A type that
     is not a type of the typeside: pis_list_no_type (CQL:
     model.get(ty) is null). *)
  Definition td_seed_one (ty : Ty) (u : tm) (vs : valsT) : pir valsT :=
    Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      (Spec.pi_inst.pi_vals_get V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         Cls Ty_eq_dec ty vs) (fun l =>
    if existsb (fun v => Spec.base_term.term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec
                           Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
                           Obj_eq_dec u v) l
    then pi_ok vs
    else pi_ok (td_vals_set ty (l ++ [u]) vs)).

  (* Put every seed, in order, into its type. *)
  Fixpoint td_seed_all (us : list (Ty * tm)) (vs : valsT) : pir valsT :=
    match us with
    | [] => pi_ok vs
    | (ty, u) :: us' =>
        Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
          (td_seed_one ty u vs) (fun vs' => td_seed_all us' vs')
    end.

  (* The seed step of the listing: every type of the typeside starts
     with no values (CQL: model.put(ty, new THashSet<>())), then every
     seed term is put into its type as a set (Instance.java 206-218). *)
  Definition td_seeded (Q : qry) (T : tables) (A : ta) : pir valsT :=
    Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      (td_seed_terms T A) (fun us =>
    td_seed_all us (map (fun ty => (ty, [])) (td_tys Q))).

  (* The listing, with at most fuel passes, I's decider q, I's tables T
     and type algebra A: the seed step (td_seeded), then passes
     (pi_rounds) until one adds nothing, or "out of steps". In a pass a
     candidate is kept only when q says it equals no value already
     listed of its type (Instance.java 220-246). *)
  Definition td_values (fuel : nat) (Q : qry) (T : tables) (A : ta) (q : qfn)
      : pir valsT :=
    Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      (td_seeded Q T A) (fun vs =>
    Spec.pi_inst.pi_rounds V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Ty_eq_dec (built_ok q) (td_syms Q) fuel vs).

  (* The listing, made once: when st is Some vs it was made already. *)
  Definition td_get_values (fuel : nat) (Q : qry) (T : tables) (A : ta)
      (q : qfn) (st : option valsT) : run valsT :=
    match st with
    | Some vs => td_ok vs
    | None => td_of_pi (td_values fuel Q T A q)
    end.

  (* ---------------------------------------------------------------- *)
  (* The rows of one target entity (CQL: EvalAlgebra.eval, extend).   *)
  (* ---------------------------------------------------------------- *)

  (* A type-sorted FROM variable v added to every partial row, in order:
     for each partial row, for each listed value u of v's type, in the
     listed order, the row with the cell (v, inr u) put in front, kept
     when the WHERE check (eval_inst.v's ev_where) keeps it. `done`
     already holds v.  CQL: EvalAlgebra.extend, enOrTy right branch
     with useActiveDomain = false. *)
  Definition td_extend_vals (T : tables) (q : qfn) (b : blk) (done : list V)
      (v : V) (us : list tm) (tuples : list row) : evr (list row) :=
    ev_bind
      (ev_map (fun tuple =>
         ev_bind
           (ev_map (fun u =>
              let r := mk_eval_row (er_en tuple) ((v, inr u) :: er_cells tuple) in
              ev_bind (Spec.eval_inst.ev_where V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                         Gen Sk Obj V_eq_dec T q r done (qb_where b)) (fun keep =>
                ev_ok (if keep then [r] else [])))
              us)
           (fun ls => ev_ok (List.concat ls)))
         tuples)
      (fun ls => ev_ok (List.concat ls)).

  (* The loop over the plan (the FROM variables in declared order, as in
     eval_inst.v), with `done` the variables before the current one and
     itself, and st the listing if made. An entity-sorted variable:
     eval_inst.v's ev_extend. A type-sorted variable with no partial row:
     nothing to extend, nothing listed (CQL calls enOrTy once per partial
     row). A type-sorted variable with partial rows: the listing (made
     now if not yet), then td_extend_vals over the listed values of its
     type. *)
  Fixpoint td_loop (fuel : nat) (Q : qry) (T : tables) (A : ta) (q : qfn)
      (b : blk) (plan : list (V * (En1 + Ty))) (done : list V)
      (st : option valsT) (tuples : list row)
      : run (option valsT * list row) :=
    match plan with
    | [] => td_ok (st, tuples)
    | (v, inl en) :: plan' =>
        td_bind (td_of_ev (Spec.eval_inst.ev_extend V Ty Sym En1 Fk1 Att1 En2
                             Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
                             T q b (v :: done) v en tuples)) (fun ts =>
          td_loop fuel Q T A q b plan' (v :: done) st ts)
    | (v, inr ty) :: plan' =>
        match tuples with
        | [] => td_loop fuel Q T A q b plan' (v :: done) st []
        | _ :: _ =>
            td_bind (td_get_values fuel Q T A q st) (fun vs =>
            td_bind (td_of_pi (Spec.pi_inst.pi_vals_get V Ty Sym En1 Fk1 Att1
                                 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec ty vs))
              (fun us =>
            td_bind (td_of_ev (td_extend_vals T q b (v :: done) v us tuples))
              (fun ts =>
            td_loop fuel Q T A q b plan' (v :: done) (Some vs) ts)))
        end
    end.

  (* The plan and rows of the target entity e with block b. Start: one
     empty row of e (CQL: ret.add(new Row<>(en2))). *)
  Definition td_block (fuel : nat) (Q : qry) (T : tables) (A : ta) (q : qfn)
      (e : En2) (b : blk) (st : option valsT)
      : run (option valsT * (list V * list row)) :=
    td_bind (td_loop fuel Q T A q b (qb_from b) [] st [mk_eval_row e []])
      (fun p => td_ok (fst p, (map fst (qb_from b), snd p))).

  (* The entities es in order, each with its plan and rows; the listing
     is passed along. An entity with no block stops the run. *)
  Fixpoint td_ens_from (fuel : nat) (Q : qry) (T : tables) (A : ta) (q : qfn)
      (es : list En2) (st : option valsT)
      : run (option valsT * list (En2 * (list V * list row))) :=
    match es with
    | [] => td_ok (st, [])
    | e :: es' =>
        td_bind (td_of_ev (ev_of_option (q_block_of En2_eq_dec Q e)
                                        (es_no_block e))) (fun b =>
        td_bind (td_block fuel Q T A q e b st) (fun p =>
        td_bind (td_ens_from fuel Q T A q es' (fst p)) (fun p' =>
        td_ok (fst p', (e, snd p) :: snd p'))))
    end.

  (* ---------------------------------------------------------------- *)
  (* Foreign keys of the result (CQL: EvalAlgebra.fk, trans2).        *)
  (* ---------------------------------------------------------------- *)

  (* The first listed value of l that q says equals t.  CQL:
     Instance.talgNF's loop; none: Util.anomaly. *)
  Fixpoint td_nf_find (q : qfn) (t : tm) (l : list tm) : run tm :=
    match l with
    | [] => td_stop (td_nf_none t)
    | x :: l' =>
        match q [] t x with
        | d_equal => td_ok x
        | d_not_equal => td_nf_find q t l'
        | d_undecided why => td_stop (td_nf_undecided t x why)
        end
    end.

  (* CQL: I.talgNF(t) for t = f(...): the listed values of t's type, the
     result type of f in the typeside, searched in order. *)
  Definition td_nf (Q : qry) (q : qfn) (vs : valsT) (f : Sym) (t : tm)
      : run tm :=
    match Spec.base_saturate.key_lookup Sym_eq_dec f (td_syms Q) with
    | None => td_stop (td_nf_no_sym f)
    | Some (_, ty) =>
        td_bind (td_of_pi (Spec.pi_inst.pi_vals_get V Ty Sym En1 Fk1 Att1 En2
                             Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec ty vs)) (fun l =>
          td_nf_find q t l)
    end.

  (* CQL: EvalAlgebra.trans2, as eval_inst.v's ev_trans2, with one
     change: when the listing was made (st = Some vs; CQL: I.model !=
     null), a typeside symbol applied to the images of its arguments is
     replaced by td_nf of it (CQL: I.talgNF(done)). *)
  Fixpoint td_trans2 (Q : qry) (T : tables) (A : ta) (q : qfn)
      (st : option valsT) (r : row) (t : qtm) {struct t} : run cell :=
    match t with
    | t_gen x => td_of_ev (Spec.eval_inst.ev_cell V Ty Sym En1 Fk1 Att1 En2 Fk2
                             Att2 Gen Sk Obj V_eq_dec r x)
    | t_sk x => td_of_ev (Spec.eval_inst.ev_cell V Ty Sym En1 Fk1 Att1 En2 Fk2
                            Att2 Gen Sk Obj V_eq_dec r x)
    | t_fk k arg =>
        td_bind (td_trans2 Q T A q st r arg) (fun c =>
          match c with
          | inl n =>
              td_of_ev (ev_bind (ev_of_option (sat_fk Fk1_eq_dec T k n)
                                              (es_no_fk_row k n))
                                (fun m => ev_ok (inl m)))
          | inr _ => td_stop (td_eval (es_bad_query_term t))
          end)
    | t_att a arg =>
        td_bind (td_trans2 Q T A q st r arg) (fun c =>
          match c with
          | inl n =>
              td_of_ev
                (ev_bind (ev_of_option (talg_att_value Att1_eq_dec Sk_eq_dec A n a)
                                       (es_no_att_value n a)) (fun y =>
                 ev_bind (Spec.eval_inst.ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2
                            Att2 Gen Sk Obj T y) (fun u => ev_ok (inr u))))
          | inr _ => td_stop (td_eval (es_bad_query_term t))
          end)
    | t_sym f args =>
        let fix go (ts : list qtm) : run (list tm) :=
          match ts with
          | [] => td_ok []
          | u :: us =>
              td_bind (td_trans2 Q T A q st r u) (fun c =>
                match c with
                | inr u' => td_bind (go us) (fun us' => td_ok (u' :: us'))
                | inl _ => td_stop (td_eval (es_bad_query_term t))
                end)
          end in
        td_bind (go args) (fun args' =>
          match st with
          | None => td_ok (inr (t_sym f args'))
          | Some vs => td_bind (td_nf Q q vs f (t_sym f args'))
                               (fun u => td_ok (inr u))
          end)
    | t_obj o ty => td_ok (inr (t_obj o ty))
    | t_var _ => td_stop (td_eval (es_bad_query_term t))
    end.

  (* The row the target foreign key k: e1 -> e2 sends the row r to:
     eval_inst.v's eval_fk with td_trans2 in place of ev_trans2. *)
  Definition td_fk (Q : qry) (T : tables) (A : ta) (q : qfn)
      (st : option valsT) (k : Fk2) (r : row) : run row :=
    match q_fk_transform En2_eq_dec Fk2_eq_dec Q k with
    | inr m => td_stop (td_eval (es_fk_missing m))
    | inl t =>
        td_bind (td_of_ev (ev_of_option
                   (Spec.base_term_type.assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)))
                   (es_not_fk_of_dst k))) (fun ends =>
        let e2 := snd ends in
        td_bind (td_of_ev (ev_of_option (q_block_of En2_eq_dec Q e2)
                                        (es_no_block e2))) (fun b2 =>
        let src_gens := map fst (inst_gens (tf_src t)) in
        td_bind
          (td_map (fun v =>
             let img := if Spec.eval_inst.ev_mem V V_eq_dec v src_gens
                        then Spec.base_term_type.assoc_lookup V_eq_dec v (tf_gens t)
                        else Spec.base_term_type.assoc_lookup V_eq_dec v (tf_sks t) in
             td_bind (td_of_ev (ev_of_option img (es_no_image k v))) (fun u =>
               td_bind (td_trans2 Q T A q st r u) (fun c => td_ok (v, c))))
             (map fst (qb_from b2)))
          (fun cells => td_ok (mk_eval_row e2 (rev cells)))))
    end.

  (* ---------------------------------------------------------------- *)
  (* Eval with type-sorted FROM variables.                             *)
  (* ---------------------------------------------------------------- *)

  (* Eval of Q on I (its tables T, type algebra A and decider q), with
     at most fuel passes for the listing. First the rows of every target
     entity in the order of T's entities (making the listing when first
     needed), then, for every row in that order, its foreign keys
     (td_fk) and then its attributes (eval_inst.v's eval_att). The first
     stop is reported; there is no partial answer. *)
  Definition eval_tydom (fuel : nat) (Q : qry) (T : tables) (A : ta) (q : qfn)
      : run out :=
    td_bind (td_ens_from fuel Q T A q (sch_ens (q_dst Q)) None) (fun p =>
    let st := fst p in
    let ens := snd p in
    let rows := List.concat (map (fun p => snd (snd p)) ens) in
    td_bind (td_map (fun r =>
               td_map (fun k => td_bind (td_fk Q T A q st k r)
                                        (fun y => td_ok (k, y)))
                      (Spec.eval_inst.ev_fks_from V Ty Sym En1 Fk1 Att1 En2 Fk2
                         Att2 Obj En2_eq_dec Q (er_en r)))
                    rows) (fun fks =>
    td_bind (td_map (fun r =>
               td_map (fun a =>
                         td_bind (td_of_ev (Spec.eval_inst.eval_att V Ty Sym En1
                                    Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
                                    Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
                                    Sk_eq_dec Q T A a r))
                                 (fun v => td_ok (a, v)))
                      (Spec.eval_inst.ev_atts_from V Ty Sym En1 Fk1 Att1 En2 Fk2
                         Att2 Obj En2_eq_dec Q (er_en r)))
                    rows) (fun atts =>
    td_ok (mk_tydom_out (mk_eval_out ens (combine rows fks) (combine rows atts) A)
                        st)))).

End Tydom.

(* ------------------------------------------------------------------ *)
(* What a finished answer means, and that a run stops honestly.        *)
(* Each is a named proposition; no proof here.                         *)
(* ------------------------------------------------------------------ *)

(* Every row of the answer binds its FROM variables in declared order:
   an entity-sorted variable x: en to a row of I at en; a type-sorted
   variable x: ty to a value listed for ty, and then the values were
   listed. The row's entity is its target entity. *)
Definition tydom_cells_listed : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
    (java_tys : list (Ty * Cls)) (cls_enum : Cls -> option (list Obj))
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att1 Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (fuel : nat) (out : tydom_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (e : En2) (plan : list V)
    (rows : list (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj))
    (b : q_block V Ty En1 Sym Fk1 Att1 Obj)
    (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj),
    eval_tydom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        fuel Q T A q = td_ok out ->
    In (e, (plan, rows)) (evo_ens (tdo_eval out)) ->
    q_block_of En2_eq_dec Q e = Some b ->
    In r rows ->
    er_en r = e /\
    Forall2
      (fun (d : V * (En1 + Ty)) (c : V * eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj) =>
         fst c = fst d /\
         match snd d with
         | inl en => exists n, snd c = inl n /\ In n (sat_en En1_eq_dec T en)
         | inr ty =>
             exists vs l u, tdo_values out = Some vs
               /\ Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some l
               /\ snd c = inr u /\ In u l
         end)
      (qb_from b) (rev (er_cells r)).

(* The values returned are the listing (td_values) at the same step
   count. *)
Definition tydom_values_are_listing : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
    (java_tys : list (Ty * Cls)) (cls_enum : Cls -> option (list Obj))
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att1 Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (fuel : nat) (out : tydom_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) vs,
    eval_tydom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        fuel Q T A q = td_ok out ->
    tdo_values out = Some vs ->
    td_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        fuel Q T A q
      = pi_ok vs.

(* The listing is closed: every function symbol of the typeside (each
   once, its first entry), applied to listed values of its argument
   types, gives a listed value of its result type or one the decider
   says equals a listed value of that type. *)
Definition tydom_values_closed : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
    (java_tys : list (Ty * Cls)) (cls_enum : Cls -> option (list Obj))
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att1 Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (fuel : nat) (out : tydom_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) vs (f : Sym) (args : list Ty) (ty : Ty)
    (us : list (term V Ty Sym Fk1 Att1 Gen Sk Obj)),
    eval_tydom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        fuel Q T A q = td_ok out ->
    tdo_values out = Some vs ->
    In (f, (args, ty)) (Spec.base_saturate.first_keys Sym_eq_dec
          (Spec.base_sig.sig_syms (Spec.base_typeside.ts_sig (sch_ts (q_src Q))))) ->
    Forall2 (fun a u => exists l,
               Spec.base_saturate.key_lookup Ty_eq_dec a vs = Some l /\ In u l)
            args us ->
    (exists l, Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some l
          /\ (In (t_sym f us) l \/ exists v, In v l /\ q [] (t_sym f us) v = d_equal)).

(* The listing holds its seeds: every value of every external type, and
   the representative of every generator of I's type algebra, is itself
   listed at its type (the seeds are put in without asking the decider,
   Instance.java 211-218). *)
Definition tydom_values_seeded : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
    (java_tys : list (Ty * Cls)) (cls_enum : Cls -> option (list Obj))
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att1 Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (fuel : nat) (out : tydom_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) vs,
    eval_tydom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        fuel Q T A q = td_ok out ->
    tdo_values out = Some vs ->
    (forall ty c os o, In (ty, c) java_tys -> cls_enum c = Some os -> In o os ->
       (exists l, Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some l
          /\ In (t_obj o ty) l))
    /\ (forall s ty, In (inl s, ty) (talg_sks A) ->
       (exists l, Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some l
          /\ In (t_sk s) l))
    /\ (forall x a ty u, In (inr (x, a), ty) (talg_sks A) -> sat_repr T x = Some u ->
       (exists l, Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some l
          /\ In (t_att a u) l)).

(* No value is listed twice. The listing of a type is its seeds (the
   seed step, td_seeded) followed by the values the passes added. No
   term is a seed twice (seeds are merged only when they are the same
   term; the decider is not asked about them, so two seeds may be equal
   by the decider). A value added by a pass is, by the decider, not
   equal to any value listed before it at its type, seed or not. *)
Definition tydom_values_distinct : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
    (java_tys : list (Ty * Cls)) (cls_enum : Cls -> option (list Obj))
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att1 Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (fuel : nat) (out : tydom_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) vs (ty : Ty)
    (l : list (term V Ty Sym Fk1 Att1 Gen Sk Obj)),
    eval_tydom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        fuel Q T A q = td_ok out ->
    tdo_values out = Some vs ->
    Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some l ->
    exists ss seeds added,
      td_seeded V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
          V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          Q T A = pi_ok ss
      /\ Spec.base_saturate.key_lookup Ty_eq_dec ty ss = Some seeds
      /\ l = seeds ++ added
      /\ NoDup seeds
      /\ (forall pre u post v, added = pre ++ u :: post -> In v (seeds ++ pre) ->
            q [] u v = d_not_equal).

(* An external type whose class cannot be listed means the values are
   never listed: a run that answers did not list them. *)
Definition tydom_cannot_list_no_values : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
    (java_tys : list (Ty * Cls)) (cls_enum : Cls -> option (list Obj))
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att1 Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (fuel : nat) (out : tydom_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) (ty : Ty) (c : Cls),
    In (ty, c) java_tys -> cls_enum c = None ->
    eval_tydom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        fuel Q T A q = td_ok out ->
    tdo_values out = None.

(* Running out of steps never gives a different answer: an answer at
   step count n is the answer at every larger step count. *)
Definition tydom_fuel_answer_stable : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
    (java_tys : list (Ty * Cls)) (cls_enum : Cls -> option (list Obj))
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att1 Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (n m : nat) (out : tydom_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    n <= m ->
    eval_tydom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        n Q T A q = td_ok out ->
    eval_tydom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        m Q T A q = td_ok out.

(* A stop other than "out of steps" is also the stop at every larger
   step count. *)
Definition tydom_fuel_stop_stable : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
    (java_tys : list (Ty * Cls)) (cls_enum : Cls -> option (list Obj))
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att1 Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (n m : nat) (w : tydom_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls),
    n <= m ->
    w <> td_list pis_list_out_of_steps ->
    eval_tydom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        n Q T A q = td_stop w ->
    eval_tydom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        m Q T A q = td_stop w.

(* With no type-sorted FROM variable in any block, the answer and every
   stop are eval_inst.v's, and nothing is listed. *)
Definition tydom_agrees_eval_inst : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
    (java_tys : list (Ty * Cls)) (cls_enum : Cls -> option (list Obj))
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att1 Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (fuel : nat),
    (forall e b, q_block_of En2_eq_dec Q e = Some b -> qb_sks_of (qb_from b) = []) ->
    eval_tydom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        fuel Q T A q
      = match Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q with
        | ev_ok o => td_ok (mk_tydom_out o None)
        | ev_stop w => td_stop (td_eval w)
        end.
