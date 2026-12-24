(* Piece delta-inst-sat: Delta refuses a result that does not satisfy
   the source schema's equations.
   CQL builds delta_F(I) (DeltaInstance) and wraps it in a
   SaturatedInstance, whose constructor, when the result is small,
   checks every equation of the source schema S on every row of its
   entity, with the result's own decider (checkSatisfaction).
   Here, as functions that compute:
     - delta_sat_check     checkSatisfaction: for each equation
                           forall (v: en). lhs = rhs of S, in order, for
                           each row r of en in the result, in order, ask
                           the result's decider (delta_inst
.delta_question, in the empty context) whether
                           lhs[v:= r] = rhs[v:= r]. The first answer
                           that is not "equal" refuses: "not equal" is
                           "Algebra does not satisfy equation...";
                           "did not decide" is a refusal of its own,
                           never "not equal".
     - delta_cells         the number SaturatedInstance's gate compares:
                           for each entity en of S (each counted once),
                           rows of en times (attributes + foreign keys
                           leaving en).
     - delta_row_count     the number DeltaInstance's own gate compares:
                           the rows of the result (Instance.size).
     - delta_checked       the order CQL runs things in for one
                           `delta F I`: the mapping's equation check
                           (Mapping.validate, skipped when the switch
                           doNotCheckEquations is on), Delta itself,
                           then below 16384 cells validate, validateMore
                           and checkSatisfaction, then below 16384 rows
                           DeltaInstance's validate.
     - delta_checked_literal  the same, the switch read from a mapping
                           literal's options (dont_validate_unsafe,
                           base_mapping_eqs.map_literal_dont_validate).
   validate and validateMore (under the cell gate) and DeltaInstance's
   validate (under the row gate) are LEFT OPEN: they are passed in as
   functions (pre, post); only where and when they run is fixed here.
   Not here: the definition of Delta (delta-inst); the mapping's shape
   check (base-mapping-check) and the wrong-schema refusal
   (delta-inst-check), which CQL runs before; what validate,
   validateMore and require_consistency check; any concrete decider;
   how terms and rows are printed.
   Sources: CQL DeltaInstance,
   SaturatedInstance, DeltaAlgebra, Instance, Algebra, Schema, DP,
   InstExpDelta, MapExpRaw, Mapping, CqlOptions, CqlHelp,
   SaturatedInstanceTest; paper Def. `Deltadef`; Lean `delta`.*)

From Stdlib Require Import List String PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_mapping_eqs Spec.delta_inst.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* ------------------------------------------------------------------ *)
(* The size limit.                                                     *)
(* ------------------------------------------------------------------ *)

(* Both gates compare with 16 * 1024 and run their checks only when the
   count is strictly below it.  CQL: SaturatedInstance
   `if (size < 1024 * 16)`; DeltaInstance `if (J.size() < 16 * 1024)`. *)
Definition delta_sat_limit : nat := 16 * 1024.

(* ------------------------------------------------------------------ *)
(* Why checkSatisfaction refuses.                                      *)
(* ------------------------------------------------------------------ *)

(* e is an equation  forall (v: en). lhs = rhs  of S; r a row of the
   result at en; l and r' are lhs and rhs with v replaced by the row r
   (the terms CQL's message prints after "yields unequal IDs").
     se_not_satisfied e r l r'  the result's decider answers "not equal"
                                (CQL: "Algebra does not satisfy equation
                                forall v. lhs = rhs on ID r, yields
                                unequal IDs l and r'")
     se_undecided e r l r' why  the result's decider did not decide
                                (CQL: the exception thrown inside eq,
                                with its own message)
     se_no_rows e why           the rows of e's entity cannot be listed
                                (delta_inst.delta_en stops: the entity
                                has no image under the mapping) *)
Inductive sat_error (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| se_not_satisfied (e : sch_eq V Ty En1 Sym Fk1 Att1 Obj) (r : delta_row En1)
    (l r' : term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj)
| se_undecided (e : sch_eq V Ty En1 Sym Fk1 Att1 Obj) (r : delta_row En1)
    (l r' : term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj)
    (why : decide_reason)
| se_no_rows (e : sch_eq V Ty En1 Sym Fk1 Att1 Obj)
    (why : delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Arguments se_not_satisfied {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} e r l r'.
Arguments se_undecided {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} e r l r' why.
Arguments se_no_rows {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} e why.

(* ------------------------------------------------------------------ *)
(* What the whole `delta F I` gives.                                    *)
(* ------------------------------------------------------------------ *)

(* E is the type of the complaints of the passed-in checks.
     dsat_ok out           accepted; out is Delta's result
     dsat_opt_err e        the mapping literal's switch could not be read
                           (only from delta_checked_literal)
     dsat_map_refused err  the mapping's own equation check refused
                           (Mapping.validate, switch off)
     dsat_delta_stop why   Delta itself stopped (delta_inst), or the
                           rows could not be counted for a gate
     dsat_pre_refused e    validate or validateMore refused (cell gate)
     dsat_unsat err        checkSatisfaction refused (cell gate)
     dsat_post_refused e   DeltaInstance's validate refused (row gate) *)
Inductive dsat_result (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E : Type)
  : Type :=
| dsat_ok (out : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
| dsat_opt_err (e : opt_error)
| dsat_map_refused (err : eqs_error V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj)
| dsat_delta_stop (why : delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
| dsat_pre_refused (e : E)
| dsat_unsat (err : sat_error V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
| dsat_post_refused (e : E).

Arguments dsat_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E} out.
Arguments dsat_opt_err {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E} e.
Arguments dsat_map_refused {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E} err.
Arguments dsat_delta_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E} why.
Arguments dsat_pre_refused {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E} e.
Arguments dsat_unsat {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E} err.
Arguments dsat_post_refused {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E} e.

(* ------------------------------------------------------------------ *)
(* checkSatisfaction.                                                  *)
(* ------------------------------------------------------------------ *)

Section DeltaSat.

  (* As in delta_inst.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of
     S (the mapping's source); En2, Fk2, Att2 those of T (its target);
     Gen, Sk the generators and labelled nulls of the input's
     presentation. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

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
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tables := (sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation row := (delta_row En1).
  Local Abbreviation ygen := (talg_gen Sk Att2).
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation stm1 := (sch_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation seq := (sch_eq V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation qfn := (question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation serr := (sat_error V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation run A :=
    (delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A).
  Local Abbreviation out_t := (delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj).
  Local Abbreviation dst_dp :=
    (built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj).

  (* One side of an equation at one row: the schema term read as a term
     over the result (it has no generators or labelled nulls), with its
     variable v replaced by the row r.  CQL:
     eq.second.mapGenSk(voidFn, voidFn)
.subst(Collections.singletonMap(eq.first.first, Term.Gen(x))). *)
  Definition sat_side (v : V) (r : row) (t : stm1) : tm1 :=
    subst1 V_eq_dec v (t_gen r) (col_sch_lift t).

  (* The result's decider, asked as checkSatisfaction asks it:
     dp().eq(null, lhs, rhs).  dp() is SaturatedInstance's InnerDP, which
     first rewrites each row x to alg.repr(.., x) and each labelled null
     y to alg.reprT(Sk y); for Delta's algebra (DeltaAlgebra.repr gives
     Term.Gen(x), reprT_prot gives inLeft(y)) both leave the term as it
     is, so the question goes unchanged to DeltaInstance.eq:
     delta_inst.delta_question, with J's decider q, in the empty
     context. *)
  Definition sat_ask (M : mp) (J : tables) (q : qfn) (l r : tm1)
      : decide_answer :=
    delta_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Fk1_eq_dec Att1_eq_dec M J q [] l r.

  (* The equation e at the rows rs, in order; the first answer that is
     not "equal" is the complaint. *)
  Fixpoint sat_check_rows (M : mp) (J : tables) (q : qfn) (e : seq)
      (rs : list row) : option serr :=
    match rs with
    | [] => None
    | r :: rs' =>
        let l := sat_side (sch_eq_var e) r (sch_eq_lhs e) in
        let r' := sat_side (sch_eq_var e) r (sch_eq_rhs e) in
        match sat_ask M J q l r' with
        | d_equal => sat_check_rows M J q e rs'
        | d_not_equal => Some (se_not_satisfied e r l r')
        | d_undecided why => Some (se_undecided e r l r' why)
        end
    end.

  (* One equation, at every row of its entity.  CQL: the inner loop,
     `for (X x: algebra().en(eq.first.second))`, the rows being
     DeltaAlgebra.en = delta_inst.delta_en. *)
  Definition sat_check_eq (M : mp) (J : tables) (q : qfn) (e : seq)
      : option serr :=
    match delta_en V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
            En1_eq_dec En2_eq_dec M J (sch_eq_en e) with
    | dl_stop why => Some (se_no_rows e why)
    | dl_ok rs => sat_check_rows M J q e rs
    end.

  Fixpoint sat_check_eqs (M : mp) (J : tables) (q : qfn) (es : list seq)
      : option serr :=
    match es with
    | [] => None
    | e :: es' =>
        match sat_check_eq M J q e with
        | Some err => Some err
        | None => sat_check_eqs M J q es'
        end
    end.

  (* checkSatisfaction on delta_M(J): the equations of S
     (schema() = alg.schema() = F.src), in order. None: every equation
     holds at every row. *)
  Definition delta_sat_check (M : mp) (J : tables) (q : qfn) : option serr :=
    sat_check_eqs M J q (sch_eqs (map_src M)).

  (* ---------------------------------------------------------------- *)
  (* The two counts.                                                   *)
  (* ---------------------------------------------------------------- *)

  (* The entities of S, each once, in the order of their first
     occurrence in sch_ens.  CQL's schema().ens is a Collection whose
     declaration reads "needs to be a set"; both counts below loop over
     it (`for (En en: schema().ens)`), so an entity listed twice in
     sch_ens is counted once. *)
  Fixpoint distinct_from (seen : list En1) (l : list En1) : list En1 :=
    match l with
    | [] => []
    | en :: l' =>
        if in_dec En1_eq_dec en seen then distinct_from seen l'
        else en :: distinct_from (en :: seen) l'
    end.

  Definition distinct_ens (M : mp) : list En1 :=
    distinct_from [] (sch_ens (map_src M)).

  (* SaturatedInstance's count:
       for (En en: schema().ens)
         size += alg.size(en) * (schema().attsFrom(en).size()
                                 + schema().fksFrom(en).size());
     with alg.size(en) = DeltaAlgebra.size(en) = J.algebra().size(F.ens.get(en)),
     the number of rows delta_en lists. *)
  Fixpoint cells_of (M : mp) (J : tables) (ens : list En1) : run nat :=
    match ens with
    | [] => dl_ok 0
    | en :: ens' =>
        dl_bind (delta_en V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                   En1_eq_dec En2_eq_dec M J en) (fun rs =>
        dl_bind (cells_of M J ens') (fun n =>
          dl_ok (List.length rs
                 * (List.length (atts_from En1_eq_dec Att1_eq_dec (map_src M) en)
                    + List.length (fks_from En1_eq_dec Fk1_eq_dec (map_src M) en))
                 + n)))
    end.

  Definition delta_cells (M : mp) (J : tables) : run nat :=
    cells_of M J (distinct_ens M).

  (* DeltaInstance's count: J.size() = Instance.size() =
     algebra().size(), "sum of rows in the algebra": for each entity of
     S (each once: distinct_ens), its number of rows (Algebra.size). *)
  Fixpoint rows_count_of (M : mp) (J : tables) (ens : list En1) : run nat :=
    match ens with
    | [] => dl_ok 0
    | en :: ens' =>
        dl_bind (delta_en V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                   En1_eq_dec En2_eq_dec M J en) (fun rs =>
        dl_bind (rows_count_of M J ens') (fun n => dl_ok (List.length rs + n)))
    end.

  Definition delta_row_count (M : mp) (J : tables) : run nat :=
    rows_count_of M J (distinct_ens M).

  (* ---------------------------------------------------------------- *)
  (* The order of the checks for one `delta F I`.                      *)
  (* ---------------------------------------------------------------- *)

  Variable E : Type.

  Local Abbreviation res := (dsat_result V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E).

  (* After Delta's result out is built: the cell gate, then the row
     gate.
       pre   validate() then validateMore() of the SaturatedInstance
             (LEFT OPEN): Some complaint, or None
       post  DeltaInstance's own validate() (LEFT OPEN)
     CQL: the SaturatedInstance constructor
       if (size < 1024 * 16) { validate(); validateMore(); checkSatisfaction(); }
     then, in DeltaInstance's constructor,
       if (J.size() < 16 * 1024) { validate(); } *)
  Definition delta_gates (M : mp) (J : tables) (q : qfn)
      (pre post : out_t -> option E) (out : out_t) : res :=
    match delta_cells M J with
    | dl_stop why => dsat_delta_stop why
    | dl_ok n =>
        let first :=
          if Nat.ltb n delta_sat_limit then
            match pre out with
            | Some c => Some (dsat_pre_refused c)
            | None =>
                match delta_sat_check M J q with
                | Some err => Some (dsat_unsat err)
                | None => None
                end
            end
          else None in
        match first with
        | Some bad => bad
        | None =>
            match delta_row_count M J with
            | dl_stop why => dsat_delta_stop why
            | dl_ok k =>
                if Nat.ltb k delta_sat_limit then
                  match post out with
                  | Some c => dsat_post_refused c
                  | None => dsat_ok out
                  end
                else dsat_ok out
            end
        end
    end.

  (* The whole `delta F I`, given the mapping's switch dont_check (CQL:
     the constructor argument doNotCheckEquations), the target schema's
     decider dp (as base_mapping_eqs.map_eqs_check reads it), the
     tables J and type algebra A of the input, and J's decider q.
     1. The mapping's equation check, when the mapping is built
        (Mapping.validate; skipped when dont_check is true).
     2. Delta (delta_inst.delta_inst).
     3. The gates (delta_gates). *)
  Definition delta_checked (dont_check : bool) (dp : dst_dp) (M : mp)
      (J : tables) (A : ta) (q : qfn) (pre post : out_t -> option E) : res :=
    match map_eqs_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
            Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
            dont_check dp M with
    | eqs_bad err => dsat_map_refused err
    | eqs_ok | eqs_skipped =>
        match delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                M J A with
        | dl_stop why => dsat_delta_stop why
        | dl_ok out => delta_gates M J q pre post out
        end
    end.

  (* For a mapping literal: the switch is dont_validate_unsafe, read
     from the mapping's own options block over the program's (default
     false), base_mapping_eqs.map_literal_dont_validate. `delta F I`
     itself has no options (InstExpDelta.options() is empty). *)
  Definition delta_checked_literal (prog_opts map_opts : opt_block)
      (dp : dst_dp) (M : mp) (J : tables) (A : ta) (q : qfn)
      (pre post : out_t -> option E) : res :=
    match map_literal_dont_validate prog_opts map_opts with
    | opt_err e => dsat_opt_err e
    | opt_ok b => delta_checked b dp M J A q pre post
    end.

  (* ---------------------------------------------------------------- *)
  (* What "satisfied" means, stated without computing anything.        *)
  (* ---------------------------------------------------------------- *)

  (* The equation e holds in the result, as checkSatisfaction tests it:
     the rows of e's entity can be listed, and at each the result's
     decider answers "equal". *)
  Definition eq_satisfied (M : mp) (J : tables) (q : qfn) (e : seq) : Prop :=
    exists rs,
      delta_en V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        En1_eq_dec En2_eq_dec M J (sch_eq_en e) = dl_ok rs
      /\ forall r, In r rs ->
           sat_ask M J q (sat_side (sch_eq_var e) r (sch_eq_lhs e))
                         (sat_side (sch_eq_var e) r (sch_eq_rhs e)) = d_equal.

  Definition delta_satisfies (M : mp) (J : tables) (q : qfn) : Prop :=
    forall e, In e (sch_eqs (map_src M)) -> eq_satisfied M J q e.

  (* When a complaint of checkSatisfaction is true. *)
  Definition sat_error_holds (M : mp) (J : tables) (q : qfn) (err : serr)
      : Prop :=
    match err with
    | se_not_satisfied e r l r' =>
        In e (sch_eqs (map_src M))
        /\ (exists rs, delta_en V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                         En1_eq_dec En2_eq_dec M J (sch_eq_en e) = dl_ok rs
                       /\ In r rs)
        /\ l = sat_side (sch_eq_var e) r (sch_eq_lhs e)
        /\ r' = sat_side (sch_eq_var e) r (sch_eq_rhs e)
        /\ sat_ask M J q l r' = d_not_equal
    | se_undecided e r l r' why =>
        In e (sch_eqs (map_src M))
        /\ (exists rs, delta_en V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                         En1_eq_dec En2_eq_dec M J (sch_eq_en e) = dl_ok rs
                       /\ In r rs)
        /\ l = sat_side (sch_eq_var e) r (sch_eq_lhs e)
        /\ r' = sat_side (sch_eq_var e) r (sch_eq_rhs e)
        /\ sat_ask M J q l r' = d_undecided why
    | se_no_rows e why =>
        In e (sch_eqs (map_src M))
        /\ delta_en V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
             En1_eq_dec En2_eq_dec M J (sch_eq_en e) = dl_stop why
    end.

  (* The equation a complaint is about. *)
  Definition sat_error_eq (err : serr) : seq :=
    match err with
    | se_not_satisfied e _ _ _ | se_undecided e _ _ _ _ | se_no_rows e _ => e
    end.

  (* ---------------------------------------------------------------- *)
  (* CQL's refusal text, given printers (how CQL prints is not this    *)
  (* piece).  show_x en r is CQL's alg.printX(en, r).                  *)
  (* ---------------------------------------------------------------- *)

  Variable show_v : V -> string.
  Variable show_s : stm1 -> string.
  Variable show_x : En1 -> row -> string.
  Variable show_t : tm1 -> string.

  Definition unsat_msg (e : seq) (r : row) (l r' : tm1) : string :=
    append "Algebra does not satisfy equation forall "
    (append (show_v (sch_eq_var e))
    (append ". "
    (append (show_s (sch_eq_lhs e))
    (append " = "
    (append (show_s (sch_eq_rhs e))
    (append " on ID "
    (append (show_x (sch_eq_en e) r)
    (append ", yields unequal IDs "
    (append (show_t l)
    (append " and " (show_t r'))))))))))).

End DeltaSat.

Arguments sat_side {V Ty Sym En1 Fk1 Att1 Att2 Sk Obj} V_eq_dec v r t.
Arguments sat_ask {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Fk1_eq_dec Att1_eq_dec M J q l r.
Arguments sat_check_rows {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Fk1_eq_dec Att1_eq_dec M J q e rs.
Arguments sat_check_eq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J q e.
Arguments sat_check_eqs {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J q es.
Arguments delta_sat_check {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J q.
Arguments distinct_from {En1} En1_eq_dec seen l.
Arguments distinct_ens {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} En1_eq_dec M.
Arguments cells_of {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J ens.
Arguments delta_cells {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J.
Arguments rows_count_of {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  En1_eq_dec En2_eq_dec M J ens.
Arguments delta_row_count {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  En1_eq_dec En2_eq_dec M J.
Arguments delta_gates {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec {E} M J q pre post out.
Arguments delta_checked {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  {E} dont_check dp M J A q pre post.
Arguments delta_checked_literal {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  {E} prog_opts map_opts dp M J A q pre post.
Arguments eq_satisfied {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J q e.
Arguments delta_satisfies {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J q.
Arguments sat_error_holds {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J q err.
Arguments sat_error_eq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} err.
Arguments unsat_msg {V Ty Sym En1 Fk1 Att1 Att2 Sk Obj}
  show_v show_s show_x show_t e r l r'.

(* ------------------------------------------------------------------ *)
(* What is to be proved (stated here, proved elsewhere).               *)
(* Each statement holds for all types and all decidable equalities.   *)
(* ------------------------------------------------------------------ *)

(* checkSatisfaction passes exactly when every equation of S holds at
   every row of its entity, by the result's decider. *)
Definition delta_sat_check_ok_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj),
    delta_sat_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      M J q = None
    <-> delta_satisfies V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
          M J q.

(* A complaint of checkSatisfaction is true, and it is about the first
   equation of S (in order) that does not hold: every equation before
   it holds. *)
Definition delta_sat_check_error_true : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (err : sat_error V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    delta_sat_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      M J q = Some err ->
    sat_error_holds V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      M J q err
    /\ exists before after,
         sch_eqs (map_src M) = before ++ sat_error_eq err :: after
         /\ forall e, In e before ->
              eq_satisfied V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec M J q e.

(* With the switch on (dont_validate_unsafe = true), the mapping's
   equation check does not run: the result never is its refusal, and
   does not depend on the target's decider. *)
Definition delta_checked_switch_on : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E : Type)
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
    (dp dp' : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att2 Obj)
    (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (pre post : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E),
    delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec true dp M J A q pre post
    = delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec true dp' M J A q pre post
    /\ forall err,
         delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
           Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec true dp M J A q pre post <> dsat_map_refused err.

(* With the switch off, the mapping's equation check runs first: when
   it refuses, that refusal is the answer, before Delta or any gate. *)
Definition delta_checked_map_first : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E : Type)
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
    (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att2 Obj)
    (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (pre post : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E)
    (err : eqs_error V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj),
    map_eqs_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec false dp M = eqs_bad err ->
    delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec false dp M J A q pre post = dsat_map_refused err.

(* Below the cell gate, once the mapping check and Delta went through
   and validate/validateMore passed, a failing equation refuses the
   result with checkSatisfaction's complaint. *)
Definition delta_checked_gate_below : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E : Type)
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
    (b : bool)
    (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att2 Obj)
    (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (pre post : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E)
    (out : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
    (n : nat)
    (err : sat_error V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    (forall e, map_eqs_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                 b dp M <> eqs_bad e) ->
    delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A = dl_ok out ->
    delta_cells En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J = dl_ok n ->
    n < delta_sat_limit ->
    pre out = None ->
    delta_sat_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      M J q = Some err ->
    delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec b dp M J A q pre post = dsat_unsat err.

(* At or above the cell gate, neither checkSatisfaction nor
   validate/validateMore runs: the result does not depend on the
   result's decider q or on pre, and is never their refusal. *)
Definition delta_checked_gate_above : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E : Type)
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
    (b : bool)
    (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att2 Obj)
    (q q' : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (pre pre' post : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E)
    (n : nat),
    delta_cells En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J = dl_ok n ->
    delta_sat_limit <= n ->
    delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec b dp M J A q pre post
    = delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec b dp M J A q' pre' post
    /\ (forall err,
          delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
            Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
            Obj_eq_dec b dp M J A q pre post <> dsat_unsat err)
    /\ (forall c,
          delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
            Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
            Obj_eq_dec b dp M J A q pre post <> dsat_pre_refused c).

(* What acceptance guarantees: out is Delta's result; with the switch
   off the mapping's equations were checked and held; below the cell
   gate validate/validateMore passed and every equation of S holds at
   every row; below the row gate DeltaInstance's validate passed. *)
Definition delta_checked_ok_sound : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E : Type)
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
    (b : bool)
    (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att2 Obj)
    (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (pre post : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj -> option E)
    (out : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj),
    delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec b dp M J A q pre post = dsat_ok out ->
    delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A = dl_ok out
    /\ (b = false ->
        map_eqs_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
          Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec false dp M = eqs_ok)
    /\ (exists n,
          delta_cells En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec M J = dl_ok n
          /\ (n < delta_sat_limit ->
              pre out = None
              /\ delta_satisfies V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                   En2_eq_dec M J q))
    /\ (exists k,
          delta_row_count En1_eq_dec En2_eq_dec M J = dl_ok k
          /\ (k < delta_sat_limit -> post out = None)).
