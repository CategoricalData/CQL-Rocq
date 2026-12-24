(* Piece eval-coeval-simp: co-eval of a query on an instance J read
   through J's own simplification, as CQL's CoEvalInstance reads
   J.algebra() for a literal J.
   Given a query Q: S -> T (rel_query.v) and an instance J on T, given
   as its schema JS, its saturated tables JT (base_saturate.v), its raw
   type algebra JA (base_talg.v) and the result R of simplifying JA
   (base_talg_simplify.v: the type algebra that remains, ts_talg R, and
   the definitions of the generators removed, ts_defs R), build coeval
   Q J exactly as eval_coeval_pres.v and eval_coeval.v do, except where
   J's type algebra is read:
     - J's labelled nulls in the result (tagged inr) are the generators
       of ts_talg R (CQL: J.algebra().talg().sks, which for a literal J
       is talg.talg.out, the generators that remain);
     - J's type-side equations in the result are the equations of
       ts_talg R, without the definitions (CQL:
       J.algebra().talg().allEqs(), the equations of talg.talg.out;
       the definitions are held apart in subst);
     - J's value of attribute att at row j is the raw value (the
       generator j.att, read from JA as eval_coeval_pres.v reads it)
       with the definitions of R applied (ts_simpl, which cannot fail),
       so a cell the simplification defined away has its definition as
       value (CQL: J.algebra().att(att, j) = reprT0(inRight(j, att)) =
       talg.simpl(Term.Sk(y))). A cell with no raw value stops with
       ce_no_att_value j att, as in eval_coeval_pres.v.
   Everything else is the code, used as it is: the generators
   and copied nulls per row, the WHERE and foreign-key equations
   (eval_coeval_pres.v), the two wrong-schema tests (the same tests as
   eval_coeval_check.v, in the same order), and after the presentation
   the collage, the divergence pre-check, saturation, the type algebra
   of the result, its simplification and the consistency check
   (eval_coeval.v's coeval_tables, the same steps in the same order).
   The answer types are those of the files.
   Every function computes; the only loop is saturation's, bounded by
   `fuel`. Every lookup that can fail gives an error value.
   Not here: computing R from J (base_talg_simplify.talg_simplify_inst,
   with J's equation order and talg_reduction, both the caller's);
   js.reduce, which CQL's reprT0 applies when the typeside has Java
   types (not in this slice); J that is not a literal instance (an
   eval instance, whose algebra is EvalAlgebra); display names;
   transforms, the unit and the counit.
   Sources: CQL CoEvalInstance lines
   57-112 and 228-255, Algebra.TAlg / talg() / allEqs, InitialAlgebra
   talg0 / att / reprT0, TalgSimplifier simpl / subst / out; eval_coeval_pres.v, eval_coeval_check.v, eval_coeval.v,
   base_talg_simplify.v.*)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_instance
  Spec.base_decide Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_query.
From CqlCoq Require Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.eval_coeval Spec.base_talg_simplify Spec.base_consistency
  Spec.sigma_check Spec.base_map_comp.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The presentation, J read through its simplification.               *)
(* ------------------------------------------------------------------ *)

Section CoEvalSimpPres.

  (* As in eval_coeval_pres.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1
     those of S (Q's source); En2, Fk2, Att2 those of T (Q's target,
     J's schema); Gen, Sk the generators and labelled nulls of J's
     presentation. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation QRY := (query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation SCH2 := (schema V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation tables := (sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation simp :=
    (Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj).
  Local Abbreviation G := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation K := (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2).
  Local Abbreviation req := (inst_eq V Ty Sym Fk1 Att1 G K Obj).
  Local Abbreviation err :=
    (Spec.eval_coeval_pres.coeval_error V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation res :=
    (Spec.eval_coeval_pres.coeval_result V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
       Sk Obj).

  (* The pieces, with this section's arguments filled in. *)
  Local Abbreviation ce_block :=
    (Spec.eval_coeval_pres.ce_block V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
       En2_eq_dec).
  Local Abbreviation ce_eq_if :=
    (Spec.eval_coeval_pres.ce_eq_if V Ty Sym Fk1 Att1 En2 Att2 Sk Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
       Att2_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ce_up :=
    (Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2 Sk Obj).
  Local Abbreviation ce_copy :=
    (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En2 Att2 Sk Obj).
  Local Abbreviation ce_per_row :=
    (Spec.eval_coeval_pres.ce_per_row V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk
       Obj En2_eq_dec).
  Local Abbreviation ce_fk_eqs :=
    (Spec.eval_coeval_pres.ce_fk_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
       Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ce_where_eqs :=
    (Spec.eval_coeval_pres.ce_where_eqs V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
       Att2_eq_dec Sk_eq_dec Obj_eq_dec).

  (* J's value of attribute att at row j, read through R: the raw value
     (the generator j.att when it is a generator of JA, as
     eval_coeval_pres.v reads it) with R's definitions applied; None
     when j.att is not a generator of JA.  CQL: J.algebra().att(att, j)
     = reprT0(inRight(j, att)) = talg.simpl(Term.Sk(inRight(j, att))),
     simpl being t.replaceHead(subst, null). *)
  Definition ces_att_value (JA : ta) (R : simp) (j : nat) (att : Att2)
      : option (talg_term V Ty Sym Sk Att2 Obj) :=
    match talg_att_value Att2_eq_dec Sk_eq_dec JA j att with
    | None => None
    | Some y =>
        Some (Spec.base_talg_simplify.ts_simpl Att2_eq_dec Sk_eq_dec
                (Spec.base_talg_simplify.ts_defs R) y)
    end.

  (* Family 6 through R: the attribute att of t, at row j:
       J's value of att at j read through R (nulls tagged inr)
         = Q's return term for att, copied to (_, j, t).
     The return term is looked up before J's value, as in CQL and in
     eval_coeval_pres.v's ce_att_eqs.  CQL lines 228-255. *)
  Definition ces_att_eqs (JA : ta) (R : simp) (Q : QRY) (t : En2) (j : nat)
      (att : Att2) : list req + err :=
    match q_att_of Att2_eq_dec Q att with
    | None => inr (Spec.eval_coeval_pres.ce_no_return att)
    | Some r =>
        match ces_att_value JA R j att with
        | None => inr (Spec.eval_coeval_pres.ce_no_att_value j att)
        | Some y => inl (ce_eq_if (ce_up y) (ce_copy j t r))
        end
    end.

  (* Families 4, 5, 6 at row j of t, in that order, as eval_coeval_pres.v's
     ce_row_eqs, with family 6 read through R. *)
  Definition ces_row_eqs (JS : SCH2) (JT : tables) (JA : ta) (R : simp)
      (Q : QRY) (t : En2) (j : nat) : list req + err :=
    match ce_block Q t with
    | inr e => inr e
    | inl b =>
        match Spec.eval_coeval_pres.ce_all
                (fun p => ce_fk_eqs JT Q t j (fst p) (snd p))
                (fks_from En2_eq_dec Fk2_eq_dec JS t) with
        | inr e => inr e
        | inl fes =>
            match Spec.eval_coeval_pres.ce_all
                    (fun p => ces_att_eqs JA R Q t j (fst p))
                    (atts_from En2_eq_dec Att2_eq_dec JS t) with
            | inr e => inr e
            | inl aes => inl (ce_where_eqs b t j ++ fes ++ aes)
            end
        end
    end.

  (* coeval Q J as a presentation over Q's source schema, J read through
     R. Steps in CQL's order, the first failure reported, as
     eval_coeval_pres.v's coeval_pres:
       1. generators and the copied labelled nulls, row by row;
       2. labelled nulls: the generators of ts_talg R first (CQL lines
          81-85, J.algebra().talg().sks), then the copies;
       3. equations: the equations of ts_talg R (CQL lines 99-112,
          J.algebra().talg().allEqs()), then row by row the WHERE,
          foreign-key and attribute equations, the attribute values read
          through R (lines 114-259). *)
  Definition coeval_pres_simp (JS : SCH2) (JT : tables) (JA : ta) (R : simp)
      (Q : QRY) : res :=
    match ce_per_row JS JT
            (Spec.eval_coeval_pres.ce_row_gens V Ty Sym En1 Fk1 Att1 En2 Fk2
               Att2 Obj En2_eq_dec Q) with
    | inr e => Spec.eval_coeval_pres.ce_err e
    | inl gs =>
    match ce_per_row JS JT
            (Spec.eval_coeval_pres.ce_row_sks V Ty Sym En1 Fk1 Att1 En2 Fk2
               Att2 Sk Obj En2_eq_dec Q) with
    | inr e => Spec.eval_coeval_pres.ce_err e
    | inl ss =>
    match ce_per_row JS JT (ces_row_eqs JS JT JA R Q) with
    | inr e => Spec.eval_coeval_pres.ce_err e
    | inl es =>
        Spec.eval_coeval_pres.ce_ok
          (Build_inst_pres (q_src Q) gs
             (Spec.eval_coeval_pres.ce_talg_sks V Ty Sym En2 Att2 Sk Obj
                (Spec.base_talg_simplify.ts_talg R) ++ ss)
             (Spec.eval_coeval_pres.ce_talg_eqs V Ty Sym Fk1 Att1 En2 Att2 Sk
                Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                (Spec.base_talg_simplify.ts_talg R) ++ es))
    end end end.

End CoEvalSimpPres.

Arguments ces_att_value {V Ty Sym Att2 Sk Obj} Att2_eq_dec Sk_eq_dec JA R j att.
Arguments ces_att_eqs
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Att2_eq_dec Sk_eq_dec Obj_eq_dec JA R Q t j att.
Arguments ces_row_eqs
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA R Q t j.
Arguments coeval_pres_simp
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA R Q.

(* ------------------------------------------------------------------ *)
(* The two tests, then the presentation; then the tables.             *)
(* ------------------------------------------------------------------ *)

Section CoEvalSimpTables.

  (* As in eval_coeval_check.v and eval_coeval.v. *)
  Variables TE IM OK OV NM RT OX : Type.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation SRX := (Spec.sigma_check.sch_rx TE IM OK OV NM RT OX).
  Local Abbreviation SCH2 := (schema V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation QRY := (query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tables2 := (sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ta2 := (talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation simp2 :=
    (Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj).
  Local Abbreviation G := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation K := (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2).
  Local Abbreviation col1 := (collage V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation dec1 := (decider V Ty En1 Sym Fk1 Att1 G K Obj col1).
  Local Abbreviation CRES :=
    (Spec.eval_coeval_check.coeval_checked_result TE IM OK OV NM RT OX V Ty
       En1 Sym Fk1 Att1 En2 Fk2 Att2 Sk Obj).
  Local Abbreviation RES :=
    (Spec.eval_coeval.coeval_tables_result TE IM OK OV NM RT OX V Ty Sym En1
       Fk1 Att1 En2 Fk2 Att2 Sk Obj).
  Local Abbreviation G_eq_dec :=
    (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  Local Abbreviation K_eq_dec :=
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
       Att2_eq_dec).

  (* The two wrong-schema tests of eval_coeval_check.v's coeval_checked,
     the same functions in the same order, then coeval_pres_simp in
     place of coeval_pres. *)
  Definition coeval_checked_simp (XJ XQ : SRX) (JS : SCH2) (JT : tables2)
      (JA : ta2) (R : simp2) (Q : QRY) : CRES :=
    if Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
         OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XJ XQ
    then
      if Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec
           Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
           (q_dst Q) JS
      then
        Spec.eval_coeval_check.cec_ran
          (coeval_pres_simp V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
             Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
             Obj_eq_dec JS JT JA R Q)
      else Spec.eval_coeval_check.cec_eval_refused (q_dst Q) JS
    else Spec.eval_coeval_check.cec_type_refused XJ XQ.

  (* coeval Q J as tables, J read through R. The arguments o d fuel
     order reduction require fast are those of eval_coeval.v's
     coeval_tables, and are for the result's own collage, saturation
     and simplification, not for J's; J's simplification is R. The
     steps after the presentation are coeval_tables's, in its order. *)
  Definition coeval_tables_simp (o : diverge_opts) (d : dec1) (fuel : nat)
      (order : list nat) (reduction : Z) (require fast : bool)
      (XJ XQ : SRX) (JS : SCH2) (JT : tables2) (JA : ta2) (R : simp2)
      (Q : QRY) : RES :=
    match coeval_checked_simp XJ XQ JS JT JA R Q with
    | Spec.eval_coeval_check.cec_type_refused h t =>
        Spec.eval_coeval.cv_stop (Spec.eval_coeval.cv_type_refused h t)
    | Spec.eval_coeval_check.cec_eval_refused t h =>
        Spec.eval_coeval.cv_stop (Spec.eval_coeval.cv_eval_refused t h)
    | Spec.eval_coeval_check.cec_ran (Spec.eval_coeval_pres.ce_err e) =>
        Spec.eval_coeval.cv_stop (Spec.eval_coeval.cv_pres e)
    | Spec.eval_coeval_check.cec_ran (Spec.eval_coeval_pres.ce_ok P) =>
        match Spec.eval_coeval.coeval_collage order P with
        | None => Spec.eval_coeval.cv_stop (Spec.eval_coeval.cv_bad_order order)
        | Some C =>
            let S := q_src Q in
            match saturate_guarded En1_eq_dec Fk1_eq_dec G_eq_dec o d fuel S C with
            | gr_may_diverge fk =>
                Spec.eval_coeval.cv_stop (Spec.eval_coeval.cv_diverge fk)
            | gr_run (run_stop w) =>
                Spec.eval_coeval.cv_stop (Spec.eval_coeval.cv_sat w)
            | gr_run (run_ok T) =>
                match talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                        Fk1_eq_dec Att1_eq_dec G_eq_dec K_eq_dec Obj_eq_dec
                        S C T with
                | ta_stop w => Spec.eval_coeval.cv_stop (Spec.eval_coeval.cv_talg w)
                | ta_ok A =>
                    match Spec.base_talg_simplify.talg_simplify V_eq_dec
                            Ty_eq_dec Sym_eq_dec Att1_eq_dec K_eq_dec
                            Obj_eq_dec A reduction with
                    | Spec.base_talg_simplify.ts_fail w =>
                        Spec.eval_coeval.cv_stop (Spec.eval_coeval.cv_simp w)
                    | Spec.base_talg_simplify.ts_ok R' =>
                        match Spec.base_consistency.consistency_check_sized
                                V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
                                K_eq_dec Obj_eq_dec
                                (Spec.eval_coeval.coeval_size En1_eq_dec S T)
                                require fast
                                (sch_ts S)
                                (Spec.base_talg_simplify.ts_talg R') with
                        | Spec.base_consistency.cons_refused A' =>
                            Spec.eval_coeval.cv_stop
                              (Spec.eval_coeval.cv_inconsistent A')
                        | Spec.base_consistency.cons_accepted =>
                            Spec.eval_coeval.cv_ok
                              (Spec.eval_coeval.mk_coeval_tables_out P C T A R')
                        end
                    end
                end
            end
        end
    end.

End CoEvalSimpTables.

Arguments coeval_checked_simp
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA R Q.
Arguments coeval_tables_simp
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
  o d fuel order reduction require fast XJ XQ JS JT JA R Q.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/eval_coeval_simp.v). Statements only.      *)
(* ------------------------------------------------------------------ *)

(* When J's simplification R defined nothing (ts_defs R = []) and the
   type algebra that remains, ts_talg R, is J's raw type algebra JA,
   the presentation read through R is the coeval_pres on JA:
   the same presentation, or the same error. *)
Definition coeval_pres_simp_no_defs : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    Spec.base_talg_simplify.ts_defs R = [] ->
    Spec.base_talg_simplify.ts_talg R = JA ->
    coeval_pres_simp (Gen := Gen) V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
      JS JT JA R Q
    = Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q.

(* When J's simplification R defined nothing and ts_talg R is JA, co-eval
   read through R gives the coeval_tables's answer on JA, with
   the same other arguments: the same tables or the same stop. *)
Definition coeval_tables_simp_no_defs : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : diverge_opts)
         (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    Spec.base_talg_simplify.ts_defs R = [] ->
    Spec.base_talg_simplify.ts_talg R = JA ->
    coeval_tables_simp TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
      o d fuel order reduction require fast XJ XQ JS JT JA R Q
    = Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
        NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
        Obj_eq_dec o d fuel order reduction require fast XJ XQ JS JT JA Q.
