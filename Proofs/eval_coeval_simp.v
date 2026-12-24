(* Proofs for piece eval-coeval-simp. Statements: Spec/eval_coeval_simp.v.
   Proves coeval_pres_simp_no_defs and coeval_tables_simp_no_defs.
   Plan: with no definitions (ts_defs R = []) the substitution ts_simpl is the
   identity, so each attribute value read through R is the raw read through JA;
   ces_att_eqs / ces_row_eqs then agree with the ce_att_eqs / ce_row_eqs
   pointwise (a ce_all congruence lemma taking pointwise hypotheses, so no
   functional extensionality); with ts_talg R = JA the remaining steps of the
   presentation are the same terms. The tables statement follows from the
   presentation: the two wrong-schema tests are the same, coeval_checked_simp
   and coeval_checked agree once their presentations agree, and the steps after
   the presentation are the same code. *)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_instance
  Spec.base_decide Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_query.
From CqlCoq Require Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.eval_coeval Spec.base_talg_simplify Spec.base_consistency
  Spec.sigma_check Spec.base_map_comp Spec.eval_coeval_simp.

Set Warnings "-register-all".

(* Local argument conventions of the term constructors, as in the spec files. *)
Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Substitution with no definitions is the identity.                   *)
(* ------------------------------------------------------------------ *)

Section NoDefsSimpl.

  Variables V Ty Sym Sk Att Obj : Type.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.

  Fixpoint ts_simpl_nil_t (t : Spec.base_talg.talg_term V Ty Sym Sk Att Obj)
      {struct t}
      : Spec.base_talg_simplify.ts_simpl Att_eq_dec Sk_eq_dec [] t = t :=
    match t as t0 return
      Spec.base_talg_simplify.ts_simpl Att_eq_dec Sk_eq_dec [] t0 = t0
    with
    | t_var v => eq_refl
    | t_sym f args =>
        f_equal (t_sym f)
          ((fix go (l : list (Spec.base_talg.talg_term V Ty Sym Sk Att Obj))
               : map (Spec.base_talg_simplify.ts_simpl Att_eq_dec Sk_eq_dec []) l = l :=
              match l with
              | [] => eq_refl
              | u :: l' => f_equal2 cons (ts_simpl_nil_t u) (go l')
              end) args)
    | t_sk y => eq_refl
    | t_obj o ty => eq_refl
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    end.

End NoDefsSimpl.

Arguments ts_simpl_nil_t {V Ty Sym Sk Att Obj} Att_eq_dec Sk_eq_dec t.

(* ------------------------------------------------------------------ *)
(* Pointwise congruence of the answer list (no functional extensionality). *)
(* ------------------------------------------------------------------ *)

Lemma ce_all_congr_nd {A B E : Type} (f g : A -> list B + E) (l : list A) :
  (forall a, f a = g a) ->
  Spec.eval_coeval_pres.ce_all f l = Spec.eval_coeval_pres.ce_all g l.
Proof.
  intro H. induction l as [|a l IH]; [reflexivity|].
  cbn [Spec.eval_coeval_pres.ce_all]. rewrite H.
  destruct (g a) as [bs|e]; [|reflexivity].
  rewrite IH. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The presentation.                                                   *)
(* ------------------------------------------------------------------ *)

Section NoDefsPres.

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

  (* J's value of att at j through R is the raw read when R defines nothing. *)
  Lemma ces_att_value_nd (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
      (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj)
      (j : nat) (att : Att2) :
    Spec.base_talg_simplify.ts_defs R = [] ->
    Spec.eval_coeval_simp.ces_att_value Att2_eq_dec Sk_eq_dec JA R j att
    = Spec.base_talg.talg_att_value Att2_eq_dec Sk_eq_dec JA j att.
  Proof.
    intro H. unfold Spec.eval_coeval_simp.ces_att_value.
    rewrite H.
    destruct (Spec.base_talg.talg_att_value Att2_eq_dec Sk_eq_dec JA j att) as [y|].
    - rewrite (ts_simpl_nil_t Att2_eq_dec Sk_eq_dec y). reflexivity.
    - reflexivity.
  Qed.

  Lemma ces_att_eqs_nd (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
      (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj)
      (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (t : En2) (j : nat) (att : Att2) :
    Spec.base_talg_simplify.ts_defs R = [] ->
    Spec.eval_coeval_simp.ces_att_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JA R Q t j att
    = @Spec.eval_coeval_pres.ce_att_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JA Q t j att.
  Proof.
    intro H.
    unfold Spec.eval_coeval_simp.ces_att_eqs, Spec.eval_coeval_pres.ce_att_eqs.
    destruct (Spec.rel_query.q_att_of Att2_eq_dec Q att) as [r|]; [|reflexivity].
    rewrite (ces_att_value_nd JA R j att H).
    destruct (Spec.base_talg.talg_att_value Att2_eq_dec Sk_eq_dec JA j att) as [y|];
      reflexivity.
  Qed.

  (* The attribute loop of a row, with the same list. *)
  Lemma atts_loop_nd (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
      (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
      (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj)
      (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (t : En2) (j : nat) :
    Spec.base_talg_simplify.ts_defs R = [] ->
    Spec.eval_coeval_pres.ce_all
      (fun p => Spec.eval_coeval_simp.ces_att_eqs V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
         JA R Q t j (fst p))
      (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec JS t)
    = Spec.eval_coeval_pres.ce_all
      (fun p => @Spec.eval_coeval_pres.ce_att_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
         JA Q t j (fst p))
      (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec JS t).
  Proof.
    intro H. apply ce_all_congr_nd. intro p.
    apply ces_att_eqs_nd. exact H.
  Qed.

  Lemma ces_row_eqs_nd (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
      (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj)
      (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (t : En2) (j : nat) :
    Spec.base_talg_simplify.ts_defs R = [] ->
    Spec.eval_coeval_simp.ces_row_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
      JS JT JA R Q t j
    = @Spec.eval_coeval_pres.ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
      JS JT JA Q t j.
  Proof.
    intro H.
    unfold Spec.eval_coeval_simp.ces_row_eqs, Spec.eval_coeval_pres.ce_row_eqs.
    rewrite (atts_loop_nd JS JA R Q t j H).
    reflexivity.
  Qed.

  Lemma per_row_nd (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
      (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj)
      (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) :
    Spec.base_talg_simplify.ts_defs R = [] ->
    @Spec.eval_coeval_pres.ce_per_row V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj En2_eq_dec _ JS JT
      (Spec.eval_coeval_simp.ces_row_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
         Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
         JS JT JA R Q)
    = @Spec.eval_coeval_pres.ce_per_row V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj En2_eq_dec _ JS JT
      (@Spec.eval_coeval_pres.ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
         Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
         JS JT JA Q).
  Proof.
    intro H. unfold Spec.eval_coeval_pres.ce_per_row.
    apply ce_all_congr_nd. intro t.
    apply ce_all_congr_nd. intro j.
    apply ces_row_eqs_nd. exact H.
  Qed.

  Lemma pres_nd (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
      (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj)
      (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) :
    Spec.base_talg_simplify.ts_defs R = [] ->
    Spec.base_talg_simplify.ts_talg R = JA ->
    Spec.eval_coeval_simp.coeval_pres_simp V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
      JS JT JA R Q
    = Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q.
  Proof.
    intros H1 H2.
    unfold Spec.eval_coeval_simp.coeval_pres_simp, Spec.eval_coeval_pres.coeval_pres.
    rewrite H2.
    rewrite (per_row_nd JS JT JA R Q H1).
    reflexivity.
  Qed.

End NoDefsPres.

(* ------------------------------------------------------------------ *)
(* The first statement.                                                *)
(* ------------------------------------------------------------------ *)

Lemma coeval_pres_simp_no_defs_proof : Spec.eval_coeval_simp.coeval_pres_simp_no_defs.
Proof.
  unfold Spec.eval_coeval_simp.coeval_pres_simp_no_defs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA R Q H1 H2.
  apply pres_nd; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The tables: the two tests, the presentation, then the same steps.   *)
(* ------------------------------------------------------------------ *)

Lemma coeval_tables_simp_no_defs_proof : Spec.eval_coeval_simp.coeval_tables_simp_no_defs.
Proof.
  unfold Spec.eval_coeval_simp.coeval_tables_simp_no_defs.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
    o d fuel order reduction require fast XJ XQ JS JT JA R Q H1 H2.
  unfold Spec.eval_coeval_simp.coeval_tables_simp, Spec.eval_coeval.coeval_tables.
  unfold Spec.eval_coeval_simp.coeval_checked_simp, Spec.eval_coeval_check.coeval_checked.
  rewrite (pres_nd V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA R Q H1 H2).
  reflexivity.
Qed.

Print Assumptions coeval_pres_simp_no_defs_proof.
Print Assumptions coeval_tables_simp_no_defs_proof.
