(* Proof of rdec_m1_sk (Proofs/rel_delta_eq_eval_cv_sh_m_part1_gaps.v):
   every labelled null of P has a value under rsh_kv, a closed JA term of
   its type. Two kinds of null:
     inr y      a null of J's type algebra, read as t_sk y; its type in P
                is its first type in talg_sks JA (P lists J's nulls first);
     inl (v, j, t)  a copy of the type-sorted FROM variable v = sk_name m
                of t's block, at row j of J; v names the null x'.a of
                DO = Delta_F(y(t)) (x' a row of y(t) at en', a: en' -> ty
                an attribute of T); x''s representative is a path from t
                to en', walked in J from j to a row y at en'; the value is
                the null y.a of JA, which has type ty (rows of J are
                distinct, so y.a has one type in JA). *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
From CqlCoq Require Import Proofs.pi_coquery Proofs.eval_coeval_chain_pres
  Proofs.pi_repr Proofs.delta_inst_valid Proofs.eval_coeval
  Proofs.base_saturate Proofs.rel_delta_eq_eval_cv_iface
  Proofs.rel_delta_eq_eval_cv_gens Proofs.delta_ynames_distinct
  Proofs.rel_delta_eq_eval_cv_sh_iface
  Proofs.rel_delta_eq_eval_cv_sh_m_part1_gaps
  Proofs.rel_delta_eq_eval_cv_sh_m_part1_fk
  Proofs.rel_delta_eq_eval_cv_sh_m_part1_gen.
From CqlCoq Require Proofs.base_talg Proofs.base_inst_model_sound_lookup
  Proofs.base_inst_model_sound_part1 Proofs.base_saturate_correct.
Import Spec.pi_coquery.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments ce_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_block {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_ytab {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_sk0 {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.

(* ---- the sort of a null of A ---- *)

Lemma m1s_sk_sort {V Ty En Sym Fk Att Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (A : talg V Ty Sym Sk Att Obj) (ms : list (Obj * Ty)) g ty :
  Spec.base_term_type.assoc_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) g
    (talg_sks A) = Some ty ->
  Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec
    Att_eq_dec Sk_eq_dec Obj_eq_dec S A ms (t_sk g) = Some (inl ty).
Proof.
  intro H. unfold Spec.base_inst_model_sound.ims_talg_sort,
    Spec.base_decide_sound.sort_of.
  apply Proofs.base_inst_model_sound_lookup.ks_sk_iff.
  cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
    col_to_kb Spec.base_inst_model_sound.ims_talg_theory].
  rewrite Proofs.base_inst_model_sound_lookup.sk_lk.
  replace (col_sks (Spec.pi_inst.pi_dec_collage
             (Spec.base_inst_model_sound.ims_talg_pres S A) ms))
    with (talg_sks A) by (destruct ms; reflexivity).
  rewrite <- Proofs.base_inst_model_sound_part1.assoc_key, H. reflexivity.
Qed.

(* ---- J's nulls come first in P ---- *)

Lemma m1s_lookup_inr {G Y X : Type}
    (dY : forall x y : Y, {x = y} + {x <> y})
    (dK : forall x y : G + Y, {x = y} + {x <> y})
    (l : list (Y * X)) (ss : list ((G + Y) * X)) (y : Y) (v : X) :
  (forall k w, In (k, w) ss -> exists z, k = inl z) ->
  key_lookup dK (inr y) (map (fun p => (inr (fst p), snd p)) l ++ ss) = Some v ->
  Spec.base_term_type.assoc_lookup dY y l = Some v.
Proof.
  intros Hss. induction l as [|[y' w] l IH]; cbn [map app fst snd].
  - intro H. apply key_lookup_in in H. destruct (Hss _ _ H) as [z E].
    discriminate E.
  - cbn [key_lookup Spec.base_term_type.assoc_lookup].
    destruct (dK (inr y) (inr y')) as [E|N]; destruct (dY y y') as [E'|N'].
    + intro H. exact H.
    + injection E as E. contradiction.
    + subst. exfalso. apply N. reflexivity.
    + exact IH.
Qed.

(* ---- the nulls of P (coeval_pres) ---- *)

Section Sks.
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

  Lemma m1s_sks_split JS JT JA Q P :
    Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
    = Spec.eval_coeval_pres.ce_ok P ->
    exists ss,
      inst_sks P = Spec.eval_coeval_pres.ce_talg_sks V Ty Sym En2 Att2 Sk Obj JA ++ ss
      /\ forall k ty, In (k, ty) ss ->
           exists v j t b, k = inl (v, j, t) /\
             In t (Spec.base_schema.sch_ens JS) /\
             In j (sat_en En2_eq_dec JT t) /\
             Spec.rel_query.q_block_of En2_eq_dec Q t = Some b /\
             In (v, ty) (Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b)).
  Proof.
    unfold Spec.eval_coeval_pres.coeval_pres, Spec.eval_coeval_pres.ce_per_row.
    match goal with |- context [match ?x with inl _ => _ | inr _ => _ end] =>
      destruct x as [gs|e] eqn:Eg; [|discriminate] end.
    match goal with |- context [match ?x with inl _ => _ | inr _ => _ end] =>
      destruct x as [ss|e] eqn:Es; [|discriminate] end.
    match goal with |- context [match ?x with inl _ => _ | inr _ => _ end] =>
      destruct x as [es|e] eqn:Ee; [|discriminate] end.
    intro H; inversion H; subst P; clear H. cbn [inst_sks].
    exists ss. split; [reflexivity|].
    intros k ty Hin.
    destruct (cep_per_row_in _ _ _ _ _ _ _ _ _ En2_eq_dec JS JT _ ss Es _ Hin)
      as [t [j [bs [Ht [Hj [Hf Hb]]]]]].
    unfold Spec.eval_coeval_pres.ce_row_sks, Spec.eval_coeval_pres.ce_block in Hf.
    destruct (Spec.rel_query.q_block_of En2_eq_dec Q t) as [b|] eqn:Eb;
      [|discriminate].
    inversion Hf; subst bs; clear Hf.
    apply in_map_iff in Hb. destruct Hb as [[v ty'] [He Hv]]. cbn in He.
    inversion He; subst.
    exists v, j, t, b. auto.
  Qed.
End Sks.

(* ---- the entity of t in cs ---- *)

Lemma m1s_ent_of {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (cs : list (cq_ent V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)) t b :
  Spec.base_term_type.assoc_lookup En2_eq_dec t
    (map (fun c => (ce_en c, ce_block c)) cs) = Some b ->
  exists c, cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs t = Some c
    /\ In c cs /\ ce_en c = t /\ ce_block c = b.
Proof.
  induction cs as [|c cs IH]; cbn; [discriminate|].
  destruct (En2_eq_dec t (ce_en c)) as [E|N].
  - intro H. injection H as <-. exists c. auto.
  - intro H. destruct (IH H) as [c' [H1 [H2 [H3 H4]]]]. exists c'. auto.
Qed.

(* ---- the null numbered m ---- *)

Lemma m1s_null {V Y Ty : Type} (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (sk_name : nat -> V) :
  (forall n m, sk_name n = sk_name m -> n = m) ->
  forall (l : list (Y * Ty)) n m p ty, In (m, (p, ty)) (cq_numbered n l) ->
  rsh_null V_eq_dec sk_name (sk_name m) n l = Some p.
Proof.
  intros Hinj l. induction l as [|[p0 ty0] l IH]; intros n m p ty H.
  - unfold cq_numbered in H. cbn in H. contradiction.
  - unfold cq_numbered in H. cbn [length seq combine] in H. cbn [rsh_null].
    destruct H as [H|H].
    + injection H as <- <- <-.
      destruct (V_eq_dec (sk_name n) (sk_name n)) as [_|N];
        [reflexivity | exfalso; apply N; reflexivity].
    + destruct (V_eq_dec (sk_name n) (sk_name m)) as [E|N].
      * exfalso. apply Hinj in E. subst m. apply in_combine_l in H.
        apply in_seq in H. lia.
      * exact (IH (Datatypes.S n) m p ty H).
Qed.

(* ---- talg_gens ---- *)

Lemma m1s_talg_sks {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    sc C T (A : talg V Ty Sym Sk Att Obj) :
  talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = ta_ok A ->
  talg_sks A = talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T.
Proof.
  intro H. unfold talg_of in H.
  destruct (talg_col_eqs _ _ _ _ _ _ _ _ _ _); try discriminate H.
  destruct (talg_sch_eqs _ _ _ _ _ _ _ _ _ _ _); try discriminate H.
  injection H as <-. reflexivity.
Qed.

Section Gens.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.

Lemma m1s_gens_inr (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x a ty :
  In (inr (x, a), ty) (talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T) ->
  exists en, In en (Spec.base_schema.sch_ens sc) /\
    In x (sat_en En_eq_dec T en) /\
    In (a, (en, ty)) (first_keys Att_eq_dec (Spec.base_schema.sch_atts sc)).
Proof.
  unfold talg_gens. intro H. apply in_app_or in H as [H|H].
  - apply in_map_iff in H as [[s t] [E _]]. discriminate E.
  - apply in_flat_map in H as [en [Hen H]].
    apply in_flat_map in H as [x' [Hx H]].
    apply in_map_iff in H as [[a' ty'] [E Ha]]. cbn in E.
    injection E as E1 E2 E3. subst.
    exists en. split; [exact Hen|]. split; [exact Hx|].
    unfold atts_from in Ha. apply in_map_iff in Ha as [[a'' [en' ty'']] [E Ha]].
    cbn in E. injection E as E1 E2. subst.
    apply filter_In in Ha as [Ha Hb]. cbn in Hb.
    destruct (En_eq_dec en' en) as [->|]; [exact Ha|discriminate].
Qed.

Lemma m1s_gens_inr_unique (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x a ty1 ty2 :
  NoDup (map fst (sat_rows T)) ->
  In (inr (x, a), ty1) (talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T) ->
  In (inr (x, a), ty2) (talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T) ->
  ty1 = ty2.
Proof.
  intros ND H1 H2.
  destruct (m1s_gens_inr sc C T x a ty1 H1) as [en1 [_ [Hx1 Ha1]]].
  destruct (m1s_gens_inr sc C T x a ty2 H2) as [en2 [_ [Hx2 Ha2]]].
  pose proof (dyd_sat_en_unique En_eq_dec T en1 en2 x ND Hx1 Hx2) as <-.
  pose proof (dyd_map_fst_inj _ (dyd_first_keys_nodup Att_eq_dec _) _ _ Ha1 Ha2 eq_refl)
    as E.
  injection E as E. exact E.
Qed.
End Gens.

(* ---- the entity block and prep, for nulls ---- *)

Section Ent.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variables gen_name sk_name : nat -> V.
Variable size : nat.
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variable fuel : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

Lemma m1s_entity e sk0 c :
  cq_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M e sk0 = cq_ok c ->
  exists YT YA qY,
    cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e
      = cq_ok (YT, YA, ce_delta c, qY)
    /\ ce_ytab c = YT /\ ce_sk0 c = sk0
    /\ (forall v ty,
          In (v, ty) (Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from (ce_block c))) ->
          exists m p, v = sk_name m /\
            In (m, (p, ty)) (cq_numbered sk0
               (cq_nulls V Ty Sym En1 Fk1 Att1 Att2 Obj (ce_delta c)))).
Proof.
  intros H. unfold cq_entity in H.
  apply bind_inv in H as [prep [Hprep H]].
  destruct prep as [[[YT YA] DO] qY]. cbn in H.
  apply bind_inv in H as [reads [Hreads H]]. cbn in H.
  apply bind_inv in H as [jeqs [Hjeqs H]]. cbn in H.
  injection H as <-.
  exists YT, YA, qY.
  split; [exact Hprep |]. split; [reflexivity|]. split; [reflexivity|].
  intros v ty. cbn [ce_block Spec.rel_query.qb_from ce_delta].
  rewrite sks_of_app, sks_of_inl, sks_of_inr. cbn [app].
  intros H1. apply in_map_iff in H1 as [[m [p ty']] [E1 I1]].
  cbn in E1. injection E1 as E1 F1. subst.
  exists m, p. split; [reflexivity | exact I1].
Qed.

Lemma m1s_prep e YT YA DO qY :
  cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e
      = cq_ok (YT, YA, DO, qY) ->
  talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
       Att2_eq_dec cq_unit_eq_dec empty_set_eq_dec Obj_eq_dec
       (Spec.base_mapping.map_dst M)
       (inst_collage (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
          (Spec.base_mapping.map_dst M) tt e)) YT = ta_ok YA
  /\ Spec.delta_inst.dlo_talg DO = YA.
Proof.
  intro Hp.
  destruct (rdg_prep_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e YT YA DO qY Hp)
    as [HrepT HdelY].
  split.
  - unfold cq_prep in Hp.
    rewrite HrepT in Hp.
    destruct (talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                  Att2_eq_dec cq_unit_eq_dec empty_set_eq_dec Obj_eq_dec
                  (Spec.base_mapping.map_dst M)
                  (inst_collage (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                     (Spec.base_mapping.map_dst M) tt e)) YT) as [YA0 | w0] eqn:HA;
      [| discriminate Hp].
    destruct (dY fuel (inst_collage (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                     (Spec.base_mapping.map_dst M) tt e))) as [qY0 | w1];
      [| discriminate Hp].
    destruct (Spec.delta_inst.delta_inst _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
                          Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                          Fk2_eq_dec Att2_eq_dec cq_unit_eq_dec empty_set_eq_dec
                          Obj_eq_dec M YT YA0) as [DO0 | w2]; [| discriminate Hp].
    inversion Hp. subst. first [exact HA | reflexivity].
  - unfold Spec.delta_inst.delta_inst, Spec.delta_inst.dl_bind in HdelY.
    destruct (Spec.delta_inst.delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M YT) as [rows|w];
      [| discriminate].
    destruct (Spec.delta_inst.dl_map _ rows) as [data|w]; [| discriminate].
    destruct (Spec.delta_inst.dl_map _ (talg_eqs YA)) as [e1|w]; [| discriminate].
    destruct (Spec.delta_inst.dl_map _ (talg_sks YA)) as [e2|w]; [| discriminate].
    injection HdelY as <-. reflexivity.
Qed.
End Ent.

Theorem rdec_m1_sk_proof : rdec_m1_sk.
Proof.
  unfold rdec_m1_sk. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT Hts Hnd Hmwf Hresp HIS HwfI Hex HsatJ HTA Hgn Hsn Hdis Hdy
    Hq Hcv Hdd dl Hdl js ms Hincl k ty Hkl.
  pose proof (Proofs.eval_coeval.coeval_tables_ok_iff_proof TE IM OK OV NM RT OX
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast XJ XQ
    (Spec.base_mapping.map_dst F) JT JA Q out) as Hok.
  cbv zeta in Hok.
  destruct (proj1 Hok Hcv) as (P0 & C & T0 & A & R & Hout & HCHK & _).
  clear Hok.
  unfold Spec.eval_coeval_check.coeval_checked in HCHK.
  repeat match type of HCHK with
    | context [if ?b then _ else _] => destruct b; try discriminate HCHK
    end.
  injection HCHK as HP.
  assert (HPe : Spec.eval_coeval.cv_out_pres out = P0)
    by (rewrite Hout; reflexivity).
  rewrite HPe in Hkl.
  destruct (m1s_sks_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP)
    as [ss [Hss Hssk]].
  rewrite Hss in Hkl.
  destruct k as [[[v j] t] | y].
  2:{
    (* a null of J *)
    pose proof (m1s_lookup_inr (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) _
                  (talg_sks JA) ss y ty
                  (fun k w H => match Hssk k w H with
                                | ex_intro _ v (ex_intro _ j (ex_intro _ t
                                    (ex_intro _ b (conj E _)))) =>
                                    ex_intro _ (v, j, t) E
                                end) Hkl) as Hy.
    exists (t_sk y). split; [reflexivity|].
    exact (m1s_sk_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
             Obj_eq_dec _ JA ms y ty Hy). }
  (* a copied FROM variable *)
  apply key_lookup_in in Hkl. apply in_app_or in Hkl as [Hkl|Hkl].
  { unfold Spec.eval_coeval_pres.ce_talg_sks in Hkl.
    apply in_map_iff in Hkl as [[y w] [E _]]. discriminate E. }
  destruct (Hssk _ _ Hkl) as [v' [j' [t' [b [E [Ht [Hj [Hb Hv]]]]]]]].
  injection E as <- <- <-.
  destruct (coquery_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F Q Hq) as [cs [Hcs [Hqens _]]].
  unfold Spec.rel_query.q_block_of in Hb. rewrite Hqens in Hb.
  destruct (m1s_ent_of En2_eq_dec cs t b Hb) as [c [Hento [Hcin [Hcen Hcb]]]].
  pose proof (entities_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F _ _ _ Hcs) as [_ Hall].
  destruct (Hall c Hcin) as [e0 [sk Hent0]].
  destruct (entity_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F e0 sk c Hent0) as [Hcen0 _].
  assert (He0 : e0 = t) by congruence. rewrite He0 in Hent0.
  destruct (m1s_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F t sk c Hent0)
    as (YT & YA & qY & Hprep & Hytab & Hsk0 & Hsks).
  rewrite <- Hcb in Hv.
  destruct (Hsks v ty Hv) as (m & p & Hvm & Hnum). subst v.
  destruct (m1s_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuelY F t YT YA _ qY Hprep)
    as [HA0 Htalg].
  destruct (rdg_prep_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuelY F t YT YA _ qY Hprep)
    as [HrepT _].
  assert (Hpin : In (p, ty) (talg_sks YA)).
  { rewrite <- Htalg. unfold cq_numbered in Hnum.
    exact (in_combine_r _ _ _ _ Hnum). }
  destruct p as [s | [x' a]]; [destruct s|].
  rewrite (m1s_talg_sks _ _ _ _ _ _ _ _ _ _ _ _ _ HA0) in Hpin.
  destruct (m1s_gens_inr En2_eq_dec Att2_eq_dec _ _ _ _ _ _ _ Hpin) as [en' [Hen' [Hx' Hatt]]].
  (* the representative of x' in y(t) is a path p from t to en' *)
  destruct (dyd_sat_en_in En2_eq_dec YT en' x' Hx') as [p1 Hp1].
  destruct (key_lookup_has _ _ Nat.eq_dec x' _ _ Hp1) as [[en'' p0] Hk].
  pose proof (key_lookup_in _ _ Nat.eq_dec _ _ _ Hk) as Hp0.
  pose proof (dyd_repr_nodup En2_eq_dec Fk2_eq_dec cq_unit_eq_dec dY fuelY
       (Spec.base_mapping.map_dst F) tt t YT HrepT) as HNY.
  pose proof (dyd_map_fst_inj _ HNY _ _ Hp0 Hp1 eq_refl) as Ep.
  injection Ep as -> ->.
  assert (Hrep : sat_repr YT x' = Some p1)
    by (unfold sat_repr; rewrite Hk; reflexivity).
  destruct (repr_rows_are_paths_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              HrepT Hp1) as [p [Hp Hend]].
  (* walking p in J from j *)
  destruct (dyd_sat_en_in En2_eq_dec JT t j Hj) as [tj Htj].
  assert (HSJ : saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ
                  (Spec.base_mapping.map_dst F) (inst_collage IJ) = run_ok JT).
  { unfold saturate_inst in HsatJ. rewrite HIS in HsatJ. exact HsatJ. }
  destruct (m1g_follow_total En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ _ _ JT HSJ
              p t en' j tj Hend Htj) as [y [ty0 [Hy Hyr]]].
  assert (Hwalk : rsh_walk Fk2_eq_dec JT j p1 = Some y).
  { rewrite Hp, m1g_walk_path. cbn [rsh_walk]. exact Hy. }
  (* J's null y.a *)
  pose proof (m1g_sat_en_of_row En2_eq_dec JT y en' ty0 Hyr) as Hyen.
  pose proof (Proofs.base_talg.talg_of_att_gens_proof _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HTA Hen' Hyen Hatt) as Hya.
  assert (Htav : talg_att_value Att2_eq_dec Sk_eq_dec JA y a = Some (t_sk (inr (y, a)))).
  { apply (proj2 (Proofs.base_talg.talg_att_value_spec_proof _ _ _ _ _ _
                    Att2_eq_dec Sk_eq_dec JA y a _)).
    split; [reflexivity|]. exists ty. exact Hya. }
  pose proof (Proofs.base_saturate_correct.sat_x En2_eq_dec Fk2_eq_dec Gen_eq_dec
    (Spec.base_mapping.map_dst F) (fun _ _ => True) (fun _ _ _ _ _ _ => I)
    dJ fuelJ (inst_collage IJ) JT (fun _ _ _ => I) HSJ) as (NDJ & _ & _).
  assert (Hlk : Spec.base_term_type.assoc_lookup
                  (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) (inr (y, a))
                  (talg_sks JA) = Some ty).
  { rewrite Proofs.base_inst_model_sound_part1.assoc_key.
    destruct (key_lookup_has _ _ (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                (inr (y, a)) _ _ Hya) as [ty' Hk'].
    rewrite Hk'. f_equal.
    pose proof (key_lookup_in _ _ _ _ _ _ Hk') as Hin'.
    rewrite (m1s_talg_sks _ _ _ _ _ _ _ _ _ _ _ _ _ HTA) in Hin', Hya.
    exact (m1s_gens_inr_unique En2_eq_dec Att2_eq_dec Sk_eq_dec _ _ JT y a ty' ty
             NDJ Hin' Hya). }
  exists (t_sk (inr (y, a))). split.
  - unfold rsh_kv, rsh_cs. rewrite Hcs, Hento, Hsk0.
    rewrite (m1s_null V_eq_dec sk_name Hsn _ _ _ _ _ Hnum).
    rewrite Hytab, Hrep, Hwalk. exact Htav.
  - exact (m1s_sk_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
             Obj_eq_dec _ JA ms (inr (y, a)) ty Hlk).
Qed.

Print Assumptions rdec_m1_sk_proof.
