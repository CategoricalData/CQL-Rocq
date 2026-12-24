(* Step cwf_round_1 of eval-coeval-chain-wf (adapted from
   eval_comp_law_coeval_s_round_1). Generic helpers are prefixed
   cv_round_1_. The statement's premise cwf_FB_gen needs the four bridge
   facts cwf_dedup_in, cwf_q1_vars_perm, cwf_struct, cwf_gen_uniq; as with
   cwf_B_sort, the step is proved relative to them in cwf_round_1_given, and
   cwf_round_1_proof is that applied to the bridge proofs. P1's presentation
   comes from its coeval_pres equation H20 (no run o1). *)
From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.eval_query_comp Spec.eval_coeval_chain Spec.base_saturate_correct
  Spec.base_decide_sound Spec.eval_coeval_sat_presents.
From CqlCoq Require Proofs.eval_comp_law_coeval_iface Proofs.eval_coeval_sat_presents.
From CqlCoq Require Import Proofs.eval_coeval_chain_wf_iface.
Import Proofs.eval_comp_law_coeval_iface.

(* ------------------------------------------------------------------ *)
(* Generic list helpers.                                               *)
(* ------------------------------------------------------------------ *)

Lemma cv_round_1_ce_all_in {A B E : Type} (f : A -> list B + E) (l : list A) :
  forall (bs : list B) (x : B),
    Spec.eval_coeval_pres.ce_all f l = inl bs -> In x bs ->
    exists a bs', In a l /\ f a = inl bs' /\ In x bs'.
Proof.
  induction l as [|a l IH]; intros bs x H Hx; cbn [Spec.eval_coeval_pres.ce_all] in H.
  - injection H as <-. contradiction.
  - destruct (f a) as [bs1|e] eqn:Fa; [|discriminate H].
    assert (Hc : exists r, Spec.eval_coeval_pres.ce_all f l = r) by (eexists; reflexivity).
    destruct Hc as [rl Ec].
    rewrite Ec in H.
    destruct rl as [cs|e2]; [|discriminate H].
    injection H as <-.
    apply in_app_or in Hx. destruct Hx as [Hx|Hx].
    + exists a, bs1. split; [left; reflexivity|]. split; assumption.
    + destruct (IH cs x Ec Hx) as (a' & bs' & Hin & Hf & Hxb).
      exists a', bs'. split; [right; exact Hin|]. split; assumption.
Qed.

Lemma cv_round_1_qb_in {V Ty En1 : Type} (l : list (V * (En1 + Ty))) (x : V) (en : En1) :
  In (x, en) (Spec.rel_query.qb_gens_of l) -> In (x, inl en) l.
Proof.
  induction l as [|[y [e|t]] l IH]; intro H; cbn in H.
  - contradiction.
  - destruct H as [H|H].
    + injection H as <- <-. left; reflexivity.
    + right. apply IH. exact H.
  - right. apply IH. exact H.
Qed.

Lemma cv_round_1_key {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) :
  forall (k : K) (v : X), NoDup (map fst l) -> In (k, v) l ->
    Spec.base_saturate.key_lookup K_eq_dec k l = Some v.
Proof.
  induction l as [|[k' w] l IH]; intros k v HN Hin.
  - contradiction.
  - cbn [map fst] in HN. inversion HN as [|k'' l'' Hnot HN']; subst.
    destruct Hin as [Heq|Hin].
    + injection Heq as <- <-. cbn [Spec.base_saturate.key_lookup].
      destruct (K_eq_dec k' k') as [_|n]; [reflexivity|].
      exfalso. apply n. reflexivity.
    + cbn [Spec.base_saturate.key_lookup].
      destruct (K_eq_dec k k') as [e|n].
      * exfalso. apply Hnot. rewrite <- e. exact (in_map fst l (k, v) Hin).
      * exact (IH k v HN' Hin).
Qed.

Lemma cv_round_1_sat_en_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (en : En) (x : nat) :
  In x (Spec.base_saturate.sat_en En_eq_dec T en) ->
  exists r, In (x, (en, r)) (Spec.base_saturate.sat_rows T).
Proof.
  unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of.
  intro H. apply in_map_iff in H. destruct H as [[x0 rr] [Hx Hin]].
  apply in_map_iff in Hin. destruct Hin as [[x1 [en1 r1]] [Hf Hin2]].
  apply filter_In in Hin2. destruct Hin2 as [Hin3 Hp].
  cbn in Hx, Hf, Hp.
  injection Hf as Hf1 Hf2.
  destruct (En_eq_dec en1 en) as [e|n]; [|discriminate Hp].
  exists r1. subst. exact Hin3.
Qed.

(* ------------------------------------------------------------------ *)
(* Co-eval presentation of a block: the copy of coeval_tables.         *)
(* ------------------------------------------------------------------ *)

(* ------------------------------------------------------------------ *)
(* Generator inversion for coeval_pres.                                *)
(* ------------------------------------------------------------------ *)

Section CvRound1Gens.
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

  Lemma cv_round_1_gens JS JT JA Q P g en
    (H : Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
         = Spec.eval_coeval_pres.ce_ok P)
    (Hin : In (g, en) (Spec.base_instance.inst_gens P)) :
    exists (u : V) (j : nat) (t : En2)
           (b : Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj),
      g = ((u, j), t) /\
      Spec.rel_query.q_block_of En2_eq_dec Q t = Some b /\
      In (u, inl en) (Spec.rel_query.qb_from b) /\
      In j (Spec.base_saturate.sat_en En2_eq_dec JT t).
  Proof.
    unfold Spec.eval_coeval_pres.coeval_pres in H.
    destruct (Spec.eval_coeval_pres.ce_per_row V Ty Sym Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj En2_eq_dec JS JT
                (Spec.eval_coeval_pres.ce_row_gens V Ty Sym En1 Fk1 Att1 En2
                   Fk2 Att2 Obj En2_eq_dec Q)) as [gs|e] eqn:Eg;
      [|discriminate H].
    repeat (match type of H with context [match ?x with _ => _ end] =>
              destruct x eqn:?; try discriminate H end).
    injection H as <-.
    cbn [Spec.base_instance.inst_gens] in Hin.
    unfold Spec.eval_coeval_pres.ce_per_row in Eg.
    destruct (cv_round_1_ce_all_in _ _ _ _ Eg Hin) as (t & bs_t & Ht & Ft & Hint).
    cbn beta in Ft.
    destruct (cv_round_1_ce_all_in _ _ _ _ Ft Hint) as (j & bs & Hj & Fj & Hinj).
    cbn beta in Fj.
    unfold Spec.eval_coeval_pres.ce_row_gens, Spec.eval_coeval_pres.ce_block in Fj.
    destruct (Spec.rel_query.q_block_of En2_eq_dec Q t) as [b|] eqn:Eb;
      [|discriminate Fj].
    cbn in Fj. injection Fj as <-.
    apply in_map_iff in Hinj. destruct Hinj as ([v k] & Heq & Hp).
    cbn in Heq. injection Heq as <- <-.
    apply cv_round_1_qb_in in Hp.
    exists v, j, t, b. split; [reflexivity|]. split; [exact Eb|].
    split; [exact Hp | exact Hj].
  Qed.
End CvRound1Gens.

Arguments cv_round_1_gens {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
  Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q P g en} H Hin.

Theorem cwf_round_1_proof : cwf_round_1.
Proof.
  unfold cwf_round_1.
  intros HFB BG BD BQ BS.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx.
  pose proof (HFB BD BQ BS BG TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx) as HF.
  cbv zeta in HF.
  cbv zeta.
  unfold Spec.eval_coeval_chain.ccc_round_trip.
  intros [[u j2] e2] en Hin.
  unfold cwf_ctx in Hctx.
  destruct Hctx as (H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22).
  pose proof (Proofs.eval_coeval_sat_presents.eval_coeval_sat_presents_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec
    o d2 fuel order2 reduction require fast XJ2 XQ2
    (Spec.base_instance.inst_sch IJ) JT JA Q2 o2 H17 H18) as SP2.
  cbv zeta in SP2.
  unfold Spec.base_saturate_correct.sat_presents in SP2.
  destruct SP2 as (Hnd & Hen & Hnf & Hkey & _ & _).
  destruct (cv_round_1_gens H20 Hin) as (u' & j & t & b & Hg & Hb & Hinb & Hj).
  injection Hg as Hgu Hgj Hge.
  subst u' j t.
  destruct (cv_round_1_sat_en_in En2_eq_dec _ _ _ Hj) as (r & Hrow).
  assert (Hrep : Spec.base_saturate.sat_repr (Spec.eval_coeval.cv_out_tables o2) j2 = Some r).
  { unfold Spec.base_saturate.sat_repr.
    rewrite (cv_round_1_key Nat.eq_dec _ j2 (e2, r) Hnd Hrow).
    reflexivity. }
  destruct (Hnf _ _ (Hen _ _ _ Hrow)) as (x & r'' & Hx & Hrow2 & Hp).
  pose proof (Hkey j2 x e2 e2 r r'' Hrow Hrow2 Hp) as Hk.
  pose proof (HF e2 r j2 b u en (Hen _ _ _ Hrow)
    ltac:(congruence) Hb Hinb) as Hf.
  destruct Hf as (t & Hft & Hprov).
  exists t. split.
  - unfold Proofs.eval_comp_law_coeval_iface.ecl_cv_B.
    cbv beta iota.
    rewrite Hrep.
    cbv beta iota.
    exact Hft.
  - unfold Spec.base_saturate_correct.pres_provable in *.
    apply Spec.base_decide_sound.pv_symm. exact Hprov.
Qed.

Print Assumptions cwf_round_1_proof.
