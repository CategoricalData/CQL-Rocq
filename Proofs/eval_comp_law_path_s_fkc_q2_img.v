(* Step ecl_fkc_q2_img of the path split (Proofs/eval_comp_law_path_iface.v).
   From eval_query_check of Q2 (totality, sorted blocks, q_fk_valid). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.rel_query Spec.eval_comp_law.
From CqlCoq Require Spec.eval_query_check Spec.eval_query_comp Spec.base_transform
  Spec.base_transform_check Spec.base_transform_shape Spec.base_sig Spec.base_typeside
  Spec.base_saturate.
From CqlCoq Require Proofs.base_term_type Proofs.eval_query_check
  Proofs.eval_query_comp_core Proofs.eval_comp_law_iface
  Proofs.eval_comp_law_s_where_q_w2 Proofs.eval_comp_law_path_iface.
Import CqlCoq.Proofs.eval_comp_law_iface CqlCoq.Proofs.eval_comp_law_path_iface.
Set Warnings "-register-all".

Lemma ecl_fkc_q2_img_kl {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = assoc_lookup dec k l.
Proof.
  induction l as [|[k' v] l IH]; cbn; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

Lemma ecl_fkc_q2_img_hk {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  has_key l k -> exists v, assoc_lookup dec k l = Some v.
Proof.
  intros (v & Hv). induction l as [|[k' v'] l IH]; cbn in Hv |- *; [contradiction|].
  destruct (dec k k') as [->|n]; [eexists; reflexivity|].
  apply IH. destruct Hv as [E|Hv]; [injection E as E; congruence|exact Hv].
Qed.

Theorem ecl_fkc_q2_img_proof : ecl_fkc_q2_img.
Proof.
  unfold ecl_fkc_q2_img.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hctx.
  destruct Hctx as (Hsrc & _ & Hqok1 & Hqok2 & _).
  intros k e e' b2 b2' Hkl Hb2 Hb2'.
  rewrite ecl_fkc_q2_img_kl in Hkl.
  unfold ecl_query_ok in Hqok1, Hqok2.
  destruct Hqok1 as (_ & _ & _ & _ & Hchk1 & _ & _).
  destruct Hqok2 as (_ & _ & _ & _ & Hchk2 & Hsks2 & Hnd2).
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1 En2
       Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
       Att2_eq_dec d_of1 qfuel fk_dv1 false Q1 (or_introl Hchk1))
    as (Htot1 & _ & _).
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2 En3
       Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
       Att3_eq_dec d_of2 qfuel fk_dv2 false Q2 (or_introl Hchk2))
    as (Htot2 & Hsorted2 & _).
  assert (Hhk : has_key (q_fks Q2) k).
  { apply (proj1 (proj2 (proj2 (proj2 (proj2 Htot2))))).
    exists (e, e'). exact (Proofs.eval_query_comp_core.qc_assoc_lookup_in _ _ _ _ Hkl). }
  destruct (proj2 (proj2 (Proofs.eval_query_check.eqc_ok_validated_proof V Ty En2 Sym
       Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
       Att3_eq_dec d_of2 qfuel fk_dv2 Q2 Hchk2))
       k Hhk e e' Hkl) as (t2 & Et & Hgens & _).
  exists t2. split; [exact Et|].
  assert (Hq : exists c, q_fk_of Fk3_eq_dec Q2 k = Some c /\
    t2 = Spec.base_transform.Build_transform (qb_frozen (q_src Q2) b2')
           (qb_frozen (q_src Q2) b2) (qk_gens c) (qk_sks c)).
  { unfold q_fk_transform in Et. rewrite Hkl, Hb2', Hb2 in Et.
    destruct (q_fk_of Fk3_eq_dec Q2 k) as [c|]; [|discriminate].
    injection Et as <-. exists c. split; reflexivity. }
  destruct Hq as (c & _ & Ht2).
  assert (Hst : Spec.base_transform.tf_src t2 = qb_frozen (q_src Q2) b2')
    by (rewrite Ht2; reflexivity).
  assert (Hdt : Spec.base_transform.tf_dst t2 = qb_frozen (q_src Q2) b2)
    by (rewrite Ht2; reflexivity).
  assert (Hnoty : forall p, In p (qb_from b2') -> exists e'', snd p = inl e'').
  { intros [x s] Hp. destruct s as [e''|ty]; [exists e''; reflexivity|].
    exfalso. pose proof (Hsks2 e' b2' Hb2') as Hn.
    assert (Hin : In (x, ty) (qb_sks_of (qb_from b2'))).
    { clear -Hp. induction (qb_from b2') as [|[x' [a|a]] l IH]; cbn in Hp |- *; [contradiction| |].
      - destruct Hp as [E|Hp]; [discriminate E|exact (IH Hp)].
      - destruct Hp as [E|Hp]; [injection E as -> ->; left; reflexivity|right; exact (IH Hp)]. }
    rewrite Hn in Hin. exact Hin. }
  split; [exact Hnoty|].
  intros v e'' Hin.
  assert (Hgin : In (v, e'') (qb_gens_of (qb_from b2'))).
  { clear -Hin. induction (qb_from b2') as [|[x' [a|a]] l IH]; cbn in Hin |- *; [contradiction| |].
    - destruct Hin as [E|Hin]; [injection E as -> ->; left; reflexivity|right; exact (IH Hin)].
    - destruct Hin as [E|Hin]; [discriminate E|exact (IH Hin)]. }
  destruct (Hgens v e'') as (img & Himg & Hty).
  { rewrite Hst. exact Hgin. }
  exists img.
  assert (Hb1 : exists b1, q_block_of En2_eq_dec Q1 e'' = Some b1).
  { assert (Hen : In e'' (sch_ens (q_src Q2))).
    { exact (proj1 (Hsorted2 e' b2' Hb2') v e'' Hgin). }
    rewrite Hsrc in Hen.
    exact (ecl_fkc_q2_img_hk En2_eq_dec e'' _ (proj1 Htot1 e'' Hen)). }
  destruct Hb1 as (b1 & Hb1).
  exists b1. split; [exact Himg|]. split; [|exact Hb1].
  unfold Spec.eval_query_comp.qc_q2_type.
  rewrite (Proofs.eval_comp_law_s_where_q_w2.ecl_s_where_q_dedup_id V_eq_dec (qb_from b2) []
             (Hnd2 e b2 Hb2) (fun _ _ H => H)).
  unfold Spec.eval_query_check.q_tf_dst_type, Spec.base_transform_check.tfc_dst_type,
    Spec.base_transform_shape.tsh_type, Spec.base_transform_shape.tsh_decls in Hty.
  rewrite Hdt in Hty. exact Hty.
Qed.

Print Assumptions ecl_fkc_q2_img_proof.
