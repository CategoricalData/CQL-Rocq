(* Step ecl_o12_dst_where of eval-comp-law.
   If s meets the WHERE of e's block in the model o1 and z's rows are the
   images of s under k's transform, z meets the WHERE of e''s block.
   Route: eqc_ok of Q2 gives q_fk_valid k, so tf_eqs_check = tfc_ok and
   each target WHERE equation w has images l, r the decider of e calls
   equal; sdn_decider_right makes l = r provable in frozen(b)'s collage
   theory (sorts by check_sort_to_sort_of); o1 is a model of that theory
   (ecl_o12_dw_model: foreign keys by ecl_o12_o1_fks, schema equations
   by ecl_o12_o1_eqs, instance equations by the source WHERE
   hypothesis), so l and r read the same under s; ecl_o12_dw_transfer
   reads w's sides under z as l and r under s (image hypothesis). An
   empty FROM of b leaves s with no cells, so no entity variable of b2
   has an image, and b2 has no type variables: FROM of b2 is empty. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_typeside Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_query_check Spec.base_transform Spec.base_transform_check
  Spec.pi_universal Spec.base_collage Spec.base_decide_sound Spec.base_saturate_correct
  Spec.sort_with_check_agree.
From CqlCoq Require Proofs.base_term_type Proofs.eval_query_check
  Proofs.base_transform_check Proofs.check_sort_to_sort_of.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_o12_iface.
From CqlCoq Require Import Proofs.eval_comp_law_s_where_q2
  Proofs.eval_comp_law_o12_s_dst_where_sem Proofs.eval_comp_law_o12_s_dst_where_model.

Set Warnings "-register-all".

Lemma ecl_o12_dw_kl_al {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  key_lookup dec k l = assoc_lookup dec k l.
Proof.
  induction l as [|[k' v] l IH]; cbn; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

Lemma ecl_o12_dw_kl_some {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) v :
  key_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (dec k k') as [<-|_]; intro H; [left; congruence|right; exact (IH H)].
Qed.

Lemma ecl_o12_dw_kl_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  keys_agree l -> In (k, v) l -> key_lookup dec k l = Some v.
Proof.
  intros Hag Hin. induction l as [|[k' v'] l IH]; cbn; [destruct Hin|].
  destruct (dec k k') as [<-|n].
  - f_equal. apply (Hag k v' v); [left; reflexivity|exact Hin].
  - destruct Hin as [E|Hin]; [inversion E; congruence|].
    apply IH; [|exact Hin].
    intros k0 v1 v2 H1 H2. apply (Hag k0); right; assumption.
Qed.

Lemma ecl_o12_dw_allnone {V Ty Sym Fk Att G K Obj En Att' R Val : Type}
    (view : ecl_view En Fk Att' R Val) (genv : G -> option R) :
  (forall g, genv g = None) -> forall t : term V Ty Sym Fk Att G K Obj,
  ecl_o12_sem view (fun _ => None) genv t = None.
Proof.
  intros Hg t. induction t as [x|f args|a u IH|k u IH|g|g|o ty];
    unfold ecl_o12_sem in *; cbn [term_fold]; try reflexivity.
  all: try (rewrite IH; reflexivity); try apply Hg.
Qed.

Lemma ecl_o12_dw_ptv_nil {V Ty Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (ts : list (term V Ty Sym Fk Att Gen Sk Obj)) :
  Spec.pi_universal.pu_term_values java_tys obj_test Tyd [] ts = [].
Proof.
  unfold Spec.pi_universal.pu_term_values.
  induction (flat_map Spec.base_collage.term_objs ts) as [|p l IH]; cbn; [reflexivity|exact IH].
Qed.

Lemma ecl_o12_dw_th {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (ts : list (term V Ty Sym Fk Att Gen Sk Obj)) :
  sig_sorts (ts_sig (sch_ts (inst_sch P))) = [] ->
  Spec.pi_universal.pu_th_with java_tys obj_test Tyd P [] ts
  = Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage P).
Proof.
  intros H.
  assert (E : sig_sorts (Spec.base_collage.col_sig (Spec.base_collage.inst_collage P)) = [])
    by exact H.
  unfold Spec.pi_universal.pu_th_with. rewrite E, ecl_o12_dw_ptv_nil. reflexivity.
Qed.

Lemma ecl_o12_dw_sws {Ty En : Type} (s : Spec.base_term_type.sort Ty En) :
  Spec.sort_with_check_agree.sws_sort (Proofs.check_sort_to_sort_of.csso_osw s) = s.
Proof. destruct s; reflexivity. Qed.

Theorem ecl_o12_dst_where_proof : ecl_o12_dst_where.
Proof.
  unfold ecl_o12_dst_where.
  intros Ht2 Hfks Heqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12 k e e' t b b2 s z Hk He Ht Hb Hb2 Hfs Hws Hfz Himg.
  pose proof (Ht2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12) as [Hrow _].
  pose proof (Hfks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12) as Hfk1.
  pose proof (Heqs Hfks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12) as Heq1.
  clear Ht2 Hfks Heqs.
  set (view1 := ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) in *.
  unfold ecl_query_ok in Hqok2.
  destruct Hqok2 as (Hts & Hwf1 & Hwf2 & Hdr & Hchk & Hsks2 & Hnd2).
  destruct Hws as [Hb0|HW].
  { (* empty FROM of b *)
    left.
    rewrite Hb0 in Hfs. destruct Hfs as (xs & _ & Hs).
    assert (Hg0 : forall g, ecl_o12_genv V_eq_dec T2 s g = None)
      by (intro g; rewrite Hs; reflexivity).
    pose proof (Hsk2 := Hsks2 e' b2 Hb2).
    destruct (qb_from b2) as [|[v [en|ty]] rest] eqn:Ef; [reflexivity| |].
    - exfalso.
      destruct (Himg v en) as (u & r & _ & _ & Hsu & _); [left; reflexivity|].
      rewrite (ecl_o12_dw_allnone view1 _ Hg0) in Hsu. discriminate Hsu.
    - cbn in Hsk2. discriminate Hsk2. }
  right. intros w Hw.
  (* the transform of k and its check *)
  pose proof (Hk' := Hk). rewrite ecl_o12_dw_kl_al in Hk'.
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2 En3
       Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
       Att3_eq_dec d_of2 qfuel fk_dv2 false Q2 (or_introl Hchk))
    as ((_ & _ & _ & _ & Htotfk & _) & _ & _).
  destruct (Proofs.eval_query_check.eqc_ok_validated_proof V Ty En2 Sym Fk2 Att2 En3
       Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
       Att3_eq_dec d_of2 qfuel fk_dv2 Q2 Hchk) as (_ & _ & Hval).
  assert (Hhas : has_key (sch_fks (q_dst Q2)) k)
    by (exists (e, e'); exact (ecl_o12_dw_kl_some _ _ _ _ Hk)).
  destruct (Hval k (Htotfk k Hhas) e e' Hk') as (t' & Ht' & _ & _ & Hcheck).
  rewrite Ht in Ht'. injection Ht' as <-.
  cbv beta iota in Hcheck.
  unfold q_fk_transform in Ht. rewrite Hk' in Ht. cbv beta iota in Ht.
  rewrite Hb2, Hb in Ht. cbv beta iota in Ht.
  destruct (q_fk_of _ Q2 k) as [c|]; [|discriminate Ht].
  injection Ht as Ht. subst t.
  (* the equation w carries over and is decided equal *)
  destruct (proj1 (proj2 (Proofs.base_transform_check.tf_eqs_check_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) Hcheck w Hw)
    as (l & r & s0 & [Hl Hr] & Hdl & Hdr' & Hsl & Hsr & Hask).
  (* the decider says the images are equal, so they are provable *)
  unfold Spec.base_transform_check.tfc_ask, Spec.base_decide.ask,
    Spec.eval_query_check.q_dp in Hask.
  destruct (d_of2 e qfuel _) as [qq|why] eqn:Ed; [|discriminate Hask].
  pose proof (HA := Hdr e qfuel _ qq Ed).
  assert (Hsorts : sig_sorts (ts_sig (sch_ts (q_src Q2))) = [])
    by (rewrite Hsrc, (proj1 Hts2); reflexivity).
  pose proof (Hsol := Proofs.check_sort_to_sort_of.check_sort_to_sort_of_proof
    V Ty En2 Sym Fk2 Att2 V V V V Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec V_eq_dec V_eq_dec Obj_eq_dec
    _ [] [l] l (Proofs.check_sort_to_sort_of.csso_osw s0) (or_introl eq_refl)
    ltac:(rewrite ecl_o12_dw_sws; exact Hdl)).
  pose proof (Hsor := Proofs.check_sort_to_sort_of.check_sort_to_sort_of_proof
    V Ty En2 Sym Fk2 Att2 V V V V Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec V_eq_dec V_eq_dec Obj_eq_dec
    _ [] [r] r (Proofs.check_sort_to_sort_of.csso_osw s0) (or_introl eq_refl)
    ltac:(rewrite ecl_o12_dw_sws; exact Hdr')).
  cbn [Spec.base_transform.tf_dst] in Hsol, Hsor.
  rewrite (ecl_o12_dw_th java_tys obj_test Ty_eq_dec (qb_frozen (q_src Q2) b) _ Hsorts) in Hsol.
  rewrite (ecl_o12_dw_th java_tys obj_test Ty_eq_dec (qb_frozen (q_src Q2) b) _ Hsorts) in Hsor.
  assert (HP := proj1 (HA [] l r (conj (fun x s' (H : In (x, s') []) =>
                  match H with end)
                (ex_intro _ _ (conj Hsol Hsor)))) Hask).
  clear HA Hask Hsol Hsor.
  (* o1 is a model of frozen(b), so the images agree under s *)
  pose proof (Hmod := ecl_o12_dw_model V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Obj_eq_dec En2_eq_dec view1 (qb_frozen (q_src Q2) b)
    (ecl_o12_genv V_eq_dec T2 s)).
  destruct Hwf1 as (_ & Hfkag & _ & _ & Hfken & _).
  assert (Hm := Hmod
    (fun k0 a0 b0 x Hin Hx =>
       match Hfk1 k0 a0 b0 x
         ltac:(rewrite <- Hsrc; exact (ecl_o12_dw_kl_in _ _ _ _ Hfkag Hin))
         ltac:(rewrite <- Hsrc; exact (proj2 (Hfken _ _ _ Hin))) Hx with
       | ex_intro _ z' (conj Hz (conj Hzr _)) => ex_intro _ z' (conj Hz Hzr)
       end)).
  clear Hmod.
  specialize (Hm ltac:(
    intros g en Hin;
    destruct (wq_cells V_eq_dec En2_eq_dec T2 (qb_from b) e s (Hnd2 e b Hb) Hfs g en
      (wq_gens_in (qb_from b) g en Hin)) as (x & Hc & Hx);
    destruct (Hrow en x Hx) as (r' & Hrep & Hr' & _);
    unfold ecl_o12_genv, ecl_o12_dw_W; rewrite Hc; cbn; rewrite Hrep; exact Hr')).
  specialize (Hm ltac:(change (ts_eqs (sch_ts (q_src Q2)) = []);
    rewrite Hsrc, (proj1 Hts2); reflexivity)).
  specialize (Hm ltac:(change (forall eq0, In eq0 (sch_eqs (q_src Q2)) ->
      forall x, In x (vw_rows view1 (sch_eq_en eq0)) ->
      ecl_o12_sem view1 (fun _ => Some x) (fun g : Empty_set => match g with end)
        (sch_eq_lhs eq0)
      = ecl_o12_sem view1 (fun _ => Some x) (fun g : Empty_set => match g with end)
        (sch_eq_rhs eq0));
    rewrite Hsrc; exact Heq1)).
  specialize (Hm HW l r HP).
  (* carry back along the transform *)
  assert (Hns : forall ty, ~ In ty (sig_sorts (ts_sig (sch_ts (q_src Q2)))))
    by (rewrite Hsorts; intros ty []).
  assert (Hg : forall g en u,
      maps_to (inst_gens (qb_frozen (q_src Q2) b2)) g en ->
      assoc_lookup V_eq_dec g (qk_gens c) = Some u ->
      ecl_o12_genv V_eq_dec T2 z g
      = ecl_o12_sem view1 (fun _ => None) (ecl_o12_genv V_eq_dec T2 s) u).
  { intros g en u Hm0 Hu.
    destruct (Himg g en (wq_gens_in (qb_from b2) g en (wq_maps_in _ _ _ Hm0)))
      as (u' & r' & Hu' & Hz & Hsu & _).
    pose proof (eq_trans (eq_sym Hu) Hu') as Euu. injection Euu as <-. rewrite Hz, Hsu. reflexivity. }
  unfold Spec.base_transform_check.tfc_src_type in Hsl, Hsr.
  pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsl) as Hsl'.
  pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsr) as Hsr'.
  erewrite (ecl_o12_dw_transfer view1 obj_test V_eq_dec _ _ _
    (fun _ => None) _ _ _ _ _ Hsl' _ Hl).
  erewrite (ecl_o12_dw_transfer view1 obj_test V_eq_dec _ _ _
    (fun _ => None) _ _ _ _ _ Hsr' _ Hr).
  exact Hm.
  Unshelve. all: solve [exact Hns | exact Hg].
Qed.

Print Assumptions ecl_o12_dst_where_proof.
