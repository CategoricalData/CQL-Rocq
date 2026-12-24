(* Gap G2 of sd-natural: a valid transform keeps rows.
   Proves Proofs.sd_gaps.sdg_trans_nf.

   Route: sat_presents of J1 puts a in row x with a provably equal to
   the representative r of x (NoDup of row ids makes sat_repr's r that
   representative); a valid transform over one schema carries provable
   equality and sorts (Proofs.prov_eq_transform_cong: cong_final,
   valid_trhyp, transport), so t(a) and t(r) are provably equal terms of
   entity en in P2; sat_presents of J2 (conjuncts 3 and 4) puts them in
   one row.

   Helpers (prefix sdng2_):
     sdng2_key_lookup_in   key_lookup Some -> the entry is in the list
     sdng2_nodup_fst       NoDup keys: two entries with one key agree
     sdng2_ptc_valid       sdn_tf_valid -> ptc_valid *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_decide_sound
  Spec.base_saturate_correct Spec.prov_eq_transform_cong.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_transform_check
  Spec.sd_natural.
From CqlCoq Require Proofs.sd_gaps Proofs.prov_eq_transform_cong
  Proofs.sd_tri_gap_dt_gens.

Set Warnings "-register-all".

Lemma sdng2_key_lookup_in {K X : Type}
    (d : forall x y : K, {x = y} + {x <> y}) (k : K) (v : X) :
  forall l : list (K * X), key_lookup d k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intros H.
  - discriminate.
  - destruct (d k k') as [<-|_].
    + injection H as <-. left. reflexivity.
    + right. exact (IH H).
Qed.

Lemma sdng2_nodup_fst {K X : Type} (k : K) (v w : X) :
  forall l : list (K * X), NoDup (map fst l) ->
  In (k, v) l -> In (k, w) l -> v = w.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intros Hn Hv Hw.
  - destruct Hv.
  - inversion Hn as [|? ? Hni Hn']; subst.
    destruct Hv as [Ev|Hv]; destruct Hw as [Ew|Hw].
    + injection Ev as E1 E2. injection Ew as E3 E4. subst. reflexivity.
    + injection Ev as E1 E2. subst. exfalso. apply Hni.
      exact (in_map fst l (k, w) Hw).
    + injection Ew as E1 E2. subst. exfalso. apply Hni.
      exact (in_map fst l (k, v) Hv).
    + exact (IH Hn' Hv Hw).
Qed.

Lemma sdng2_maps_to_has_key {K X : Type} (l : list (K * X)) (k : K) (v : X) :
  maps_to l k v -> has_key l k.
Proof.
  intros [l1 [l2 [-> _]]]. exists v. apply in_or_app. right. left. reflexivity.
Qed.

Lemma sdng2_ptc_valid {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
    (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
    (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
    (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
    (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
    (h : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) :
  Spec.sd_natural.sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
    En_eq_dec h ->
  ptc_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec h.
Proof.
  intros [[Htg Hts] [_ [Hg [Hs Heq]]]].
  split; [|split].
  - intros g en Hm.
    destruct (Htg g (sdng2_maps_to_has_key _ _ _ Hm)) as [u Hu].
    exists u. split; [exact Hu|]. exact (Hg g en u Hm Hu).
  - intros s ty Hm.
    destruct (Hts s (sdng2_maps_to_has_key _ _ _ Hm)) as [u Hu].
    exists u. split; [exact Hu|]. exact (Hs s ty u Hm Hu).
  - exact Heq.
Qed.

Lemma sdg_trans_nf_proof : Proofs.sd_gaps.sdg_trans_nf.
Proof.
  unfold Proofs.sd_gaps.sdg_trans_nf.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec En_eq_dec t J1 J2 en x a r b b'
    hsch HP1 HP2 hval Ha Hx Hr Hb Hb'.
  pose proof (sdng2_ptc_valid _ _ _ _ _ _ _ _ _ _ _ t hval) as hptc.
  destruct HP1 as (Hnd1 & Hrep1 & Hall1 & _ & _ & _).
  destruct HP2 as (_ & _ & Hall2 & Hone2 & _ & _).
  (* a is in row x, provably equal to the representative r of x *)
  destruct (Hall1 en a Ha) as [x' [r' [Hx' [Hin' Hp']]]].
  rewrite <- Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf in Hx'.
  rewrite Hx in Hx'. injection Hx' as <-.
  unfold sat_repr in Hr.
  destruct (key_lookup Nat.eq_dec x (sat_rows J1)) as [[e0 r0]|] eqn:Ek;
    [|discriminate].
  injection Hr as Er.
  pose proof (sdng2_key_lookup_in _ _ _ _ Ek) as Hin0.
  pose proof (sdng2_nodup_fst _ _ _ _ Hnd1 Hin0 Hin') as E0.
  injection E0 as Ee Er'. rewrite Er in Er'. subst r'.
  (* t(a) and t(r) are provably equal in P2 *)
  destruct (Proofs.prov_eq_transform_cong.cong_final t hsch hptc a r Hp')
    as [u [u' [Hu [Hu' Hpu]]]].
  rewrite Hb in Hu. injection Hu as <-.
  rewrite Hb' in Hu'. injection Hu' as <-.
  (* both have entity en in P2 *)
  pose proof (Proofs.prov_eq_transform_cong.valid_trhyp t hsch hptc) as HT.
  destruct (Proofs.prov_eq_transform_cong.transport t _ _ HT a [] (inr en) Ha)
    as [w [Hw Kw]].
  rewrite Hb in Hw. injection Hw as <-.
  pose proof (Hrep1 x en r Hin') as Hre.
  destruct (Proofs.prov_eq_transform_cong.transport t _ _ HT r [] (inr en) Hre)
    as [w' [Hw' Kw']].
  rewrite Hb' in Hw'. injection Hw' as <-.
  destruct (Hall2 en b Kw) as [y [rb [Hy [Hiny Hpy]]]].
  destruct (Hall2 en b' Kw') as [y' [rb' [Hy' [Hiny' Hpy']]]].
  rewrite (Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf Fk_eq_dec Gen2_eq_dec J2 b).
  rewrite (Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf Fk_eq_dec Gen2_eq_dec J2 b').
  rewrite Hy. rewrite Hy'. f_equal.
  apply (Hone2 y y' en en rb rb' Hiny Hiny').
  eapply pv_trans; [apply pv_symm; exact Hpy|].
  eapply pv_trans; [exact Hpu|exact Hpy'].
Qed.
