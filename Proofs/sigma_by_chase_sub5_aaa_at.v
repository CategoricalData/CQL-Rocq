(* sbc5_aaa_at (piece sigma-by-chase):
   the aaa entry of a part's generator chg_new (chp_pos p) x is the
   part's own (positions are seq 0.., hence distinct). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.rel_chase.
From CqlCoq Require Proofs.sigma_by_chase_iface3 Proofs.sigma_by_chase_iface5.

Lemma s6_lookup {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (dec : forall a b : ch_gen Gen V, {a = b} + {a <> b}) (x : V)
    (ps : list (ch_parts V Ty En Sym Fk Att Gen Sk Obj)) :
  NoDup (map chp_pos ps) ->
  (forall q, In q ps -> exists r', chp_aaa q = [(chg_new (chp_pos q) x, r')]) ->
  forall p v, In p ps -> chp_aaa p = [(chg_new (chp_pos p) x, v)] ->
  assoc_lookup dec (chg_new (chp_pos p) x) (flat_map chp_aaa ps) = Some v.
Proof.
  induction ps as [|q ps IH]; intros Hnd Hall p v Hin Hp; [destruct Hin|].
  cbn [flat_map map] in *.
  apply NoDup_cons_iff in Hnd as [Hq Hnd].
  destruct (Hall q (or_introl eq_refl)) as [r' Hr'].
  destruct Hin as [->|Hin].
  - rewrite Hp. cbn [app assoc_lookup].
    destruct (dec (chg_new (chp_pos p) x) (chg_new (chp_pos p) x)) as [_|NE];
      [reflexivity|exfalso; exact (NE eq_refl)].
  - rewrite Hr'. cbn [app assoc_lookup].
    destruct (dec (chg_new (chp_pos p) x) (chg_new (chp_pos q) x)) as [E|_].
    + exfalso. injection E as E. apply Hq. rewrite <- E.
      apply in_map. exact Hin.
    + apply IH; [exact Hnd | intros q' Hq'; apply Hall; right; exact Hq' | exact Hin | exact Hp].
Qed.

Theorem sbc5_aaa_at_proof : Proofs.sigma_by_chase_iface5.sbc5_aaa_at.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_aaa_at.
  intros Hshape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx ps Hps p s r e0 Hin Hpart.
  destruct (Hshape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx) as (ps' & Hps' & Hpos & Hall).
  rewrite Hps in Hps'. injection Hps' as <-.
  unfold Proofs.sigma_by_chase_iface3.sbc3_aaa. rewrite Hps.
  apply s6_lookup.
  - rewrite Hpos. apply seq_NoDup.
  - intros q Hq. destruct (Hall q Hq) as (s' & r' & e' & _ & _ & _ & _ & _ & Ha & _).
    exists (ch_rename inj_g inj_s r'). exact Ha.
  - exact Hin.
  - unfold Proofs.sigma_by_chase_iface5.sbc5_part in Hpart.
    destruct Hpart as (_ & _ & _ & _ & _ & Ha & _). exact Ha.
Qed.
Print Assumptions sbc5_aaa_at_proof.
