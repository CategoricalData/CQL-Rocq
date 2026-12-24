(* Proofs for piece sd-unit-check. Statements: Spec/sd_unit_check.v
  . For each proposition <thm>, a proof <thm>_proof.
   Helper lemmas (prefix sdc_) come first. The sch_xp level comparison is
   taken from the proof of base-transform-shape (Proofs.base_transform_shape,
   sch_xp_sameb_correct_proof). No axioms. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_transform_shape Spec.base_diverge_guard
  Spec.base_decide Spec.base_collage Spec.base_mapping Spec.base_instance
  Spec.sd_unit Spec.sd_unit_check Proofs.base_transform_shape.

(* ------------------------------------------------------------------ *)
(* The boolean comparison of resolved schema expressions.              *)
(* ------------------------------------------------------------------ *)

(* Two literals: the sch_xp level proof. Two other forms: dec_eqb is
   decidable equality. A literal and another form: false, and never the
   same. *)
Lemma sdc_rx_sameb_iff {TE IM OK OV NM RT OX : Type}
    (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
    (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
    (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
    (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
    (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
    (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
    (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
    (a b : Spec.sd_unit_check.unit_rx TE IM OK OV NM RT OX) :
  Spec.sd_unit_check.unit_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec OX_eq_dec a b = true
  <-> Spec.sd_unit_check.unit_rx_same a b.
Proof.
  destruct a as [x1 | o1]; destruct b as [x2 | o2].
  - exact (Proofs.base_transform_shape.sch_xp_sameb_correct_proof
             _ _ _ _ _ _ TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
             RT_eq_dec x1 x2).
  - split.
    + intro H. cbn in H. discriminate H.
    + intro H. exfalso. exact H.
  - split.
    + intro H. cbn in H. discriminate H.
    + intro H. exfalso. exact H.
  - unfold Spec.sd_unit_check.unit_rx_sameb, Spec.sd_unit_check.unit_rx_same.
    unfold Spec.base_transform_shape.dec_eqb.
    destruct (OX_eq_dec o1 o2) as [e | n]; cbn.
    + split; [intros _; exact e | intros _; reflexivity].
    + split; [intro H; discriminate H | intro H; exfalso; exact (n H)].
Qed.

(* ------------------------------------------------------------------ *)
(* The check's answer, by cases.                                        *)
(* ------------------------------------------------------------------ *)

Lemma sdc_check_case {TE IM OK OV NM RT OX : Type}
    (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
    (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
    (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
    (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
    (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
    (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
    (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
    (XM XI : Spec.sd_unit_check.unit_rx TE IM OK OV NM RT OX) :
  (Spec.sd_unit_check.unit_rx_same XI XM /\
     Spec.sd_unit_check.sd_unit_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
       NM_eq_dec RT_eq_dec OX_eq_dec XM XI = Spec.sd_unit_check.sduc_ok)
  \/
  (~ Spec.sd_unit_check.unit_rx_same XI XM /\
     Spec.sd_unit_check.sd_unit_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
       NM_eq_dec RT_eq_dec OX_eq_dec XM XI
       = Spec.sd_unit_check.sduc_wrong_schema XM XI).
Proof.
  pose proof (sdc_rx_sameb_iff TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                NM_eq_dec RT_eq_dec OX_eq_dec XI XM) as Hi.
  unfold Spec.sd_unit_check.sd_unit_check.
  destruct (Spec.sd_unit_check.unit_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
              OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XI XM) eqn:E.
  - left. split; [exact (proj1 Hi eq_refl) | reflexivity].
  - right. split.
    + intro Hs. apply Hi in Hs. discriminate Hs.
    + reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The propositions.                                                    *)
(* ------------------------------------------------------------------ *)

Theorem unit_rx_sameb_correct_proof :
  Spec.sd_unit_check.unit_rx_sameb_correct.
Proof.
  unfold Spec.sd_unit_check.unit_rx_sameb_correct.
  intros TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec OX_eq_dec a b.
  exact (sdc_rx_sameb_iff TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
           RT_eq_dec OX_eq_dec a b).
Qed.

Theorem sd_unit_check_correct_proof :
  Spec.sd_unit_check.sd_unit_check_correct.
Proof.
  unfold Spec.sd_unit_check.sd_unit_check_correct.
  intros TE IM OK OV NM RT OX TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec OX_eq_dec XM XI.
  cbv zeta.
  pose proof (sdc_check_case TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                NM_eq_dec RT_eq_dec OX_eq_dec XM XI) as Hc.
  destruct Hc as [[Hs Hk] | [Hn Hk]].
  - rewrite Hk. split.
    + split; [intros _; exact Hs | intros _; reflexivity].
    + intros dm h. split.
      * intro H. discriminate H.
      * intros [Hn _]. exfalso. exact (Hn Hs).
  - rewrite Hk. split.
    + split; [intro H; discriminate H | intro H; exfalso; exact (Hn H)].
    + intros dm h. split.
      * intro H. injection H as <- <-.
        split; [exact Hn | split; reflexivity].
      * intros [_ [<- <-]]. reflexivity.
Qed.

Theorem sd_unit_checked_spec_proof :
  Spec.sd_unit_check.sd_unit_checked_spec.
Proof.
  unfold Spec.sd_unit_check.sd_unit_checked_spec.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dv d fuel XM XI M I.
  cbv zeta.
  unfold Spec.sd_unit_check.sd_unit_checked.
  pose proof (sdc_check_case TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                NM_eq_dec RT_eq_dec OX_eq_dec XM XI) as Hc.
  split.
  - intro Hn.
    destruct Hc as [[Hs _] | [_ Hk]].
    + exfalso. exact (Hn Hs).
    + rewrite Hk. reflexivity.
  - intro Hs.
    destruct Hc as [[_ Hk] | [Hn _]].
    + rewrite Hk.
      generalize (Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I) as u.
      destruct u as [o | w]; cbn.
      * split.
        -- intro out. split.
           ++ intro H. injection H as <-. reflexivity.
           ++ intro H. injection H as <-. reflexivity.
        -- intro w. split; intro H; discriminate H.
      * split.
        -- intro out. split; intro H; discriminate H.
        -- intro w'. split.
           ++ intro H. injection H as <-. reflexivity.
           ++ intro H. injection H as <-. reflexivity.
    + exfalso. exact (Hn Hs).
Qed.
