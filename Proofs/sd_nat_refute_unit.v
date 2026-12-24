From Stdlib Require Import List String ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_sound Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform Spec.base_saturate_correct
  Spec.base_instance_check Spec.base_sig Spec.base_typeside
  Spec.base_transform_id_comp
  Spec.delta_inst Spec.delta_trans Spec.sigma_tables Spec.sigma_trans
  Spec.sd_unit Spec.sd_natural
  Proofs.base_decide_sound Proofs.base_instance_check.
From CqlCoq Require Import Proofs.sd_nat_gap_unit_ty_cex.
From CqlCoq Require Examples.sigma_functor_kit.

Abbreviation U := sdng5_U.
Abbreviation E := sdng5_E.

Ltac sdnr_dec :=
  repeat (first [ apply sdng5_U | apply sdng5_E | apply list_eq_dec
                | apply Examples.sigma_functor_kit.fterm_dec | decide equality ]).

Definition sdnr_P1_dec :
  forall P Q : inst_pres unit unit Empty_set Empty_set Empty_set Empty_set
                 (delta_row Empty_set) (talg_gen unit Empty_set) unit,
    {P = Q} + {P <> Q}.
Proof. sdnr_dec. Defined.
Definition sdnr_P2_dec :
  forall P Q : inst_pres unit unit Empty_set Empty_set Empty_set Empty_set
                 Empty_set Empty_set unit,
    {P = Q} + {P <> Q}.
Proof. sdnr_dec. Defined.

Definition sdnr_I1 : inst_pres unit unit Empty_set Empty_set Empty_set Empty_set
    Empty_set unit unit :=
  Build_inst_pres sdng5_S [] [(tt, tt)] [].
Definition sdnr_h : transform unit unit Empty_set Empty_set Empty_set Empty_set
    Empty_set unit Empty_set Empty_set unit :=
  Build_transform sdnr_I1 sdng5_I [] [(tt, sdng5_o)].
Definition sdnr_d1 : decider unit unit Empty_set Empty_set Empty_set Empty_set
    Empty_set unit unit
    (collage unit unit Empty_set Empty_set Empty_set Empty_set Empty_set unit unit) :=
  fun _ _ => built_ok (fun _ _ _ => d_undecided (dr_cannot "no")).

Definition sdnr_dv := mk_diverge_opts true 32%Z.

Lemma sdnr_inst_on1 :
  sdn_inst_on [(tt, tt)] (fun _ _ => obj_ok) (map_src sdng5_M) sdnr_I1.
Proof.
  split; [reflexivity|].
  apply (proj1 (inst_check_correct_proof _ _ _ _ _ _ _ _ _ _ _ _
                  U U E E E E E U sdnr_I1)).
  vm_compute. reflexivity.
Qed.

Lemma sdnr_tf : sdn_tf_valid U U E E E E U E E U E sdnr_h.
Proof.
  unfold sdn_tf_valid. cbv zeta.
  split; [split|].
  { intros g [e Hin]. destruct Hin. }
  { intros k [e Hin]. destruct k. exists sdng5_o. reflexivity. }
  split; [split|].
  { intros g v [e Hin]. destruct Hin. }
  { intros k v _ Hv. destruct k. vm_compute in Hv. injection Hv as <-. exact I. }
  split.
  { intros g en v Hm. destruct Hm as [l1 [l2 [Hl _]]].
    destruct l1; discriminate Hl. }
  split.
  { intros k ty v Hm Hv. destruct k, ty. vm_compute in Hv. injection Hv as <-.
    vm_compute. reflexivity. }
  { intros e He. destruct He. }
Qed.

Lemma sdnr_d1_right : sdn_decider_right U U E E E E U U E sdnr_d1.
Proof.
  intros fuel Z q Hq. unfold sdnr_d1 in Hq. injection Hq as <-.
  intros c l r _. split; discriminate.
Qed.
Lemma sdnr_d2_right : sdn_decider_right U U E E E E E U E sdng5_d.
Proof.
  intros fuel Z q Hq. unfold sdng5_d in Hq. injection Hq as <-.
  intros c l r _. split; discriminate.
Qed.

Lemma sdnr_runs :
  (exists u1, sd_unit U U E E E E E E E E U U sdnr_dv sdnr_d1 10 sdng5_M sdnr_I1 = sdu_ok u1) /\
  (exists u2, sd_unit U U E E E E E E E E E U sdnr_dv sdng5_d 10 sdng5_M sdng5_I = sdu_ok u2) /\
  (exists s, sigma_trans U E E E U E E E E E U E E U sdnr_dv sdnr_d1 10 sdnr_dv sdng5_d 10
               sdng5_M sdnr_h = str_ok s).
Proof. split; [|split]; eexists; vm_compute; reflexivity. Qed.

Lemma sdnr_not_unit_natural : ~ sd_unit_natural.
Proof.
  intro H.
  destruct sdnr_runs as [[u1 H1] [[u2 H2] [s Hs]]].
  assert (Hresp : sdn_mapping_respects U U E E E E E E E U sdng5_M).
  { intros e He. destruct He. }
  destruct (H unit unit Empty_set Empty_set Empty_set Empty_set Empty_set
    Empty_set Empty_set Empty_set unit Empty_set Empty_set unit unit
    U U E E E E E E E E U E E U sdnr_P1_dec sdnr_P2_dec
    [(tt, tt)] (fun _ _ => obj_ok) tt
    sdnr_dv sdnr_d1 10 sdnr_dv sdng5_d 10 sdng5_M sdnr_h u1 u2 s
    sdng5_map_ok Hresp sdnr_inst_on1 sdng5_inst_on sdnr_tf
    sdnr_d1_right sdnr_d2_right H1 H2 Hs)
    as [dh [c1 [c2 [Hdt [Hc1 [Hc2 Hps]]]]]].
  vm_compute in H1. injection H1 as <-.
  vm_compute in H2. injection H2 as <-.
  vm_compute in Hs. injection Hs as <-.
  vm_compute in Hdt. injection Hdt as <-.
  vm_compute in Hc1. injection Hc1 as <-.
  vm_compute in Hc2. injection Hc2 as <-.
  destruct Hps as [_ [_ [_ Hsk]]].
  destruct (Hsk tt) as [v [v' [Hv [Hv' Hp]]]].
  { exists tt. left. reflexivity. }
  vm_compute in Hv. injection Hv as <-.
  vm_compute in Hv'. injection Hv' as <-.
  apply provable_well_sorted_proof in Hp.
  destruct Hp as [_ [srt [Hs1 Hs2]]].
  vm_compute in Hs1. vm_compute in Hs2.
  first [discriminate Hs1 | discriminate Hs2].
Qed.

Print Assumptions sdnr_not_unit_natural.
