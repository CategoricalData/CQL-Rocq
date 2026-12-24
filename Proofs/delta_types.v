(* Proofs for piece delta-types (statements in Spec/delta_types.v). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.delta_types.
From CqlCoq Require Import Spec.delta_inst.
From CqlCoq Require Import Spec.base_talg Spec.base_instance Spec.base_mapping Spec.base_saturate.

Lemma delta_types_proof : delta_types.
Proof.
  unfold delta_types.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out H.
  unfold Spec.delta_inst.delta_inst in H.
  unfold Spec.delta_inst.dl_bind in H.
  cbn [Spec.delta_inst.dl_map] in H.
  repeat match type of H with
  | context[match ?r with Spec.delta_inst.dl_ok _ => _ | Spec.delta_inst.dl_stop _ => _ end] =>
      destruct r eqn:?; cbn in H; try discriminate
  end.
  injection H as <-.
  split; reflexivity.
Qed.

Lemma delta_types_of_inst_proof : delta_types_of_inst.
Proof.
  unfold delta_types_of_inst.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M I d fuel JT A out _ _ H3.
  eapply delta_types_proof; eassumption.
Qed.
