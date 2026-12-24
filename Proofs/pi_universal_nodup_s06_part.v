(* Part (a) of pun_step_onto_HB: Pi_M(I) has a part
   at the entity of every generator of J. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_s06_parts Proofs.pi_parts_by_prep
  Proofs.base_saturate Proofs.base_term_type Spec.pi_universal Spec.pi_inst.
Set Warnings "-register-all".

Lemma pun6_forall2_in_l {A B : Type} (R : A -> B -> Prop) (l : list A) (m : list B) :
  Forall2 R l m -> forall a, In a l -> exists b, In b m /\ R a b.
Proof.
  intro H. induction H as [|a b l m Hr _ IH]; intros a0 Ha; [destruct Ha|].
  destruct Ha as [<-|Ha].
  - exists b. split; [left; reflexivity | exact Hr].
  - destruct (IH a0 Ha) as (b0 & Hb & Hr0). exists b0. split; [right; exact Hb | exact Hr0].
Qed.

Lemma pun6_HB_part_proof : Proofs.pi_universal_nodup_s06_parts.pun6_HB_part.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t
    Henum Hset Hnd1 Hnd2 HsJ Hf Hg.
  destruct Hset as (_&_&_&_&_&_&_&_&_&Hpi).
  destruct HsJ as (Hsch & Hwf & _).
  destruct Hwf as (_ & _ & Hgen & _).
  apply Proofs.base_term_type.maps_to_in in Hg.
  pose proof (Hgen g t Hg) as Ht. rewrite Hsch in Ht.
  destruct (Proofs.pi_parts_by_prep.pi_parts_by_prep_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ Hpi) as [Hfix _].
  destruct (pun6_forall2_in_l _ _ _ Hfix t Ht) as (P0 & HP0 & HenP0 & _).
  assert (Hin : In (t, P0) (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o))).
  { apply in_map_iff. exists P0. rewrite HenP0. split; [reflexivity | exact HP0]. }
  destruct (Proofs.base_saturate.key_lookup_has _ _ En2_eq_dec t _ P0 Hin) as (P & HP).
  exists P. exact HP.
Qed.

Print Assumptions pun6_HB_part_proof.
