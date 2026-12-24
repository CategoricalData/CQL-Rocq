(* Proofs for piece ytab-nf-compose (a): ytab_nf_repr.
   (a) is proved here; (b) is in Proofs/ytab_nf_compose_b.v. *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_collage Spec.base_instance Spec.base_saturate Spec.base_talg.
From CqlCoq Require Import Proofs.base_saturate Proofs.pi_repr
  Proofs.talg_nf_sorts.
From CqlCoq Require Spec.ytab_nf_compose Spec.pi_repr Spec.talg_nf_sorts.

Theorem ytab_nf_repr_proof : Spec.ytab_nf_compose.ytab_nf_repr.
Proof.
  unfold Spec.ytab_nf_compose.ytab_nf_repr.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec d fuel
    S g en T e x HR Hx.
  destruct (Proofs.pi_repr.repr_ok_is_saturation_proof _ _ _ _ _ _ _ _ _
              En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en T HR) as [_ HS].
  unfold sat_en, rows_of in Hx.
  apply in_map_iff in Hx. destruct Hx as [[x' tx] [E1 H1]]. simpl in E1.
  subst x'.
  apply in_map_iff in H1. destruct H1 as [[x2 [e2 t2]] [E2 H2]].
  apply filter_In in H2. destruct H2 as [Hin _].
  simpl in E2. injection E2 as -> ->.
  destruct (key_lookup_has _ _ Nat.eq_dec x (sat_rows T) _ Hin) as [[e3 u] Hl].
  exists u. split.
  - unfold sat_repr. rewrite Hl. reflexivity.
  - refine (Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof V Ty En Sym Fk Att
      Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec d fuel
      (Spec.pi_repr.repr_pres S g en) T x u HS _).
    unfold sat_repr. rewrite Hl. reflexivity.
Qed.


From CqlCoq Require Proofs.ytab_nf_compose_b.
Theorem ytab_nf_compose_proof : Spec.ytab_nf_compose.ytab_nf_compose.
Proof. exact Proofs.ytab_nf_compose_b.ytab_nf_compose_b. Qed.
