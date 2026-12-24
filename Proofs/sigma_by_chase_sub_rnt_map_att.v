(* Piece rnt_map_att of Proofs/sigma_by_chase_rnt_iface.v (row
   sigma-by-chase). map_check ok gives map_wf; the first
   entry kept by dedup_keys is the maps_to entry that att_image_ok talks
   about, and assoc_lookup reads the same first entry. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_schema Spec.base_mapping Spec.rel_sigma_eds
  Proofs.sigma_by_chase_rnt_iface.
From CqlCoq Require Spec.base_mapping_check Proofs.base_mapping_check.
Set Warnings "-register-all,-notation-for-abbreviation".

Section Aux.
  Variables K X : Type.
  Variable K_eq_dec : forall x y : K, {x = y} + {x <> y}.

  Lemma rnta_dedup_first (l : list (K * X)) k v :
    In (k, v) (dedup_keys K_eq_dec l) -> maps_to l k v.
  Proof.
    induction l as [|[k0 v0] l IH]; cbn [dedup_keys dedup_by]; [intros []|].
    intros [H|H].
    - injection H as <- <-. exists [], l. split; [reflexivity|intros w Hw; inversion Hw].
    - apply filter_In in H as [H1 H2].
      change (In (k, v) (dedup_keys K_eq_dec l)) in H1.
      cbn in H2. destruct (K_eq_dec k0 k) as [E|Hne]; [discriminate H2|].
      destruct (IH H1) as (l1 & l2 & -> & Hn).
      exists ((k0, v0) :: l1), l2. split; [reflexivity|].
      intros w [E|Hi]; [injection E as E; exact (Hne E)|exact (Hn w Hi)].
  Qed.

  Lemma rnta_lookup_maps_to (l : list (K * X)) k v :
    maps_to l k v -> assoc_lookup K_eq_dec k l = Some v.
  Proof.
    intros (l1 & l2 & -> & Hn).
    induction l1 as [|[k1 v1] l1 IH]; cbn.
    - destruct (K_eq_dec k k) as [_|C]; [reflexivity|exfalso; apply C; reflexivity].
    - destruct (K_eq_dec k k1) as [E|_].
      + exfalso. apply (Hn v1). left. rewrite E. reflexivity.
      + apply IH. intros w Hi. apply (Hn w). right. exact Hi.
  Qed.

  Lemma rnta_lookup_in (l : list (K * X)) k v :
    assoc_lookup K_eq_dec k l = Some v -> In (k, v) l.
  Proof.
    induction l as [|[k1 v1] l IH]; cbn; [discriminate|].
    destruct (K_eq_dec k k1) as [E|_].
    - intros H. injection H as <-. left. rewrite E. reflexivity.
    - intros H. right. exact (IH H).
  Qed.
End Aux.

Theorem rnt_map_att_proof : Proofs.sigma_by_chase_rnt_iface.rnt_map_att.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test x
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec M a s ty i Hchk Hin Himg.
  pose proof (proj1 (Proofs.base_mapping_check.map_check_correct_proof V Ty Sym
    En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test x V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Obj_eq_dec M) Hchk) as Hwf.
  destruct Hwf as (_ & _ & _ & Hens & _ & Hatt & _).
  pose proof (Hatt a i (rnta_lookup_in _ _ Att1_eq_dec _ _ _ Himg)) as (en & ty' & Hm & Hme & Hhs).
  pose proof (rnta_dedup_first _ _ Att1_eq_dec _ _ _ Hin) as Hm0.
  assert (Heq : (s, ty) = (en, ty')).
  { pose proof (rnta_lookup_maps_to _ _ Att1_eq_dec _ _ _ Hm0) as L0.
    pose proof (rnta_lookup_maps_to _ _ Att1_eq_dec _ _ _ Hm) as L1.
    rewrite L0 in L1. injection L1 as <- <-. reflexivity. }
  injection Heq as <- <-.
  split; [exact (rnta_lookup_maps_to _ _ En1_eq_dec _ _ _ Hme)|].
  split.
  - destruct Hme as (l1 & l2 & Hl & _).
    assert (Hi : In (s, ai_en i) (map_ens M)) by (rewrite Hl; apply in_or_app; right; left; reflexivity).
    exact (proj2 (Hens _ _ Hi)).
  - exact Hhs.
Qed.

Print Assumptions rnt_map_att_proof.
