(* Proofs for pi-universal-nodup, Y3: pun_yon_J_rows_unique.
   Route as pun_row_of_pic (s04): sat_presents of JT (fourth clause),
   ent_conserv_lits_th_with_proof to pass from the theory with declared
   values for [r1; r2] to the bare collage theory. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_yon_iface Proofs.pi_universal_nodup_s04
  Proofs.pi_values_complete Proofs.ent_conserv_lits Proofs.declare_monotone
  Proofs.base_saturate_correct
  Spec.pi_universal Spec.pi_inst Spec.base_saturate Spec.base_saturate_correct.
Set Warnings "-register-all,-notation-for-abbreviation".

Lemma pun_yon_J_rows_unique_proof : Proofs.pi_universal_nodup_yon_iface.pun_yon_J_rows_unique.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ
    x1 x2 e1 e2 r1 r2 Hset H1 H2 Heq.
  destruct Hset as (_&_&HdR&HSat&_).
  pose proof (Proofs.pi_universal_nodup_s04.pun_sat_presents V Ty Sym En2 Fk2 Att2 GenJ SkJ
    Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP dJ fuelJ JT HdR HSat) as HPr.
  destruct HPr as (HN & HR & _ & HU & _).
  pose proof (HR x1 e1 r1 H1) as Hs0.
  assert (Hr1 := H1). assert (Hr2 := H2).
  refine (HU x1 x2 e1 e2 r1 r2 H1 H2 _).
  unfold Spec.base_saturate_correct.pres_provable.
  refine (Proofs.ent_conserv_lits.ent_conserv_lits_th_with_proof
            V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test
            V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
            Obj_eq_dec En2_eq_dec JP [] [r1; r2] r1 r2 e1 _ Heq).
  unfold Spec.pi_universal.pu_th_with.
  rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
             _ _ _ _ _ _ _ _ _ JP).
  eapply Proofs.declare_monotone.declare_monotone_sort_proof; [apply incl_nil_l|].
  rewrite Proofs.declare_monotone.declare_monotone_nil_proof.
  exact Hs0.
Qed.

Print Assumptions pun_yon_J_rows_unique_proof.
