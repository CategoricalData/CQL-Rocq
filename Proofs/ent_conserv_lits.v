(* Proofs for piece ent-conserv-lits.
   The three claims are proved in Proofs.sd4_ent_conserv (ec_F1, ec_F2,
   ec_F2_pu). Their propositions are the ones up to variable names,
   so each proof is the corresponding existing term. No axioms. *)

From CqlCoq Require Import Spec.ent_conserv_lits.
From CqlCoq Require Import Proofs.sd4_ent_conserv.

Lemma ent_conserv_lits_with_vals_proof :
  Spec.ent_conserv_lits.ent_conserv_lits_with_vals.
Proof.
  exact ec_F1_proof.
Qed.

Lemma ent_conserv_lits_dec_collage_proof :
  Spec.ent_conserv_lits.ent_conserv_lits_dec_collage.
Proof.
  exact ec_F2_proof.
Qed.

Lemma ent_conserv_lits_th_with_proof :
  Spec.ent_conserv_lits.ent_conserv_lits_th_with.
Proof.
  (* The spec binds java_tys and obj_test before the eq_dec arguments;
     ec_F2_pu binds them after. Same proposition, different order. *)
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd End P js ts t t' en Hs H.
  exact (ec_F2_pu_proof V Ty En Sym Fk Att Gen Sk Obj Cls
           Vd Tyd Symd Fkd Attd Gend Skd Objd End
           java_tys obj_test P js ts t t' en Hs H).
Qed.

Print Assumptions ent_conserv_lits_with_vals_proof.
Print Assumptions ent_conserv_lits_dec_collage_proof.
Print Assumptions ent_conserv_lits_th_with_proof.
