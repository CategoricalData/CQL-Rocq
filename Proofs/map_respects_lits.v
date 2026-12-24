(* Proofs for piece map-respects-lits (Spec/map_respects_lits.v).
   Two named propositions: col_eq_lits_of_plain and
   map_respects_lits_of_plain. The first is monotonicity of provability
   in the declared external values (Proofs/declare_monotone.v,
   declare_monotone_provable_proof) with the empty list as the smaller
   declaration, plus pi_declare Z [] = Z. The second is the first one
   applied pointwise under map_respects_eqs. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_collage Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_mapping Spec.base_mapping_eqs
  Spec.pi_inst Spec.pi_universal Spec.base_term_type Spec.base_decide
  Spec.map_respects_lits.
From CqlCoq Require Import Proofs.declare_monotone.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Helper: declaring nothing gives the collage back, as an equality.   *)
(* ------------------------------------------------------------------ *)

Lemma mrl_pd_nil {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj) :
  Spec.pi_inst.pi_declare C [] = C.
Proof.
  destruct C as [s e a f g k eqs]. unfold Spec.pi_inst.pi_declare. cbn.
  rewrite app_nil_r. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* col_eq_lits_of_plain.                                               *)
(* ------------------------------------------------------------------ *)

Lemma col_eq_lits_of_plain_proof : Spec.map_respects_lits.col_eq_lits_of_plain.
Proof.
  unfold Spec.map_respects_lits.col_eq_lits_of_plain.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd C c u v H.
  unfold Spec.map_respects_lits.col_eq_lits, Spec.map_respects_lits.col_th_lits.
  apply (declare_monotone_provable_proof V Ty En Sym Fk Att Gen Sk Obj
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd C [] _ c u v (incl_nil_l _)).
  rewrite (mrl_pd_nil C).
  exact H.
Qed.

(* ------------------------------------------------------------------ *)
(* map_respects_lits_of_plain.                                         *)
(* ------------------------------------------------------------------ *)

Lemma map_respects_lits_of_plain_proof :
  Spec.map_respects_lits.map_respects_lits_of_plain.
Proof.
  unfold Spec.map_respects_lits.map_respects_lits_of_plain.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd M H.
  unfold Spec.map_respects_lits.map_respects_lits.
  unfold Spec.base_mapping_eqs.map_respects_eqs in *.
  intros e He.
  specialize (H e He).
  unfold Spec.base_mapping_eqs.eq_respected in *.
  destruct H as (en2 & l2 & r2 & H1 & H2 & H3 & H4).
  exists en2, l2, r2.
  repeat split; try assumption.
  apply (col_eq_lits_of_plain_proof V Ty En2 Sym Fk2 Att2 Empty_set Empty_set
    Obj Cls java_tys obj_test Vd Tyd Symd Fk2d Att2d
    Spec.base_mapping_eqs.empty_set_eq_dec Spec.base_mapping_eqs.empty_set_eq_dec
    Objd En2d _ _ _ _).
  exact H4.
Qed.
