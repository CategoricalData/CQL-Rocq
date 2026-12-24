(* Proofs for piece map-trans-respects. Statements:
   Spec/map_trans_respects.v.
   Helpers: Proofs/map_trans_respects_tables.v (symbol tables of a
   collage's theory, kb_sort inversion, monotonicity in the value list),
   Proofs/map_trans_respects_core.v (translation along M keeps sorts).
   All four theorems are proved, with no axioms
   (Print Assumptions: closed under the global context).
   Proof outline: (a) Proofs.map_trans_respects_core.core, by induction
   on the term, with the value list of the target theory chosen to hold
   the source's schema-equation values, the term's values and the values
   of every attribute image; then shrunk to the term's own values.
   (b) core.main, by induction on the source derivation (pv_mut): pv_ax
   splits into schema equations (map_respects_eqs witnesses, merged into
   one value list and lifted with pv_mono), typeside equations (kept by
   the translation, the same in T by the one-typeside hypothesis) and
   value equations (reflexivity); pv_att and pv_fk by a congruence lemma
   for term_subst1 (cong); pv_subst by translating the substitution
   (sg2) and tr_subst. (c), (d) are (a), (b) at the context (v: c). *)

From Stdlib Require Import List PeanoNat Bool Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_mapping_eqs
  Spec.base_talg Spec.sigma_types_iff Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.map_trans_respects.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.base_decide_sound Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Theorem map_trans_sorted_proof : map_trans_sorted.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls Vd Tyd Symd En1d Fk1d
    Att1d En2d Fk2d Att2d Objd java_tys obj_test fk_var M Hwf Hts.
  exact (sorted_main (Hwf := Hwf) (Hts := Hts)).
Qed.

Theorem map_trans_sorted_obs_proof : map_trans_sorted_obs.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls Vd Tyd Symd En1d Fk1d
    Att1d En2d Fk2d Att2d Objd java_tys obj_test fk_var M Hwf Hts.
  exact (sorted_obs_main (Hwf := Hwf) (Hts := Hts)).
Qed.

Theorem map_trans_provable_proof : map_trans_provable.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls Vd Tyd Symd En1d Fk1d
    Att1d En2d Fk2d Att2d Objd java_tys obj_test fk_var M Hwf Hts.
  exact (provable_main (Hwf := Hwf) (Hts := Hts)).
Qed.

Theorem map_trans_eq_obs_proof : map_trans_eq_obs.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls Vd Tyd Symd En1d Fk1d
    Att1d En2d Fk2d Att2d Objd java_tys obj_test fk_var M Hwf Hts Hre
    c c2 v tau t t' u u' Hc _ _ Hu Hu'.
  exact (eq_obs_main (Hwf := Hwf) (Hts := Hts) Hre c c2 v tau t t' u u' Hc Hu Hu').
Qed.

Print Assumptions map_trans_sorted_proof.
Print Assumptions map_trans_sorted_obs_proof.
Print Assumptions map_trans_provable_proof.
Print Assumptions map_trans_eq_obs_proof.
