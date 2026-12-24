(* Piece sd-natural (restated with literals declared): proofs of
   Spec.sd_natural_lits.sd_unit_natural_lits and
   Spec.sd_natural_lits.sd_counit_natural_lits.

   Both unit and counit are proved. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.sd_natural_lits.

From Stdlib Require Import List.
Import ListNotations.

(* Helper: when no external value of the terms ts is accepted,
   the theory pu_th_with reads is the collage theory with just js declared. *)
Lemma sdnl_th_with_no_lits {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty))
    (ts : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)) :
  Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
       (Spec.base_collage.inst_collage P))) ts = [] ->
  Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P js ts
  = Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage P js).
Proof.
  intros H. unfold Spec.pi_universal.pu_th_with. rewrite H, app_nil_r. reflexivity.
Qed.

(*: the counit square with literals, from the squares interface
   (Proofs/sd_nat_lits_sq_iface.v) and its proof (Proofs/sd_nat_lits_sq_counit.v). *)
From CqlCoq Require Proofs.sd_nat_lits_sq_iface Proofs.sd_nat_lits_sq_counit.

Theorem sd_counit_natural_lits_proof : Spec.sd_natural_lits.sd_counit_natural_lits.
Proof.
  exact (Proofs.sd_nat_lits_sq_iface.sdnl_counit_assembly
           Proofs.sd_nat_lits_sq_counit.sdnl_counit_from_proof).
Qed.
Print Assumptions sd_counit_natural_lits_proof.

(*: the unit square with literals. The original gap G3L was
   refuted (Examples/sd_natural_g3l_break.v); the proof goes through the
   weak-validity chain of Proofs/sd_nat_lits_wk.v, sd_nat_lits_g3k_*.v and
   sd_nat_lits_sq_unit_k.v. *)
From CqlCoq Require Proofs.sd_nat_lits_g3k_eq.

Theorem sd_unit_natural_lits_proof : Spec.sd_natural_lits.sd_unit_natural_lits.
Proof. exact Proofs.sd_nat_lits_g3k_eq.sdnl_unit_natural_lits_K_proof. Qed.
Print Assumptions sd_unit_natural_lits_proof.
