(* Proofs for piece pi-inst-sat-finish. Statements: Spec/pi_inst_sat_finish.v
  . For each proposition <thm>, a proof <thm>_proof. No helper
   lemmas, no axioms. *)

From CqlCoq Require Spec.pi_inst_sat_finish.

Theorem pi_inst_sat_finish_eq_proof : Spec.pi_inst_sat_finish.pi_inst_sat_finish_eq.
Proof.
  unfold Spec.pi_inst_sat_finish.pi_inst_sat_finish_eq.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT H.
  unfold Spec.pi_inst.pi_inst.
  rewrite H.
  reflexivity.
Qed.

Theorem pi_inst_sat_finish_proof : Spec.pi_inst_sat_finish.pi_inst_sat_finish.
Proof.
  unfold Spec.pi_inst_sat_finish.pi_inst_sat_finish.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o.
  unfold Spec.pi_inst.pi_inst.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT | w] eqn:Hs.
  - split.
    + intro H.
      exists IT.
      split; [reflexivity | exact H].
    + intros [IT' [H1 H2]].
      injection H1 as <-.
      exact H2.
  - split.
    + intro H. cbn in H. discriminate H.
    + intros [IT' [H1 _]]. discriminate H1.
Qed.
