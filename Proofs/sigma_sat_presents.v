(* Proof of sigma_sat_presents (Spec/sigma_sat_presents.v).
   Done: everything. Method: sigma_tables finishing gives
   saturate over (inst_sch J) (sigma_collage J) = run_ok T. The proof of
   saturate_correct (copied and generalised in
   Proofs/sigma_sat_presents_core.v) only needs the instance equations
   that en_eqs_of_col reads, so it applies to sigma_collage J directly,
   with the theory of inst_collage J; this also covers the case where a
   typeside equation with empty context and variable left side makes
   saturate_inst J stop. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_decide_sound Spec.base_diverge_guard
  Spec.base_saturate_correct Spec.sigma_tables Spec.sigma_sat_presents.
From CqlCoq Require Import Proofs.sigma_tables Proofs.sigma_sat_presents_core.

Lemma sigma_sat_presents_proof : sigma_sat_presents.
Proof.
  unfold sigma_sat_presents.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dv d fuel M I o Hd Hs.
  destruct (sgt_ok_parts V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
              Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec dv d fuel M I o Hs) as [HP [Hc [Hsg Ht]]].
  destruct (sgt_sg_run_ok_inv En2_eq_dec Fk2_eq_dec Gen_eq_dec dv d fuel
              (inst_sch (sgt_out_pres o)) (sgt_out_col o) (sgt_out_tables o) Hsg)
    as [_ Hsat].
  rewrite Hc in Hsat.
  set (J := sgt_out_pres o) in *.
  unfold saturate in Hsat.
  destruct (sat_en_collage (inst_sch J) (sigma_collage J)) as [Z|w] eqn:HZ;
    [|discriminate Hsat].
  destruct (d fuel Z) as [q|why] eqn:Hdq; [|discriminate Hsat].
  eapply (saturate_correct_sigma V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
            Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec d fuel J Z q
            (sgt_out_tables o) HZ Hdq).
  - exact (Hd fuel Z q Hdq).
  - unfold saturate. rewrite HZ, Hdq. exact Hsat.
Qed.

Print Assumptions sigma_sat_presents_proof.
