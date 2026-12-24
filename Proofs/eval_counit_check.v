(* Proofs for piece eval-counit-check. Statements: Spec/eval_counit_check.v
  . For each proposition <thm>, a closed proof <thm>_proof.
   Reuses the proved lemmas of Proofs.sigma_check (sch_rx_sameb_correct_proof)
   and Proofs.base_map_comp (sch_equalsb_correct_proof). Does not use
   Proofs.eval_counit. No axioms. *)

From Stdlib Require Import List Bool.
From CqlCoq Require Import Spec.eval_counit_check Spec.sigma_check Spec.base_map_comp
  Spec.rel_query Spec.eval_counit.
From CqlCoq Require Import Proofs.sigma_check Proofs.base_map_comp.

(* ------------------------------------------------------------------ *)
(* counit_checked_spec: the three cases, by the two tests.             *)
(* ------------------------------------------------------------------ *)

Lemma ecc_counit_checked_spec : Spec.eval_counit_check.counit_checked_spec.
Proof.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    XQ XI IS o d fuel order reduction require fast Q IP IT IA iq.
  cbv zeta.
  unfold Spec.eval_counit_check.counit_checked.
  split.
  - (* test 1 refuses exactly when the two expressions differ *)
    intro Hn.
    destruct (Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                NM_eq_dec RT_eq_dec OX_eq_dec XQ XI) eqn:Hs.
    + exfalso. apply Hn.
      exact (proj1 (Proofs.sigma_check.sch_rx_sameb_correct_proof TE IM OK OV NM RT OX
                      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
                      OX_eq_dec XQ XI) Hs).
    + reflexivity.
  - split.
    + (* same expressions, test 2 refuses *)
      intros Hsame Hne.
      destruct (Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                  NM_eq_dec RT_eq_dec OX_eq_dec XQ XI) eqn:Hs.
      * destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec
                    Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
                    (Spec.rel_query.q_src Q) IS) eqn:He.
        -- exfalso. apply Hne.
           exact (proj1 (Proofs.base_map_comp.sch_equalsb_correct_proof
                           V Ty En1 Sym Fk1 Att1 Obj V_eq_dec Ty_eq_dec En1_eq_dec
                           Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
                           (Spec.rel_query.q_src Q) IS) He).
        -- reflexivity.
      * exfalso.
        pose proof (proj2 (Proofs.sigma_check.sch_rx_sameb_correct_proof TE IM OK OV NM RT OX
                             TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
                             OX_eq_dec XQ XI) Hsame) as Hb.
        rewrite Hs in Hb. discriminate.
    + (* same expressions, test 2 passes, the answer is eval_counit *)
      intros Hsame Heq.
      destruct (Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                  NM_eq_dec RT_eq_dec OX_eq_dec XQ XI) eqn:Hs.
      * destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En1_eq_dec
                    Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
                    (Spec.rel_query.q_src Q) IS) eqn:He.
        -- reflexivity.
        -- exfalso.
           pose proof (proj2 (Proofs.base_map_comp.sch_equalsb_correct_proof
                                V Ty En1 Sym Fk1 Att1 Obj V_eq_dec Ty_eq_dec En1_eq_dec
                                Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
                                (Spec.rel_query.q_src Q) IS) Heq) as Hb.
           rewrite He in Hb. discriminate.
      * exfalso.
        pose proof (proj2 (Proofs.sigma_check.sch_rx_sameb_correct_proof TE IM OK OV NM RT OX
                             TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
                             OX_eq_dec XQ XI) Hsame) as Hb.
        rewrite Hs in Hb. discriminate.
Qed.

Definition counit_checked_spec_proof : Spec.eval_counit_check.counit_checked_spec :=
  ecc_counit_checked_spec.
