(* Proofs for piece eval-coeval-check. Statements: Spec/eval_coeval_check.v
  . For each proposition <thm>, a closed proof <thm>_proof.
   Reuses the proved lemmas of Proofs.sigma_check (sch_rx_sameb_correct_proof)
   and Proofs.base_map_comp (sch_equalsb_correct_proof). No axioms. *)

From Stdlib Require Import List Bool.
From CqlCoq Require Import Spec.eval_coeval_check Spec.sigma_check Spec.base_map_comp
  Spec.rel_query Spec.eval_coeval_pres.
From CqlCoq Require Import Proofs.sigma_check Proofs.base_map_comp.

(* ------------------------------------------------------------------ *)
(* coeval_checked_spec: the three cases, by the two tests.             *)
(* ------------------------------------------------------------------ *)

Lemma cec_coeval_checked_spec : Spec.eval_coeval_check.coeval_checked_spec.
Proof.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Sk_eq_dec Obj_eq_dec XJ XQ JS JT JA Q.
  cbv zeta.
  unfold Spec.eval_coeval_check.coeval_checked.
  split.
  - (* test 1 refuses exactly when the two expressions differ *)
    intro Hn.
    destruct (Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                NM_eq_dec RT_eq_dec OX_eq_dec XJ XQ) eqn:Hs.
    + exfalso. apply Hn.
      exact (proj1 (Proofs.sigma_check.sch_rx_sameb_correct_proof TE IM OK OV NM RT OX
                      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
                      OX_eq_dec XJ XQ) Hs).
    + reflexivity.
  - split.
    + (* same expressions, test 2 refuses *)
      intros Hsame Hne.
      destruct (Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                  NM_eq_dec RT_eq_dec OX_eq_dec XJ XQ) eqn:Hs.
      * destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec
                    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                    (Spec.rel_query.q_dst Q) JS) eqn:He.
        -- exfalso. apply Hne.
           exact (proj1 (Proofs.base_map_comp.sch_equalsb_correct_proof
                           V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec En2_eq_dec
                           Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                           (Spec.rel_query.q_dst Q) JS) He).
        -- reflexivity.
      * exfalso.
        pose proof (proj2 (Proofs.sigma_check.sch_rx_sameb_correct_proof TE IM OK OV NM RT OX
                             TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
                             OX_eq_dec XJ XQ) Hsame) as Hb.
        rewrite Hs in Hb. discriminate.
    + (* same expressions, test 2 passes, the answer is coeval_pres *)
      intros Hsame Heq.
      destruct (Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                  NM_eq_dec RT_eq_dec OX_eq_dec XJ XQ) eqn:Hs.
      * destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec
                    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                    (Spec.rel_query.q_dst Q) JS) eqn:He.
        -- reflexivity.
        -- exfalso.
           pose proof (proj2 (Proofs.base_map_comp.sch_equalsb_correct_proof
                                V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec En2_eq_dec
                                Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                                (Spec.rel_query.q_dst Q) JS) Heq) as Hb.
           rewrite He in Hb. discriminate.
      * exfalso.
        pose proof (proj2 (Proofs.sigma_check.sch_rx_sameb_correct_proof TE IM OK OV NM RT OX
                             TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
                             OX_eq_dec XJ XQ) Hsame) as Hb.
        rewrite Hs in Hb. discriminate.
Qed.

Definition coeval_checked_spec_proof : Spec.eval_coeval_check.coeval_checked_spec :=
  cec_coeval_checked_spec.
