(* sd-natural, gaps G2L, G6L, G8L.
   Proofs of three lits gaps of Proofs/sd_nat_lits_gaps.v:
     G2L sdnl_gap_trans_nf   proved: application of
                             Proofs.sd_univ_lits_fs_tail.sdulft_B_nf
                             (the statements match argument for argument).
     G8L sdnl_gap_counit_ty  proved: a bridge from the plain sort hypothesis
                             (sort_of in the collage of JP) to the
                             pu_sort_with hypothesis of
                             sdulc_counit_ty_lits_proof, then application.
     G6L sdnl_gap_trans_sort not proved here.  sdulft_B_sort only gives the
                             conclusion for srt = inr en (an entity sort).
                             The gap quantifies over srt: Ty + En, and is
                             false as stated (Proofs/sd_nat_lits_g6.v);
                             a weaker form is in Proofs/sd_nat_lits_g6p.v.
   No unproved placeholders and no axiom declarations. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_instance Spec.base_collage
  Spec.base_decide_free Spec.declare_monotone Spec.pi_universal
  Spec.base_diverge_guard Spec.base_mapping Spec.sd_counit Spec.sd_natural
  Spec.sd_natural_lits Spec.delta_inst.
From CqlCoq Require Proofs.declare_monotone Proofs.sd_univ_lits_fs_tail.
From CqlCoq Require Import Proofs.sd_nat_lits_gaps.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* G2L: sdnl_gap_trans_nf.  Line by line, the statement of             *)
(* Proofs.sd_univ_lits_fs_tail.sdulft_B_nf is the same as the gap's:   *)
(* same binders (Vd..Objd, End, java_tys, obj_test, t, J1, J2, en, x,  *)
(* a, r, b, b'), same five hypotheses in the same order, same           *)
(* conclusion (talg_nf of b equals talg_nf of b').                     *)
(* ------------------------------------------------------------------ *)

Lemma sdnl_gap_trans_nf_proof : sdnl_gap_trans_nf.
Proof.
  unfold sdnl_gap_trans_nf.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test En_eq_dec
    t J1 J2 en x a r b b'.
  intros hsch HP1 HP2 hval Ha Hx Hr Hb Hb'.
  exact (Proofs.sd_univ_lits_fs_tail.sdulft_B_nf
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
           Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
           java_tys obj_test
           t J1 J2 en x a r b b' hsch HP1 HP2 hval Ha Hx Hr Hb Hb').
Qed.

Print Assumptions sdnl_gap_trans_nf_proof.

(* ------------------------------------------------------------------ *)
(* G8L: sdnl_gap_counit_ty.  Comparison with                           *)
(* Proofs.sd_univ_lits_fs_tail.sdulc_counit_ty_lits (same 13 types, 12 *)
(* equality deciders, java_tys, obj_test, fk_var, dJ, fuelJ, dv, d,    *)
(* fuel, M, JP, JT, JA, k, b, ty, v and the eight hypotheses in the    *)
(* same order; same conclusion).  ONE DIFFERENCE: the gap's sort        *)
(* hypothesis is the plain sort_of in the collage of JP with [],       *)
(* sdulc_counit_ty_lits asks for pu_sort_with JP [] b.  The bridge      *)
(* below is the one used by sdulft_en_to_sort_with: the plain sort      *)
(* holds in the declared theory, by declare_monotone_sort with the      *)
(* empty list of entries to add.                                        *)
(* ------------------------------------------------------------------ *)

Lemma sdnl_gap_counit_ty_proof : sdnl_gap_counit_ty.
Proof.
  unfold sdnl_gap_counit_ty.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dJ fuelJ dv d fuel M JP JT JA k b ty v.
  intros HM HJ HdJ HT HA Hk Hsort0 Hv.
  assert (Hsort : Spec.pi_universal.pu_sort_with java_tys obj_test
            V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
            Sk_eq_dec Obj_eq_dec En2_eq_dec JP [] b = Some (inl ty)).
  { unfold Spec.pi_universal.pu_sort_with.
    rewrite Proofs.declare_monotone.dm_pu_th.
    apply (Proofs.declare_monotone.declare_monotone_sort_proof
             V Ty En2 Sym Fk2 Att2 Gen Sk Obj
             V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En2_eq_dec
             (Spec.base_collage.inst_collage JP) []
             (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec
                JP [] [b]) [] b (inl ty)).
    - intros x Hx. destruct Hx.
    - rewrite Proofs.declare_monotone.dm_pd_nil. exact Hsort0. }
  exact (Proofs.sd_univ_lits_fs_tail.sdulc_counit_ty_lits_proof
           _ _ _ _ _ _ _ _ _ _ _ _ _
           V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           java_tys obj_test fk_var dJ fuelJ dv d fuel M JP JT JA k b ty v
           HM HJ HdJ HT HA Hk Hsort Hv).
Qed.

Print Assumptions sdnl_gap_counit_ty_proof.

(* ------------------------------------------------------------------ *)
(* G6L: sdnl_gap_trans_sort is not proved here. It is false as        *)
(* stated (Proofs/sd_nat_lits_g6.v, sdnl_gap_trans_sort_false); a     *)
(* weaker form is proved in Proofs/sd_nat_lits_g6p.v.                 *)
