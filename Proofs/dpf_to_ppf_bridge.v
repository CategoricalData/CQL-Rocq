(* Proofs for piece dpf-to-ppf-bridge.
   Statement: Spec/dpf_to_ppf_bridge.v. Proves
   dpf_to_ppf_bridge_proof. No helper lemmas. No axioms.

   Route: intro the antecedent and every argument of ppf_delta_faithful,
   unfold ppf_delta_faithful, intro its premises, then apply the antecedent
   at the same arguments with context [] and left term t_sk g. The labelled
   null premise (In (g, ty) (inst_sks...)) is not used. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.delta_pres_decider_faithful
  Spec.pi_plan_fixed_given_faithful Spec.dpf_to_ppf_bridge.

Theorem dpf_to_ppf_bridge_proof : Spec.dpf_to_ppf_bridge.dpf_to_ppf_bridge.
Proof.
  unfold Spec.dpf_to_ppf_bridge.dpf_to_ppf_bridge.
  intros H V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M.
  unfold Spec.pi_plan_fixed_given_faithful.ppf_delta_faithful.
  intros Hs1 Hs2 Hts Hmw Hdr t YT YA DO g ty s Hr Ht Hd _Hin Hq Heq.
  exact (H V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO
    [] (Spec.base_term.t_sk _ _ _ _ _ _ _ _ g) s
    Hs1 Hs2 Hts Hmw Hdr Hr Ht Hd Hq Heq).
Qed.

Print Assumptions dpf_to_ppf_bridge_proof.
