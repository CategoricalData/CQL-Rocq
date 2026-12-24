(* Assemblies for the shared split of the co-eval half of
   Spec.rel_delta_eq_eval.rel_delta_coeval_iso: each open step of
   Proofs/rel_delta_eq_eval_cv_iface.v follows from the pieces of
   Proofs/rel_delta_eq_eval_cv_sh_iface.v named in its theorem (and the
   already proved steps). Generated from a template; the binder list of
   the step headers is spelled out in the intros. *)
From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide_sound
  Spec.base_saturate_correct Spec.eval_id_law Spec.rel_delta_eq_eval
  Spec.pi_universal Spec.base_inst_model_sound Spec.base_decide_free.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface
  Proofs.rel_delta_eq_eval_cv_sh_iface.
From CqlCoq Require Proofs.rel_delta_eq_eval_cv_presents
  Proofs.rel_delta_eq_eval_cv_gensfun Proofs.rel_delta_eq_eval_cv_gens
  Proofs.rel_delta_eq_eval_cv_deltaok Proofs.rel_delta_eq_eval_cv_onto
  Proofs.rel_delta_eq_eval_cv_talgfwd.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---- onto ---- *)
Theorem rdec_sh_asm_onto :
  rdec_sh_p_fkgen -> rdec_sh_p_genrow -> rdec_step_onto.
Proof.
  intros Hfk Hgr. unfold rdec_step_onto. intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out; cbv zeta; intros h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18; intros dl hdl; cbv zeta.
  pose proof (Hfk TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl) as Fk. pose proof (Hgr TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl) as Gr.
  cbv zeta in Fk, Gr.
  pose proof (Proofs.rel_delta_eq_eval_cv_presents.rdec_step_presents_proof
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as Pr. cbv zeta in Pr.
  pose proof (Proofs.rel_delta_eq_eval_cv_gensfun.rdec_step_gens_fun_proof
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as Gu. cbv zeta in Gu.
  destruct Pr as [_ [HS _]].
  intros e t _ Ht.
  eapply Proofs.rel_delta_eq_eval_cv_onto.onto_terms;
    [exact HS | exact Gu | exact Fk | exact Gr | exact Ht].
Qed.
Print Assumptions rdec_sh_asm_onto.

(* ---- att ---- *)
Theorem rdec_sh_asm_att :
  rdec_sh_p_attrow -> rdec_sh_p_atteq -> rdec_step_att.
Proof.
  intros Ha Hq. unfold rdec_step_att. intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out; cbv zeta; intros h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18; intros dl hdl; cbv zeta.
  pose proof (Ha TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl) as A. pose proof (Hq TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl) as E.
  cbv zeta in A, E.
  intros a e ty l r gg Hk Hl Hr Hg.
  destruct (A a e ty l r Hk Hl Hr) as [w Hw].
  exists w. split; [exact Hw|].
  exact (E a e ty l r gg w Hk Hl Hr Hg Hw).
Qed.
Print Assumptions rdec_sh_asm_att.

(* ---- talg_onto ---- *)
Theorem rdec_sh_asm_talg_onto :
  rdec_sh_n_sk -> rdec_sh_n_att_of -> rdec_sh_n_ind ->
  rdec_step_onto -> rdec_step_att -> rdec_step_talg_onto.
Proof.
  intros Hsk Hat Hind Ho Ha. unfold rdec_step_talg_onto. intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out; cbv zeta; intros h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18.
  pose proof (Hsk TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as K. pose proof (Hind TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as I.
  pose proof (Hat Proofs.rel_delta_eq_eval_cv_deltaok.rdec_step_delta_ok_proof
    Ho Ha TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as A.
  cbv zeta in K, I, A.
  exact (I K A).
Qed.
Print Assumptions rdec_sh_asm_talg_onto.

(* The renaming of sorts along rde_up (Proofs/rel_delta_eq_eval_cv_talgfwd.v,
   sort_up) for the two theories of rdec_sh_syms. *)
Ltac sh_sort_up H1 H2 H3 :=
  exact (fun c t s => Proofs.rel_delta_eq_eval_cv_talgfwd.sort_up
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 t c s).

(* ---- talg_keep ---- *)
Theorem rdec_sh_asm_talg_keep :
  rdec_sh_syms -> rdec_sh_lits -> rdec_step_talg_keep.
Proof.
  intros HS HL. unfold rdec_step_talg_keep. intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out; cbv zeta; intros h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18.
  unfold rdec_talg_keep. cbv zeta. intros u ty Hu.
  pose proof (HL TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as L. cbv zeta in L.
  pose proof (HS TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as HH. cbv zeta in HH.
  destruct (HH (proj1 L) [u]) as [[H1 [H2 H3]] _].
  assert (HRs : forall c t s,
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec Spec.base_talg.empty_set_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
         (Spec.eval_id_law.eil_talg_pres (Spec.base_mapping.map_dst F) JA)
         (Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
            (Spec.base_mapping.map_dst F) JA (Spec.eval_coeval.cv_out_pres out))
         [u]) c t = Some s ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
         Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
         (Spec.eval_coeval.cv_out_pres out)
         (Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
            (Spec.base_mapping.map_dst F) JA (Spec.eval_coeval.cv_out_pres out))
         (map (fun u => Spec.rel_delta_eq_eval.rde_up u) [u]))
      (Proofs.eval_id_law_c4.c4_ctx_up c) (Spec.rel_delta_eq_eval.rde_up t)
    = Some (Proofs.eval_id_law_c4.c4_srt_up s)) by sh_sort_up H1 H2 H3.
  exact (HRs [] u (inl ty) Hu).
Qed.
Print Assumptions rdec_sh_asm_talg_keep.

(* ---- talg_eq_fwd ---- *)
Theorem rdec_sh_asm_talg_eq_fwd :
  rdec_sh_rename_pv -> rdec_sh_syms -> rdec_sh_eqs -> rdec_sh_lits ->
  rdec_step_talg_eq_fwd.
Proof.
  intros HPV HS HE HL. unfold rdec_step_talg_eq_fwd. intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out; cbv zeta; intros h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18.
  unfold rdec_talg_eq_fwd. cbv zeta. intros u w ty Hu Hw Ha.
  pose proof (HL TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as L. cbv zeta in L.
  pose proof (HS TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as HH. cbv zeta in HH.
  destruct (HH (proj1 L) [u; w]) as [[H1 [H2 H3]] Ht].
  pose proof (HE TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 [u; w]) as HE'. cbv zeta in HE'.
  pose proof (fun c t s => Proofs.rel_delta_eq_eval_cv_talgfwd.sort_up
    V Ty Sym En1 Fk1 Att1 Sk Att2 Obj En2
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Sk_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec _ _ H1 H2 H3 t c s) as HRs.
  specialize (HE' HRs Ht).
  exact (HPV V Ty Sym Fk1 Att1 En1 Sk Att2 Obj En2
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En1_eq_dec
    Sk_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec _ _ HRs Ht HE' [] u w Ha).
Qed.
Print Assumptions rdec_sh_asm_talg_eq_fwd.

(* ------------------------------------------------------------------ *)
(* MODEL layer: soundness of the model of P from the pieces.           *)
(* ------------------------------------------------------------------ *)

(* The axioms of P's theory with js declared: o = o for a declared
   value, an equation of P's schema's collage, or one of P's own. *)
Lemma sh_kb_eqs_split {V Ty En Sym Fk Att G K Obj : Type}
    (P : inst_pres V Ty En Sym Fk Att G K Obj) js c l r :
  In (c, l, r) (Spec.base_decide_free.kb_eqs
                  (Spec.base_saturate_correct.col_theory
                     (Spec.pi_inst.pi_dec_collage P js))) ->
  l = r
  \/ (exists ce, In ce (col_eqs (sch_collage (inst_sch P)))
        /\ c = ceq_ctx ce /\ l = ceq_lhs ce /\ r = ceq_rhs ce)
  \/ (exists eq, In eq (inst_eqs P) /\ c = [] /\ l = ieq_lhs eq
        /\ r = ieq_rhs eq).
Proof.
  intro H.
  assert (H' : In (c, l, r) (map col_eq_to_kb
    (col_eqs (inst_collage P)
     ++ map (fun p : Obj * Ty => Build_col_eq []
               (t_obj (fst p) (snd p)) (t_obj (fst p) (snd p))) js))).
  { destruct js as [|p js].
    - cbn [map]. rewrite app_nil_r. exact H.
    - exact H. }
  apply in_map_iff in H' as [ce [Hce Hin]].
  unfold col_eq_to_kb in Hce. injection Hce as Hc Hl Hr. subst c l r.
  apply in_app_or in Hin as [Hin|Hin].
  - unfold inst_collage in Hin. cbn [col_eqs] in Hin.
    apply in_app_or in Hin as [Hin|Hin].
    + right. left. exists ce. repeat split; auto.
    + right. right. apply in_map_iff in Hin as [eq [<- Hin]].
      exists eq. repeat split; auto.
  - left. apply in_map_iff in Hin as [p [<- _]]. reflexivity.
Qed.

Lemma sh_ce_all_in {A B E : Type} (f : A -> list B + E) (l : list A) :
  forall bs, Spec.eval_coeval_pres.ce_all f l = inl bs ->
  forall b, In b bs -> exists a bs', In a l /\ f a = inl bs' /\ In b bs'.
Proof.
  induction l as [|a l IH]; simpl; intros bs H b Hb.
  - injection H as <-. destruct Hb.
  - destruct (f a) as [bs1|e] eqn:Ef; [|discriminate].
    destruct (Spec.eval_coeval_pres.ce_all f l) as [bs2|e] eqn:Ec;
      [|discriminate].
    injection H as <-. apply in_app_or in Hb as [Hb|Hb].
    + exists a, bs1. auto.
    + destruct (IH bs2 eq_refl b Hb) as [a' [bs' [H1 [H2 H3]]]].
      exists a', bs'. auto.
Qed.

Theorem rdec_sh_m_sound_proof :
  rdec_sh_gen_sound -> rdec_sh_m_part1 -> rdec_sh_m_sch ->
  rdec_sh_m_eqsplit -> rdec_sh_m_talg -> rdec_sh_m_where ->
  rdec_sh_m_fkeq -> rdec_sh_m_atteq -> rdec_sh_m_sound.
Proof.
  intros GS P1 SC SPL TA WH FK AT. unfold rdec_sh_m_sound. intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out; cbv zeta; intros h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18; intros dl hdl; cbv zeta.
  intros js ms Hms.
  pose proof (P1 TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl js ms Hms) as p1.
  pose proof (SC TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl js ms Hms) as sc.
  pose proof (SPL TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as spl.
  pose proof (TA TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl js ms Hms) as ta.
  pose proof (WH TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl js ms Hms) as wh.
  pose proof (FK TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl js ms Hms) as fk.
  pose proof (AT TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl js ms Hms) as at_.
  cbv zeta in p1, sc, spl, ta, wh, fk, at_.
  pose proof GS as G. unfold rdec_sh_gen_sound in G. cbv zeta in G.
  intros c l r Hpv s rho rho' Hs Hvs.
  eapply G; [exact p1 | | exact Hpv | exact Hs | exact Hvs].
  clear c l r Hpv s rho rho' Hs Hvs.
  intros c l r s rho rho' Hin Hcd Hl Hr Hv.
  destruct (sh_kb_eqs_split _ _ _ _ _ Hin)
    as [<- | [[ce [Hce [-> [-> ->]]]] | [eq [Heq [-> [-> ->]]]]]].
  - exact (p1 c l s rho rho' Hcd Hl Hv).
  - exact (sc ce s rho rho' Hce Hcd Hl Hr Hv).
  - destruct (spl eq Heq) as [Ht | [t [j [es [Ht [Hj [Hrow Hes]]]]]]].
    + exact (ta eq Ht s rho rho' Hl Hr).
    + unfold Spec.eval_coeval_pres.ce_row_eqs in Hrow.
      destruct (Spec.eval_coeval_pres.ce_block _ _ _ _ _ _ _ _ _ _ _ _ _)
        as [b|err] eqn:Eb; [|discriminate Hrow].
      destruct (Spec.eval_coeval_pres.ce_all _
                  (fks_from _ _ _ t)) as [fes|err] eqn:Ef;
        [|discriminate Hrow].
      destruct (Spec.eval_coeval_pres.ce_all _
                  (atts_from _ _ _ t)) as [aes|err] eqn:Ea;
        [|discriminate Hrow].
      injection Hrow as <-.
      apply in_app_or in Hes as [Hes|Hes].
      * exact (wh t j b eq Ht Hj Eb Hes s rho rho' Hl Hr).
      * apply in_app_or in Hes as [Hes|Hes].
        -- destruct (sh_ce_all_in _ _ _ Ef eq Hes)
             as [[k t2] [fes' [Hp [Hf Hin']]]].
           exact (fk t j k t2 fes' eq Ht Hj Hp Hf Hin' s rho rho' Hl Hr).
        -- destruct (sh_ce_all_in _ _ _ Ea eq Hes)
             as [[a ty] [aes' [Hp [Ha Hin']]]].
           exact (at_ t j a ty aes' eq Ht Hj Hp Ha Hin' s rho rho' Hl Hr).
Qed.
Print Assumptions rdec_sh_m_sound_proof.

(* ---- inj ---- *)
Theorem rdec_sh_asm_inj :
  rdec_sh_m_sound -> rdec_sh_m_genval -> rdec_step_inj.
Proof.
  intros MS GV. unfold rdec_step_inj. intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out; cbv zeta; intros h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18; intros dl hdl; cbv zeta.
  intros e l r r' gg gg' He Hl Hr Hr' Hg Hg' Hp.
  pose proof (MS TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl []
    (Spec.base_inst_model_sound.ims_col_values
       (Spec.eval_coeval.cv_out_pres out)) (incl_refl _)) as M.
  pose proof (GV TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl) as GVr.
  pose proof (Proofs.rel_delta_eq_eval_cv_gens.rdec_step_gens_proof
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl) as Gs.
  pose proof (Proofs.rel_delta_eq_eval_cv_gensfun.rdec_step_gens_fun_proof
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as Gu.
  cbv zeta in M, GVr, Gs, Gu.
  destruct (Gs e l r He Hl Hr) as [gg0 [Hg0 Hin]].
  rewrite Hg in Hg0. injection Hg0 as <-.
  assert (Hs : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
       Att2_eq_dec) Obj_eq_dec En1_eq_dec
    (Spec.eval_coeval.cv_out_pres out) e (t_gen gg)).
  { eapply Proofs.rel_delta_eq_eval_cv_onto.onto_gen_sort; [exact Gu|exact Hin]. }
  pose (rho := fun x : V =>
    (inr (t_var x) : (Spec.delta_inst.delta_row En1
                      + talg_term V Ty Sym Sk Att2 Obj)%type)).
  destruct (M [] (t_gen gg) (t_gen gg') Hp (inr e) rho rho Hs)
    as [v [v' [E1 [E2 Hsame]]]].
  { intros x s0 H. simpl in H. discriminate H. }
  cbn [rsh_ev] in E1, E2.
  rewrite (GVr e l r gg He Hl Hr Hg) in E1.
  rewrite (GVr e l r' gg' He Hl Hr' Hg') in E2.
  injection E1 as <-. injection E2 as <-.
  simpl in Hsame. destruct Hsame as [_ Heq]. exact Heq.
Qed.
Print Assumptions rdec_sh_asm_inj.

(* ---- fk ---- *)
Theorem rdec_sh_asm_fk :
  rdec_sh_p_fkgen -> rdec_sh_p_genrow -> rdec_sh_m_sound ->
  rdec_sh_m_genval -> rdec_step_fk.
Proof.
  intros FKG GR MS GV. unfold rdec_step_fk. intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out; cbv zeta; intros h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18; intros dl hdl; cbv zeta.
  intros k e e' l r gg Hk Hl Hr Hg.
  pose proof (rdec_sh_asm_onto FKG GR TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl) as On.
  pose proof (MS TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl []
    (Spec.base_inst_model_sound.ims_col_values
       (Spec.eval_coeval.cv_out_pres out)) (incl_refl _)) as M.
  pose proof (GV TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl) as GVr.
  pose proof (Proofs.rel_delta_eq_eval_cv_gens.rdec_step_gens_proof
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl) as Gs.
  pose proof (Proofs.rel_delta_eq_eval_cv_gensfun.rdec_step_gens_fun_proof
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as Gu.
  pose proof (Proofs.rel_delta_eq_eval_cv_presents.rdec_step_presents_proof
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as Pr.
  cbv zeta in On, M, GVr, Gs, Gu, Pr.
  destruct Pr as [_ [HS [Hfks _]]].
  pose proof (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Hk) as Hkin.
  destruct (Hfks k e e' Hkin) as [He He'].
  destruct (Gs e l r He Hl Hr) as [gg0 [Hg0 Hin]].
  rewrite Hg in Hg0. injection Hg0 as <-.
  assert (Hs : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
       Att2_eq_dec) Obj_eq_dec En1_eq_dec
    (Spec.eval_coeval.cv_out_pres out) e' (t_fk k (t_gen gg))).
  { eapply Proofs.rel_delta_eq_eval_cv_onto.onto_fk_sort; [exact HS|exact Hk|].
    eapply Proofs.rel_delta_eq_eval_cv_onto.onto_gen_sort; [exact Gu|exact Hin]. }
  destruct (On e' (t_fk k (t_gen gg)) He' Hs)
    as [l' [r' [gg' [Hl' [Hr' [Hg' Hp]]]]]].
  exists r', l', gg'.
  pose (rho := fun x : V =>
    (inr (t_var x) : (Spec.delta_inst.delta_row En1
                      + talg_term V Ty Sym Sk Att2 Obj)%type)).
  destruct (M [] (t_fk k (t_gen gg)) (t_gen gg') Hp (inr e') rho rho Hs)
    as [v [v' [E1 [E2 Hsame]]]].
  { intros x s0 H. simpl in H. discriminate H. }
  cbn [rsh_ev] in E1, E2.
  rewrite (GVr e l r gg He Hl Hr Hg) in E1.
  rewrite (GVr e' l' r' gg' He' Hl' Hr' Hg') in E2.
  injection E2 as <-.
  destruct (Spec.eval_id_law.eil_fk _ r k) as [r0|] eqn:Ef;
    [|discriminate E1].
  injection E1 as <-.
  simpl in Hsame. destruct Hsame as [_ <-].
  repeat split; assumption.
Qed.
Print Assumptions rdec_sh_asm_fk.

(* ---- talg_eq_bwd (pattern of eval_id_law_c4's c4_back_of) ---- *)
Theorem rdec_sh_asm_talg_eq_bwd :
  rdec_sh_syms -> rdec_sh_lits -> rdec_sh_vals -> rdec_sh_eval_up ->
  rdec_sh_m_sound -> rdec_step_talg_eq_bwd.
Proof.
  intros HS HL HV HEU MS. unfold rdec_step_talg_eq_bwd. intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out; cbv zeta; intros h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18.
  pose proof (rdec_sh_asm_talg_keep HS HL TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as Kp.
  pose proof (HL TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as L. pose proof (HV TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as Vs.
  destruct (Proofs.rel_delta_eq_eval_cv_deltaok.rdec_step_delta_ok_proof
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) as [dl hdl].
  pose proof (MS TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 dl hdl) as M.
  unfold rdec_talg_keep in Kp. unfold rdec_talg_eq_bwd.
  cbv zeta in Kp, L, Vs, M |- *.
  intros u w ty Hu Hw Hp.
  pose (T := Spec.base_mapping.map_dst F).
  pose (GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  pose (KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
    Att2_eq_dec).
  pose (P := Spec.eval_coeval.cv_out_pres out).
  pose (js := Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
    T JA P).
  pose (up := fun u => @Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk1 Att1 En2
    Sk Att2 Obj u).
  set (AV := Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts
       (col_sig (inst_collage (Spec.eval_id_law.eil_talg_pres T JA))))
    [u; w]).
  set (PV := Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts (col_sig (inst_collage P))) [up u; up w]).
  assert (EV : PV = AV) by exact (Vs [u; w]).
  assert (Hs : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.pi_inst.pi_dec_collage P (js ++ PV))) [] (up u)
      = Some (inl ty)).
  { pose proof Proofs.declare_monotone.declare_monotone_th_with_sort_proof as D.
    unfold Spec.declare_monotone.declare_monotone_th_with_sort in D.
    refine (D _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P js js
      [up u] [up u; up w] [] (up u) (inl ty) _ (Kp u ty Hu)).
    intros p Hin. unfold Spec.declare_monotone.dm_declared in *.
    apply in_app_iff in Hin as [Hin|Hin]; apply in_app_iff;
      [left; exact Hin|right].
    unfold Spec.pi_universal.pu_term_values in *.
    apply filter_In in Hin as [Hin Ha]. apply filter_In. split; [|exact Ha].
    cbn [flat_map] in *. rewrite app_nil_r in Hin. apply in_app_iff.
    left. exact Hin. }
  assert (Hincl : incl ((js ++ PV) ++ Spec.base_inst_model_sound.ims_col_values P)
                       (js ++ AV)).
  { intros p Hin. apply in_app_iff in Hin as [Hin|Hin].
    - rewrite <- EV. exact Hin.
    - apply in_app_iff. left. exact (proj2 L p Hin). }
  pose (rho := fun x : V =>
    (inr (t_var x) : (Spec.delta_inst.delta_row En1
                      + talg_term V Ty Sym Sk Att2 Obj)%type)).
  destruct (M (js ++ PV) (js ++ AV) Hincl [] (up u) (up w) Hp (inl ty)
    rho rho Hs) as [a [b [Ea [Eb Sab]]]].
  { intros x s0 H. simpl in H. discriminate H. }
  unfold up in Ea, Eb. cbv beta in Ea, Eb.
  match type of Ea with rsh_ev ?gv ?kv ?fkf ?attf ?rh _ = _ =>
    rewrite (HEU V Ty En1 Sym Fk1 Att1 Sk Att2 Obj En2 _ _ _ Cls java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec _ JA js
      gv kv fkf attf rh u ty (fun y => eq_refl) Hu) in Ea;
    rewrite (HEU V Ty En1 Sym Fk1 Att1 Sk Att2 Obj En2 _ _ _ Cls java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec _ JA js
      gv kv fkf attf rh w ty (fun y => eq_refl) Hw) in Eb
  end.
  injection Ea as <-. injection Eb as <-.
  unfold rsh_same in Sab. cbv beta iota in Sab.
  destruct Sab as [_ [_ Hpv]].
  exact Hpv.
Qed.
Print Assumptions rdec_sh_asm_talg_eq_bwd.
