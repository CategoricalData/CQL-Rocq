(* Sub-step sbc2_input_stage (Proofs/sigma_by_chase_iface2.v),
   piece sigma-by-chase.  The placed, declared instance's tables
   give a stage with t the identity.

   Route: sbc_hyps gives sch_wf of S and T, map_wf of M, inst_wf of I
   and of Sigma's presentation P (sigma_pres_ok_iff).  From these,
   sigma_by_chase_sub_input_stage_wf proves sch_wf of the one schema C,
   inst_wf of Q = sbc_declare (sbc_place C I) lits, and the shape
   clauses with identity read-back (helpers in _tr, _kb).  The checks
   follow by the check-correctness lemmas; the tables come from the two
   hypotheses sbc2_guarded_presents and sbc2_sat_typed.  No axioms. *)

From Stdlib Require Import List Permutation Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase Spec.base_translate
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_schema_check
  Spec.base_instance_check Spec.base_mapping_check.
From CqlCoq Require Import Proofs.base_mapping_check Proofs.base_instance_check
  Proofs.base_schema_check Proofs.sigma_pres Proofs.sigma_by_chase_step_sig_pres.
From CqlCoq Require Proofs.sigma_by_chase_sub_sig_inst_check
  Proofs.sigma_by_chase_sub_input_stage_wf.
Set Warnings "-register-all".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.

Local Abbreviation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* sbc_input succeeded: the saturation and type algebra it ran. *)
Lemma sbis_unfold {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (En_eq_dec : EqDec En)
    (Sym_eq_dec : EqDec Sym) (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (o : diverge_opts)
    (d : decider V Ty En Sym Fk Att Gen Sk Obj
           (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) I0 :
  sbc_input V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec o d fuel P = inl I0 ->
  exists T A,
    saturate_inst_guarded En_eq_dec Fk_eq_dec Gen_eq_dec o d fuel P
      = gr_run (run_ok T) /\
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch P) (inst_collage P) T = ta_ok A /\
    I0 = mk_ch_inst P T A (ask (d fuel (inst_collage P))).
Proof.
  unfold sbc_input.
  destruct (saturate_inst_guarded En_eq_dec Fk_eq_dec Gen_eq_dec o d fuel P)
    as [fk | [T | w]] eqn:Hs; try discriminate.
  destruct (talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch P) (inst_collage P) T)
    as [A | w] eqn:Ht; try discriminate.
  intro H. injection H as <-.
  exists T, A. repeat split; first [reflexivity | exact Ht | exact Hs].
Qed.

(* ------------------------------------------------------------------ *)
(* The three obligations.                                               *)
(* ------------------------------------------------------------------ *)

(* What sbc_hyps gives: the well-formedness facts the wf file uses. *)
Lemma sbis_ctx {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (x : V) (o_s : diverge_opts)
    (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
    (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
    (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
             (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuel_s : nat)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) :
  sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
  let P := sgt_out_pres out in
  Spec.base_schema_check.sch_wf java_tys obj_test (map_src M) /\
  Spec.base_schema_check.sch_wf java_tys obj_test (map_dst M) /\
  Spec.base_mapping_check.map_wf java_tys obj_test x M /\
  sch_ts (map_src M) = sch_ts (map_dst M) /\
  inst_sch I = map_src M /\
  Spec.base_instance_check.inst_wf java_tys obj_test I /\
  Spec.base_instance_check.inst_wf java_tys obj_test P /\
  inst_sch P = map_dst M /\
  inst_sks P = inst_sks I /\
  Forall2
    (fun (p : Gen * En1) (p' : Gen * En2) =>
       fst p' = fst p /\ map_en_img En1_eq_dec M (snd p) = Some (snd p'))
    (inst_gens I) (inst_gens P) /\
  Forall2
    (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
         (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
       map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q) = tr_ok (ieq_lhs q') /\
       map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q) = tr_ok (ieq_rhs q'))
    (inst_eqs I) (inst_eqs P).
Proof.
  intro Hh. cbv zeta.
  unfold Proofs.sigma_by_chase_iface.sbc_hyps in Hh. cbv zeta in Hh.
  destruct Hh as (_ & _ & _ & _ & _ & HIsrc & Hts & Hsc & Htc & Hic & Hmc & Hst).
  assert (Hwf : Spec.base_mapping_check.map_wf java_tys obj_test x M).
  { exact (proj1 (map_check_correct_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Obj Cls java_tys obj_test x V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M) Hmc). }
  assert (Hiwf : Spec.base_instance_check.inst_wf java_tys obj_test I).
  { exact (proj1 (inst_check_correct_proof V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec I) Hic). }
  assert (Hsp : sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
                  = sp_ok (sgt_out_pres out)).
  { exact (proj1 (sbc_step_sig_pres_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o_s d_s
      fuel_s M I out Hst)). }
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
              (sgt_out_pres out)) Hsp) as (HJ & Hsk & HG & HE).
  refine (conj _ (conj _ (conj Hwf (conj Hts (conj HIsrc (conj Hiwf
    (conj _ (conj HJ (conj Hsk (conj HG HE)))))))))).
  - exact (proj1 (sch_check_correct_proof V Ty En1 Sym Fk1 Att1 Obj Cls java_tys
      obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (map_src M)) Hsc).
  - exact (proj1 (sch_check_correct_proof V Ty En2 Sym Fk2 Att2 Obj Cls java_tys
      obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (map_dst M)) Htc).
  - exact (Proofs.sigma_by_chase_sub_sig_inst_check.inst_wf_J V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
      java_tys obj_test x M I (sgt_out_pres out) Hwf HIsrc HJ Hts
      (proj1 Hiwf) HG Hsk HE Hiwf).
Qed.

(* sbis_sch_ok: the one schema passes the schema check. *)
Lemma sbis_sch_ok :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (x : V) (o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj),
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    sbc_schema En1_eq_dec M = inl C ->
    Spec.base_schema_check.sch_check java_tys obj_test V_eq_dec Ty_eq_dec
      (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) C
      = Spec.base_schema_check.sch_ok.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o_s d_in d_co
    d_po d_s fuel_s M I out C Hh HC.
  destruct (sbis_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out Hh)
    as (HSwf & HTwf & Hwf & Hts & _).
  apply (proj2 (sch_check_correct_proof V Ty (En1 + En2)%type Sym
    (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
    (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
    (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) C)).
  eapply Proofs.sigma_by_chase_sub_input_stage_wf.sbiw_sch_wf; eassumption.
Qed.

(* sbis_inst_ok: the placed, declared instance passes the instance check. *)
Lemma sbis_inst_ok :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (x : V) (o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)),
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    sbc_schema En1_eq_dec M = inl C ->
    sbc_eds (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
      V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0 ->
    Spec.base_instance_check.inst_check java_tys obj_test V_eq_dec Ty_eq_dec
      (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) Gen_eq_dec Sk_eq_dec
      (sbc_declare (sbc_place C I)
         (sbc_rule_lits (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0)))
      = Spec.base_instance_check.inst_ok.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o_s d_in d_co
    d_po d_s fuel_s M I out C eds0 Hh HC Heds.
  destruct (sbis_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out Hh)
    as (HSwf & HTwf & Hwf & Hts & HIsrc & Hiwf & HPwf & HJ & Hsk & HG & HE).
  apply (proj2 (inst_check_correct_proof V Ty (En1 + En2)%type Sym
    (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type Gen Sk Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
    (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
    (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) Gen_eq_dec Sk_eq_dec _)).
  eapply Proofs.sigma_by_chase_sub_input_stage_wf.sbiw_inst_wf; eassumption.
Qed.

(* sbis_shape: the shape clauses, with identity read-back witnesses. *)
Lemma sbis_shape :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (x : V) (o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)),
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    sbc_schema En1_eq_dec M = inl C ->
    sbc_eds (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
      V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0 ->
    let Q := sbc_declare (sbc_place C I)
         (sbc_rule_lits (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0)) in
    sbc2_shape java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Gen_eq_dec Sk_eq_dec M I (sgt_out_pres out) C
      (fun g => Some (t_gen g)) (fun s => Some (t_sk s))
      Q (Spec.base_transform_id_comp.tf_id Q).
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o_s d_in d_co
    d_po d_s fuel_s M I out C eds0 Hh HC Heds. cbv zeta.
  destruct (sbis_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out Hh)
    as (HSwf & HTwf & Hwf & Hts & HIsrc & Hiwf & HPwf & HJ & Hsk & HG & HE).
  eapply Proofs.sigma_by_chase_sub_input_stage_wf.sbiw_shape; eassumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The sub-step.                                                        *)
(* ------------------------------------------------------------------ *)

Theorem sbc2_input_stage_proof :
  sbc2_guarded_presents -> sbc2_sat_typed -> sbc2_input_stage.
Proof.
  intros Hgp Hst.
  unfold sbc2_input_stage.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co
    d_po d_s fuel rfuel n fuel_s M I out C eds0 I0.
  intros Hh HC Heds Hin.
  pose proof (sbis_sch_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out C Hh HC) as Hsch.
  pose proof (sbis_inst_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out C eds0 Hh HC Heds)
    as Hinst.
  pose proof (sbis_shape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out C eds0 Hh HC Heds)
    as Hshape.
  cbv zeta in Hshape.
  destruct (sbis_unfold _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hin) as (T & A & Hs & Hta & ->).
  set (Q := sbc_declare (sbc_place C I)
         (sbc_rule_lits (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0))) in *.
  assert (Hdr : sbc_decider_right V_eq_dec Ty_eq_dec
    (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
    (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
    (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) Gen_eq_dec Sk_eq_dec Obj_eq_dec
    d_in) by exact (proj1 Hh).
  assert (Hsch' : inst_sch Q = C) by reflexivity.
  assert (Hpres := Hgp V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type
    Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
    (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) o d_in fuel Q T Hsch Hinst Hdr Hs).
  assert (Htyp := Hst V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type
    Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
    (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) o d_in fuel Q T
    (inst_collage Q) Hsch Hinst (or_introl eq_refl) Hs).
  exists (fun g => Some (t_gen g)), (fun s => Some (t_sk s)).
  refine (conj Hh (conj HC (conj Heds (conj Hshape (conj _ _))))).
  - cbn [chi_pres chi_tables chi_talg].
    refine (conj Hsch (conj Hinst (conj Hpres (conj Htyp (conj Hta
      (or_introl eq_refl)))))).
  - split.
    + exists fuel, d_in. split; [exact Hdr | reflexivity].
    + intros o' ty Hp. cbn [chi_pres]. subst Q.
      cbn [inst_eqs sbc_declare]. apply in_or_app. right.
      apply in_map_iff. exists (o', ty). split; [reflexivity | exact Hp].
Qed.

Print Assumptions sbc2_input_stage_proof.
