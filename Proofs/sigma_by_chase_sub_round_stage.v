(* sbc2_round_stage (piece sigma-by-chase).
   sbc2_round_stage is not proved here. What is proved: the reduction srs_reduce,
     srs_round_rest -> Proofs.sigma_by_chase_iface2.sbc2_round_stage,
   where srs_round_rest has the same binders and hypotheses as
   sbc2_round_stage and asks only for the four parts of the new stage
   that are not mechanical: the pushout presentation passes inst_check,
   its tables are typed, it declares the rules' literals (sbc2_declared, part of sbc2_stage_pre), and the shape clauses hold for
   some igb', isb'.
   Everything else of the new stage (the hypotheses, the schema, the
   rules, sch_check, sat_presents, talg_of, the collage, the decider) is
   discharged below from the round's own computation. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_saturate_correct Spec.base_instance_check
  Spec.base_schema_check Proofs.rel_colimit
  Proofs.sigma_by_chase_sub_guarded_presents.

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

Ltac srs_dm H :=
  repeat (match type of H with
          | context [match ?x with _ => _ end] =>
              let E := fresh "E" in destruct x eqn:E
          end; try discriminate H).

(* ------------------------------------------------------------------ *)
(* A. A finished round is a pushout colimit, read as an instance.      *)
(* ------------------------------------------------------------------ *)

Section Round.
  Context {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (En_eq_dec : EqDec En)
    (Sym_eq_dec : EqDec Sym) (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V).

  Lemma srs_round_out o d_co d_po fuel (C : constraints V Ty En Sym Fk Att Obj)
      (I : ch_inst V Ty En Sym Fk Att G S Obj) ts J' u :
    ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec inj_g inj_s o d_co
      d_po fuel C I ts = inl (J', u) ->
    exists D op,
      colimit ch_node_eq_dec ch_edge_eq_dec
        (ch_gen_eq_dec Gen_eq_dec V_eq_dec) (ch_sk_eq_dec Sk_eq_dec V_eq_dec)
        V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Obj_eq_dec o d_po fuel (cs_schema C) D = cl_ok op /\
      J' = mk_ch_inst (cl_out_pres op) (cl_out_tables op) (cl_out_talg op)
             (ask (d_po fuel (inst_collage (cl_out_pres op)))).
  Proof.
    intros H. unfold ch_round in H. cbv zeta in H. srs_dm H.
    injection H as <- _.
    do 2 eexists. split; [eassumption | reflexivity].
  Qed.
End Round.

(* ------------------------------------------------------------------ *)
(* B. What is left of sbc2_round_stage.                                 *)
(* ------------------------------------------------------------------ *)

(* The binders and hypotheses of sbc2_round_stage; the conclusion keeps
   only the four parts of the new stage proved nowhere yet. *)
Definition srs_round_rest : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    let cs := Build_constraints C (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) in
    (forall a b, inj_g a = inj_g b -> a = b) ->
    (forall a b, inj_s a = inj_s b -> a = b) ->
    sbc2_stage_pre java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
      C eds0 igb isb J t ->
    ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      G_eq_dec S_eq_dec Obj_eq_dec None rfuel cs J = inl ts ->
    ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec inj_g inj_s o d_co d_po
      fuel cs J ts = inl (J', u) ->
    ch_compose Gen_eq_dec Sk_eq_dec G_eq_dec S_eq_dec t u = inl t' ->
    Spec.base_instance_check.inst_check java_tys obj_test V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
      (chi_pres J') = Spec.base_instance_check.inst_ok /\
    sbc2_typed Fk_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec)
      (chi_pres J') (chi_tables J') /\
    sbc2_declared En1_eq_dec x M eds0 J' /\
    exists igb' isb',
      sbc2_shape java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec)
        (ch_s_eq_dec Sk_eq_dec V_eq_dec) M I (sgt_out_pres out) C igb' isb'
        (chi_pres J') t'.

Theorem srs_reduce :
  srs_round_rest -> Proofs.sigma_by_chase_iface2.sbc2_round_stage.
Proof.
  intros HR. unfold sbc2_round_stage.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t'.
  cbv zeta. intros Hig His Hst Htr Hr Hc.
  destruct (HR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec
    S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb
    isb J t inj_g inj_s ts J' u t' Hig His Hst Htr Hr Hc)
    as (Hic & Hty & Hdecl & igb' & isb' & Hsh).
  exists igb', isb'.
  destruct Hst as (Hh & Hsch & Heds & Hsh0 & Hsat & _).
  destruct (srs_round_out _ _ _ _ _ _ _ _ _ _ _ inj_g inj_s _ _ _ _ _ _ _ _ _ Hr)
    as (D & op & Hop & ->).
  apply Proofs.rel_colimit.colimit_ok_iff_proof in Hop as (Hp & Hsat' & Hta).
  pose proof (Proofs.rel_colimit.colim_pres_sch_proof _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ Hp) as Hpsch.
  cbn [cs_schema] in Hpsch.
  cbn [chi_pres chi_tables chi_talg chi_q] in *.
  assert (HsC : Spec.base_schema_check.sch_check java_tys obj_test V_eq_dec
      Ty_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) C
      = Spec.base_schema_check.sch_ok).
  { destruct Hsat as (Hsc & _). destruct Hsh0 as (HQ & _).
    rewrite HQ in Hsc. exact Hsc. }
  assert (Hpo : sbc_decider_right V_eq_dec Ty_eq_dec
      (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
      (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
      Obj_eq_dec d_po).
  { destruct Hh as (_ & _ & Hd & _). exact Hd. }
  split; [exact Hh|]. split; [exact Hsch|]. split; [exact Heds|].
  split; [exact Hsh|]. split.
  - unfold sbc2_saturated. cbn [chi_pres chi_tables chi_talg].
    split; [(exact (eq_trans (f_equal (fun Sc => Spec.base_schema_check.sch_check _ _ _ _ _ _ _ _ Sc) Hpsch) HsC))|]. split; [exact Hic|].
    split.
    + refine (Proofs.sigma_by_chase_sub_guarded_presents.sbc2_guarded_presents_proof
        _ _ _ _ _ _ _ _ _ _ java_tys obj_test _ _ _ _ _ _ _ _ _ o d_po fuel
        _ _ _ _ Hpo Hsat').
      * (exact (eq_trans (f_equal (fun Sc => Spec.base_schema_check.sch_check _ _ _ _ _ _ _ _ Sc) Hpsch) HsC)).
      * exact Hic.
    + split; [exact Hty|]. split; [exact Hta|]. left. reflexivity.
  - split; [exists fuel, d_po; split; [exact Hpo | reflexivity]|].
    exact Hdecl.
Qed.

Print Assumptions srs_reduce.
