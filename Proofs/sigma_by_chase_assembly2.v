(* Assembly for interface round 2 of Spec.sigma_by_chase.sigma_by_chase_iso
: each of the five over-size steps of
   Proofs/sigma_by_chase_iface.v follows from its sub-steps in
   Proofs/sigma_by_chase_iface2.v.*)

From Stdlib Require Import List Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.

(* sbc_step_sig_vals: Sigma's tables are saturated for P, and Sigma's
   view is the full view of its tables. *)
Theorem sbc2_sig_vals_of :
  sbc2_sig_saturated -> sbc2_talg_sound -> sbc2_talg_complete ->
  sbc_step_sig_vals.
Proof.
  intros HS Hsd Hcp.
  unfold sbc_step_sig_vals.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out Hh.
  pose proof (HS V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out Hh) as Hsat.
  unfold sbc_vvals.
  intros t u t' u' Ht Hu.
  split.
  - intro Hl.
    exact (Hsd V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out) (sgt_out_tables out)
      (sgt_out_talg out) (sigma_collage (sgt_out_pres out)) Hsat
      t u t' u' Ht Hu Hl).
  - intro Hr.
    exact (Hcp V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out) (sgt_out_tables out)
      (sgt_out_talg out) (sigma_collage (sgt_out_pres out)) Hsat
      t u t' u' Ht Hu Hr).
Qed.

(* A stage with no triggers is finished, and its four reading clauses
   hold; generic in the generator and null types G S of the stage. *)
Lemma sbc2_finish :
  sbc2_rules_of_no_triggers ->
  sbc2_read_r1 -> sbc2_read_r2 -> sbc2_read_r3 -> sbc2_read_r4 ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (G_eq_dec : forall x y : G, {x = y} + {x <> y})
         (S_eq_dec : forall x y : S, {x = y} + {x <> y})
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : Spec.base_schema.schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (Spec.rel_sigma_eds.ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : Spec.base_transform.transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj),
    sbc2_stage_pre java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s
      M I out C eds0 igb isb J t ->
    ch_triggers V_eq_dec Ty_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec)
      Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
      G_eq_dec S_eq_dec Obj_eq_dec None rfuel
      (Build_constraints C (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0))
      J = inl [] ->
    sbc2_stage_ok java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s
      M I out C eds0 igb isb J t /\
    sbc2_reads java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec M I out igb isb J t.
Proof.
  intros Hnt H1 H2 H3 H4.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hpre Htr.
  assert (Hok : sbc2_stage_ok java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po
                  d_s fuel_s M I out C eds0 igb isb J t).
  { split; [exact Hpre |].
    exact (Hnt V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hpre Htr). }
  split; [exact Hok |].
  unfold sbc2_reads; cbv zeta.
  split; [exact (H1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hok) |].
  split; [exact (H2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hok) |].
  split; [exact (H3 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hok) |].
  exact (H4 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hok).
Qed.

Theorem sbc2_in_rows_of :
  sbc2_stage_in -> sbc2_rules_of_no_triggers ->
  sbc2_read_r1 -> sbc2_read_r2 -> sbc2_read_r3 -> sbc2_read_r4 ->
  sbc2_stage_rows -> sbc_step_in_rows.
Proof.
  intros Hin Hnt H1 H2 H3 H4 HR.
  unfold sbc_step_in_rows.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out.
  cbv zeta.
  intros Hh J t Hrun.
  destruct (Hin V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out Hh
    J t Hrun) as (C & eds0 & igb & isb & Hpre & Htr).
  pose (G := Gen). pose (S := Sk).
  pose (G_eq_dec := Gen_eq_dec). pose (S_eq_dec := Sk_eq_dec).
  destruct (sbc2_finish Hnt H1 H2 H3 H4 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hpre Htr) as [Hok Hrd].
  exact (HR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hok Hrd).
Qed.

Theorem sbc2_in_vals_of :
  sbc2_stage_in -> sbc2_rules_of_no_triggers ->
  sbc2_read_r1 -> sbc2_read_r2 -> sbc2_read_r3 -> sbc2_read_r4 ->
  sbc2_stage_vals -> sbc_step_in_vals.
Proof.
  intros Hin Hnt H1 H2 H3 H4 HV.
  unfold sbc_step_in_vals.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out.
  cbv zeta.
  intros Hh J t Hrun.
  destruct (Hin V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out Hh
    J t Hrun) as (C & eds0 & igb & isb & Hpre & Htr).
  pose (G := Gen). pose (S := Sk).
  pose (G_eq_dec := Gen_eq_dec). pose (S_eq_dec := Sk_eq_dec).
  destruct (sbc2_finish Hnt H1 H2 H3 H4 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hpre Htr) as [Hok Hrd].
  exact (HV V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hok Hrd).
Qed.

Theorem sbc2_done_rows_of :
  sbc2_stage_done -> sbc2_rules_of_no_triggers ->
  sbc2_read_r1 -> sbc2_read_r2 -> sbc2_read_r3 -> sbc2_read_r4 ->
  sbc2_stage_rows -> sbc_step_done_rows.
Proof.
  intros Hdn Hnt H1 H2 H3 H4 HR.
  unfold sbc_step_done_rows.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out.
  cbv zeta.
  intros Hh r J t Hrun.
  destruct (Hdn V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out Hh
    r J t Hrun) as (C & eds0 & igb & isb & Hpre & Htr).
  pose (G := ch_g Gen V). pose (S := ch_s Sk V).
  pose (G_eq_dec := ch_g_eq_dec Gen_eq_dec V_eq_dec).
  pose (S_eq_dec := ch_s_eq_dec Sk_eq_dec V_eq_dec).
  destruct (sbc2_finish Hnt H1 H2 H3 H4 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hpre Htr) as [Hok Hrd].
  exact (HR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hok Hrd).
Qed.

Theorem sbc2_done_vals_of :
  sbc2_stage_done -> sbc2_rules_of_no_triggers ->
  sbc2_read_r1 -> sbc2_read_r2 -> sbc2_read_r3 -> sbc2_read_r4 ->
  sbc2_stage_vals -> sbc_step_done_vals.
Proof.
  intros Hdn Hnt H1 H2 H3 H4 HV.
  unfold sbc_step_done_vals.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out.
  cbv zeta.
  intros Hh r J t Hrun.
  destruct (Hdn V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out Hh
    r J t Hrun) as (C & eds0 & igb & isb & Hpre & Htr).
  pose (G := ch_g Gen V). pose (S := ch_s Sk V).
  pose (G_eq_dec := ch_g_eq_dec Gen_eq_dec V_eq_dec).
  pose (S_eq_dec := ch_s_eq_dec Sk_eq_dec V_eq_dec).
  destruct (sbc2_finish Hnt H1 H2 H3 H4 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hpre Htr) as [Hok Hrd].
  exact (HV V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hok Hrd).
Qed.

(* The five over-size steps from the sub-steps, together. *)
Theorem sbc2_assembly :
  sbc2_sig_saturated -> sbc2_talg_sound -> sbc2_talg_complete ->
  sbc2_stage_in -> sbc2_stage_done -> sbc2_rules_of_no_triggers ->
  sbc2_read_r1 -> sbc2_read_r2 -> sbc2_read_r3 -> sbc2_read_r4 ->
  sbc2_stage_rows -> sbc2_stage_vals ->
  sbc_step_sig_vals /\ sbc_step_in_rows /\ sbc_step_in_vals /\
  sbc_step_done_rows /\ sbc_step_done_vals.
Proof.
  intros HS Hsd Hcp Hin Hdn Hnt H1 H2 H3 H4 HR HV.
  split; [exact (sbc2_sig_vals_of HS Hsd Hcp) |].
  split; [exact (sbc2_in_rows_of Hin Hnt H1 H2 H3 H4 HR) |].
  split; [exact (sbc2_in_vals_of Hin Hnt H1 H2 H3 H4 HV) |].
  split; [exact (sbc2_done_rows_of Hdn Hnt H1 H2 H3 H4 HR) |].
  exact (sbc2_done_vals_of Hdn Hnt H1 H2 H3 H4 HV).
Qed.

Print Assumptions sbc2_assembly.
