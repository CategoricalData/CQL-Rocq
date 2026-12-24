(* The hypotheses of Spec.eval_coeval_chain.coeval_chain_equiv at
   string carriers, written with the spec's own calls (eval-coeval-chain). Shared by the met examples.
     - met_hyps: every hypothesis of the statement for given values:
       qok Q1 and qok Q2 (the two ccc_query_ok, run with dmon in every
       block, step limit 200, per-clause dont_validate_unsafe off), and
       met_rest, the other 19 in the statement's order.
     - met_feeds: coeval_chain_equiv applied to met_hyps gives exactly
       the ccc_equiv the kit's equiv_of_parts_f proves. This checks that
       met_hyps is the statement's hypothesis list (it type-checks only
       if every hypothesis lines up), without assuming the statement.
     - met_tac: proves met_hyps on a concrete run by computation. *)
From Stdlib Require Import List String Bool ZArith.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.rel_query Spec.eval_coeval_pres
  Spec.eval_coeval Spec.eval_coeval_chain
  Examples.base_saturate_kit Examples.base_talg_kit Examples.rel_query_kit
  Examples.eval_coeval_pres_kit Examples.eval_coeval_check_kit
  Examples.eval_coeval_kit Examples.eval_coeval_chain_kit.
From CqlCoq Require Spec.base_term_type Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_check
  Spec.eval_query_comp Examples.eval_query_comp_kit Examples.eval_query_check_kit
  Spec.base_schema_check Proofs.base_schema_check Examples.eval_inst_valid_kit
  Examples.eval_coeval_chain_fromkit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* The query check of both queries (ccc_query_ok) is run with the same
   choices in every met example: the monoidal decider dmon in every
   block (proved right, dmon_right''), step limit qf_def = 200 for both
   queries, and every per-clause dont_validate_unsafe off. *)
Definition dq_of : string -> DEC := fun _ => dmon.
Definition qf_def : nat := 200.
Definition fkdv : string -> bool := fun _ => false.

(* ccc_query_ok at the choices above *)
Definition qok (Q : QRY) : Prop :=
  ccc_query_ok Examples.eval_query_check_kit.sjt Examples.eval_query_check_kit.otest
    sd sd sd sd sd sd sd sd sd sd dq_of qf_def fkdv Q.

(* Every hypothesis of the statement but the two ccc_query_ok, in the
   statement's order. *)
Definition met_rest (nm : nat -> string) (dJ : DEC) (jfuel : nat)
    (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat) (red : Z) (req fast : bool)
    (d2 : DECC) (order2 : list nat) (XJ2 XQ2 : RX)
    (Q1 Q2 Q : QRY) (IJ : IP) (JT : TB) (JA : TA) (o2 : OUTC) (Pc : CP) (P1 : CP2) : Prop :=
  q_src Q2 = q_dst Q1 /\
  (forall i j : nat, nm i = nm j -> i = j) /\
  Spec.eval_query_comp.query_comp Examples.eval_query_check_kit.sjt
    Examples.eval_query_check_kit.otest nm "_y_"
    Examples.eval_query_comp_kit.ent_cmp Examples.eval_query_comp_kit.ent_cmp
    Examples.eval_query_comp_kit.ent_cmp Examples.eval_query_comp_kit.hs_trove
    sd sd sd sd sd sd sd sd sd Q1 Q2 = inl Q /\
  ccc_entity_from Q1 /\ ccc_entity_from Q2 /\
  ccc_empty_ts (q_src Q1) /\ ccc_empty_ts (q_dst Q1) /\ ccc_empty_ts (q_dst Q2) /\
  inst_sch IJ = q_dst Q2 /\
  inst_sks IJ = [] /\
  ccc_decider_right sd sd sd sd sd sd sd sd sd dJ /\
  saturate_inst sd sd sd dJ jfuel IJ = run_ok JT /\
  talg_of sd sd sd sd sd sd sd sd sd (inst_sch IJ) (inst_collage IJ) JT = ta_ok JA /\
  ccc_decider_right sd sd sd sd sd GD KD sd sd d2 /\
  Spec.eval_coeval.coeval_tables sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd
    o d2 fuel order2 red req fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 = cv_ok o2 /\
  coeval_pres string string string string string string string string string string string string
    sd sd sd sd sd sd sd sd sd sd (inst_sch IJ) JT JA Q = ce_ok Pc /\
  coeval_pres string string string string string string string string string CG CK string
    sd sd sd sd sd sd sd sd KD sd
    (inst_sch (cv_out_pres o2)) (cv_out_tables o2) (cv_out_talg o2) Q1 = ce_ok P1 /\
  inst_sks Pc = [] /\ inst_sks P1 = [].

(* Every hypothesis of the statement (21): the two query checks and the
   rest. *)
Definition met_hyps (nm : nat -> string) (dJ : DEC) (jfuel : nat)
    (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat) (red : Z) (req fast : bool)
    (d2 : DECC) (order2 : list nat) (XJ2 XQ2 : RX)
    (Q1 Q2 Q : QRY) (IJ : IP) (JT : TB) (JA : TA) (o2 : OUTC) (Pc : CP) (P1 : CP2) : Prop :=
  qok Q1 /\ qok Q2 /\
  met_rest nm dJ jfuel o fuel red req fast d2 order2 XJ2 XQ2 Q1 Q2 Q IJ JT JA o2 Pc P1.

Lemma met_feeds : forall nm dJ jfuel o fuel red req fast d2 order2 XJ2 XQ2 Q1 Q2 Q IJ JT JA o2 Pc P1,
  coeval_chain_equiv ->
  met_hyps nm dJ jfuel o fuel red req fast d2 order2 XJ2 XQ2 Q1 Q2 Q IJ JT JA o2 Pc P1 ->
  ccc_equiv sd sd sd sd sd GD KD GD KD2 sd sd Pc P1.
Proof.
  intros nm dJ jfuel o fuel red req fast d2 order2 XJ2 XQ2 Q1 Q2 Q IJ JT JA o2 Pc P1 H
    (hq1 & hq2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15
     & h16 & h17 & h18 & h19).
  exact (H string string string string string string string
           string string string string string string string string string string string
           string string string string string
           sd sd sd sd sd sd sd
           sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd
           Examples.eval_query_check_kit.sjt Examples.eval_query_check_kit.otest nm "_y_"
           Examples.eval_query_comp_kit.ent_cmp Examples.eval_query_comp_kit.ent_cmp
           Examples.eval_query_comp_kit.ent_cmp Examples.eval_query_comp_kit.hs_trove
           Q1 Q2 Q dq_of dq_of qf_def qf_def fkdv fkdv dJ jfuel IJ JT JA o fuel red req fast d2 order2 XJ2 XQ2 o2 Pc P1
           h1 h2 hq1 hq2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19).
Qed.

(* entity-sorted FROM and the empty typeside, by computation *)
Lemma empty_ts_of (S : SCH) : sch_ts S = ts_empty -> sch_atts S = [] -> ccc_empty_ts S.
Proof. intros; split; assumption. Qed.

Lemma dmonCf_right f : ccc_decider_right sd sd sd sd sd GD KD sd sd (dmonCf f).
Proof. intros n Z q E. exact (dmonC_right f Z q E). Qed.
Lemma dmonC_right' : ccc_decider_right sd sd sd sd sd GD KD sd sd dmonC.
Proof. intros n Z q E. exact (dmonC_right n Z q E). Qed.
Lemma dmon_right'' : ccc_decider_right sd sd sd sd sd sd sd sd sd dmon.
Proof. intros n Z q E. exact (dmon_right' n Z q E). Qed.

(* ccc_query_ok by computation: the schema checks through
   sch_check_correct_proof, the deciders by dmon_right'', the query
   check and the no-nulls clause by the boolean checks of
   eval_inst_valid_kit, the FROM-name clause (one sort per
   name) by Examples.eval_coeval_chain_fromkit.same_sort_ok. *)
Ltac qok_tac :=
  split; [reflexivity|];
  split; [apply (proj1 (Proofs.base_schema_check.sch_check_correct_proof
                          _ _ _ _ _ _ _ _ Examples.eval_query_check_kit.sjt
                          Examples.eval_query_check_kit.otest sd sd sd sd sd sd _));
          vm_compute; reflexivity|];
  split; [apply (proj1 (Proofs.base_schema_check.sch_check_correct_proof
                          _ _ _ _ _ _ _ _ Examples.eval_query_check_kit.sjt
                          Examples.eval_query_check_kit.otest sd sd sd sd sd sd _));
          vm_compute; reflexivity|];
  split; [intros ?e; exact dmon_right''|];
  split; [vm_compute; reflexivity|];
  split; [apply Examples.eval_inst_valid_kit.no_sks_ok; vm_compute; reflexivity|];
  apply Examples.eval_coeval_chain_fromkit.same_sort_ok; vm_compute; reflexivity.

Ltac rest_tac nm_inj d2_right :=
  unfold met_rest;
  split; [reflexivity|];
  split; [exact nm_inj|];
  split; [vm_compute; reflexivity|];
  split; [apply ent_from_b_ok; vm_compute; reflexivity|];
  split; [apply ent_from_b_ok; vm_compute; reflexivity|];
  split; [split; reflexivity|];
  split; [split; reflexivity|];
  split; [split; reflexivity|];
  split; [reflexivity|];
  split; [reflexivity|];
  split; [exact dmon_right''|];
  split; [vm_compute; reflexivity|];
  split; [vm_compute; reflexivity|];
  split; [exact d2_right|];
  split; [vm_compute; reflexivity|];
  split; [vm_compute; reflexivity|];
  split; [vm_compute; reflexivity|];
  split; reflexivity.

Ltac met_tac nm_inj d2_right :=
  unfold met_hyps;
  split; [unfold qok; qok_tac|];
  split; [unfold qok; qok_tac|];
  rest_tac nm_inj d2_right.

Definition is_ok (r : crun) : bool := match r with c_ok _ => true | c_stop _ => false end.
Lemma is_ok_ex r : is_ok r = true -> exists k, r = c_ok k.
Proof. destruct r; cbn; [discriminate|eexists; reflexivity]. Qed.

Definition judge_ok_b (f : nat) (r : crun) : bool :=
  match judge_f f r with v_parts ps _ => all_true ps | _ => false end.

Lemma judge_true f k : judge_ok_b f (c_ok k) = true ->
  ccc_equiv sd sd sd sd sd GD KD GD KD2 sd sd (k_Pc k) (k_P1 k).
Proof.
  unfold judge_ok_b, judge_f.
  destruct (satPc f (k_Pc k)) as [Tc|]; [|discriminate].
  destruct (satP1 f (k_P1 k)) as [T1|]; [|discriminate].
  destruct (find_iso _ Tc T1) as [l|]; [|discriminate].
  apply equiv_of_parts_f.
Qed.

(* The whole check on one run: the run finishes, and for its values
   every hypothesis holds and so does the conclusion. *)
Ltac met_all nm_inj d2_right f :=
  split;
  [apply is_ok_ex; vm_compute; reflexivity
  |let k := fresh "k" in let Hk := fresh "Hk" in
   intros k Hk; vm_compute in Hk; injection Hk as Hk; subst k;
   split; [met_tac nm_inj d2_right|apply (judge_true f); vm_compute; reflexivity]].
