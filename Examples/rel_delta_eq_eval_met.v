(* Examples for piece rel-delta-eq-eval:
   the hypotheses of each proposition can be met, all at once, on one
   input, proved in Coq (not only computed).

   How to read the theorems. Each proposition is a chain of hypotheses
   ending in a conclusion. A theorem
       RDE.<prop> -> exists <the runs>, <the runs finish> /\ <conclusion on the input>
   is proved by specializing <prop> at the input and discharging every
   hypothesis by a proof (checker correctness lemmas of the check rows, decider soundness lemmas, computation). So its proof is
   a proof that all hypotheses hold together on the input, and shows the
   proposition is not vacuous there. For the eval half the conclusion is
   also proved outright on `one` (one_eval_concl_holds, one_finish_holds),
   without the proposition.

   Inputs (Examples.rel_delta_eq_eval_cases / _dups):
     one     S1 = A, n: A -> String;  T1 = X, p;  F1: A -> X, n -> x.p;
             J1 = x1, x2 at X, x1.p = c
     dupall  S, T, F, J each list every declaration twice (dups file),
             S's entities once each (A, B), T's entity X twice
   gen_name / sk_name: "g" / "s" followed by n letters a (one to one,
   disjoint ranges). dY: CQL's prover auto (auto_decider_right_proof).
   Co-eval's decider: the auto decider dautoC. J's decider: the
   congruence decider at fuel 200 (cong_decider_right_proof). *)
From Stdlib Require Import List String Ascii Bool PeanoNat ZArith Permutation.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_decide_auto
  Spec.base_term_type Spec.eval_coeval Spec.pi_coquery
  Proofs.base_decide_sound Proofs.base_decide_auto
  Examples.base_saturate_kit Examples.base_talg_kit Examples.delta_inst_kit
  Examples.pi_inst_kit Examples.eval_coeval_check_kit Examples.eval_coeval_kit
  Examples.rel_query_kit Examples.rel_delta_eq_eval_kit.
From CqlCoq Require Spec.rel_delta_eq_eval Spec.base_schema_check
  Proofs.base_schema_check Spec.base_mapping_check Proofs.base_mapping_check
  Spec.base_instance_check Proofs.base_instance_check Spec.delta_inst
  Spec.eval_inst Spec.eval_id_law Spec.pi_universal Spec.eval_coeval_pres
  Examples.eval_inst_kit Examples.rel_toquery_kit

  Examples.rel_delta_eq_eval_cases Examples.rel_delta_eq_eval_dups.
Import ListNotations.
Open Scope string_scope.

Module RDE := Spec.rel_delta_eq_eval.
Module C := Examples.rel_delta_eq_eval_cases.
Module D := Examples.rel_delta_eq_eval_dups.

Definition jt : list (string * unit) := [].
Definition ot : unit -> string -> obj_verdict := fun _ _ => obj_ok.

(* ---------------- names ---------------- *)
Fixpoint un (n : nat) : string :=
  match n with O => "" | S k => String "a"%char (un k) end.
Definition gn (n : nat) : string := String "g"%char (un n).
Definition sn (n : nat) : string := String "s"%char (un n).

Lemma un_inj : forall n m, un n = un m -> n = m.
Proof.
  induction n as [|n IH]; intros [|m] H; simpl in H;
    try reflexivity; try discriminate H.
  injection H as H. f_equal. exact (IH m H).
Qed.
Lemma gn_inj : forall n m, gn n = gn m -> n = m.
Proof. intros n m H. injection H as H. exact (un_inj n m H). Qed.
Lemma sn_inj : forall n m, sn n = sn m -> n = m.
Proof. intros n m H. injection H as H. exact (un_inj n m H). Qed.
Lemma gn_sn : forall n m, gn n <> sn m.
Proof. intros n m H. discriminate H. Qed.

(* ---------------- the runs ---------------- *)
Definition dYc : DECY := fun fuel Z =>
  auto_decider sd sd sd sd sd cq_unit_eq_dec Spec.base_talg.empty_set_eq_dec
    sd sd fuel (col_to_kb Z).

Definition JT0 (J : IP) : TB :=
  match sat dcong 200 J with run_ok T => T | _ => mk_sat_tables [] [] [] end.
Definition JA0 (J : IP) : TA :=
  match ta_of (inst_sch J) (inst_collage J) (JT0 J) with
  | ta_ok A => A | _ => mk_talg [] [] end.
Definition tcqN (F : MP) :=
  to_coquery string string string string string string string string string string
    sd sd sd sd sd sd sd sd sd sd gn sn dYc 200 F.
Definition XJ : RX := nm "T".
Definition cvrun (F : MP) (J : IP) (Q : QRY) :=
  cvt dv_def dautoC 200 (worder dcong 200 XJ XJ Q J) 0%Z false true
    XJ XJ (map_dst F) (JT0 J) (JA0 J) Q.

Abbreviation COUT := (Spec.eval_coeval.coeval_tables_out string string string string
  string string string string string string).

(* ---------------- the conclusions, as the spec writes them ---------------- *)
Definition ev_concl (F : MP) (JA : TA) (d : DOUT) (o : EOUT) : Prop :=
  Spec.delta_inst.dlo_talg d = JA
  /\ Spec.eval_inst.evo_talg o = JA
  /\ exists f,
       Spec.eval_id_law.eil_iso sd sd (map_src F)
         (RDE.rde_delta_view sd sd sd d)
         (RDE.rde_eval_view sd sd sd sd sd sd sd sd sd sd sd o)
         (fun w1 w2 => w1 = w2) f.

Definition cv_concl (F : MP) (JT : TB) (JA : TA) (out : COUT) : Prop :=
  let S := map_src F in
  let T := map_dst F in
  let GD := Spec.eval_coeval_pres.ce_gen_eq_dec sd sd in
  let KD := Spec.eval_coeval_pres.ce_sk_eq_dec sd sd sd sd in
  let P := Spec.eval_coeval.cv_out_pres out in
  let CT := Spec.eval_coeval.cv_out_tables out in
  exists dl,
    Spec.delta_inst.delta_inst string string string string string string string string
      string string string string sd sd sd sd sd sd sd sd sd sd sd sd F JT JA
    = Spec.delta_inst.dl_ok dl
    /\ Spec.delta_inst.dlo_talg dl = JA
    /\ (exists f,
          Spec.eval_id_law.eil_iso sd sd S
            (RDE.rde_delta_view sd sd sd dl)
            (Spec.eval_id_law.eil_coeval_view sd sd CT)
            (fun w1 w2 =>
               Spec.pi_universal.pu_eq_with jt ot sd sd sd sd sd GD KD sd sd P
                 (Spec.eval_id_law.eil_shared_values jt ot sd T JA P)
                 w2 (RDE.rde_up w1))
            f)
    /\ Spec.eval_id_law.eil_talg_iso jt ot sd sd sd sd sd sd sd sd GD KD sd T JA P
         (fun u => RDE.rde_up u).

(* ---------------- discharging the hypotheses ---------------- *)
Ltac wf_sch S :=
  exact (proj1 (Proofs.base_schema_check.sch_check_correct_proof
           _ _ _ _ _ _ _ _ jt ot sd sd sd sd sd sd S) ltac:(vm_compute; reflexivity)).
Ltac wf_map F :=
  exact (proj1 (Proofs.base_mapping_check.map_check_correct_proof
           string string string string string string string string string string unit
           jt ot "v" sd sd sd sd sd sd sd sd sd sd F) ltac:(vm_compute; reflexivity)).
Ltac wf_inst J :=
  exact (proj1 (Proofs.base_instance_check.inst_check_correct_proof
           _ _ _ _ _ _ _ _ _ _ jt ot sd sd sd sd sd sd sd sd J) ltac:(vm_compute; reflexivity)).

(* the next hypothesis of H, proved by tac *)
Ltac next H tac :=
  lazymatch type of H with ?A -> _ =>
    let h := fresh "h" in assert (h : A) by tac; specialize (H h); clear h end.

Ltac nodup_tac := vm_compute; repeat (apply NoDup_cons; [simpl; intuition discriminate|]); apply NoDup_nil.

(* J's decider is right on the collage saturation builds *)
Ltac dJ_right F J :=
    destruct (sat_en_collage (map_dst F) (inst_collage J)) as [Z|w] eqn:EZ;
    [|exfalso; revert EZ; vm_compute; intro EZ; discriminate EZ];
    destruct (dcong 200 Z) as [qz|w] eqn:Eq;
    [ exists Z, qz; split; [reflexivity|]; split; [exact Eq|];
      exact (cong_decider_right_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd sd sd sd sd
               200 (col_to_kb Z) qz Eq)
    | exfalso; vm_compute in EZ; injection EZ as <-; vm_compute in Eq; discriminate ].

(* rel_delta_coeval_iso applied to (F, J): every hypothesis discharged *)
Ltac cv_apply H F J :=
  intro H;
  destruct (tcqN F) as [Q|w] eqn:EQ;
  [|exfalso; vm_compute in EQ; discriminate EQ];
  destruct (cvrun F J Q) as [out|w] eqn:EC;
  [|exfalso; revert EC; vm_compute in EQ; injection EQ as <-; vm_compute;
    intro EC; discriminate EC];
  exists Q, out; split; [reflexivity|]; split; [exact EC|];
  specialize (H string string string string string string string
              string string string string string string string string string string string string
              sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd
              unit jt ot "v" F J dcong 200 (JT0 J) (JA0 J) gn sn dYc 200 Q
              dv_def dautoC 200 (worder dcong 200 XJ XJ Q J) 0%Z false true
              XJ XJ out);
  cbv zeta in H;
  next H ltac:(wf_sch (map_src F));          (* sch_wf S *)
  next H ltac:(wf_sch (map_dst F));          (* sch_wf T *)
  next H ltac:(reflexivity);                 (* sch_ts S = sch_ts T *)
  next H ltac:(nodup_tac);                   (* NoDup (sch_ens S) *)
  next H ltac:(wf_map F);                    (* map_wf F *)
  next H ltac:(intros e He; vm_compute in He; destruct He);  (* respects eqs: none *)
  next H ltac:(reflexivity);                 (* inst_sch J = T *)
  next H ltac:(wf_inst J);                   (* inst_wf J *)
  next H ltac:(dJ_right F J);                    (* dJ answers right *)
  next H ltac:(vm_compute; reflexivity);     (* saturate = run_ok JT *)
  next H ltac:(vm_compute; reflexivity);     (* talg_of = ta_ok JA *)
  specialize (H gn_inj sn_inj gn_sn);
  next H ltac:(intros Z q Hd;
    exact (auto_decider_right_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd
             cq_unit_eq_dec Spec.base_talg.empty_set_eq_dec sd sd
             200 (col_to_kb Z) q Hd));       (* dY answers right *)
  specialize (H EQ);                         (* to_coquery = cq_ok Q *)
  specialize (H EC);                         (* coeval_tables = cv_ok out *)
  next H ltac:(intros Z q _ Hd;
    exact (auto_decider_right_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd
             (Spec.eval_coeval_pres.ce_gen_eq_dec sd sd)
             (Spec.eval_coeval_pres.ce_sk_eq_dec sd sd sd sd) sd sd
             200 (col_to_kb Z) q Hd));       (* d answers right *)
  exact H.

Theorem one_coeval_met : RDE.rel_delta_coeval_iso ->
  exists Q out, tcqN C.F1 = cq_ok Q /\ cvrun C.F1 C.J1 Q = cv_ok out
    /\ cv_concl C.F1 (JT0 C.J1) (JA0 C.J1) out.
Proof. cv_apply H C.F1 C.J1. Qed.

Theorem dupall_coeval_met : RDE.rel_delta_coeval_iso ->
  exists Q out, tcqN D.Fall = cq_ok Q /\ cvrun D.Fall D.Jall Q = cv_ok out
    /\ cv_concl D.Fall (JT0 D.Jall) (JA0 D.Jall) out.
Proof. cv_apply H D.Fall D.Jall. Qed.

(* ---------------- the eval half on one ---------------- *)
Definition qv : QF := qJ dcong 200 C.J1.

Ltac ev_hyps H F J :=
  next H ltac:(wf_sch (map_src F));
  next H ltac:(wf_sch (map_dst F));
  next H ltac:(wf_map F);
  next H ltac:(reflexivity);
  next H ltac:(wf_inst J);
  next H ltac:(vm_compute; reflexivity);
  next H ltac:(vm_compute; reflexivity).

Theorem one_eval_met : RDE.rel_delta_eval_iso ->
  exists Q d o,
    Examples.rel_toquery_kit.tq "v" C.F1 = inl Q
    /\ dl C.F1 (JT0 C.J1) (JA0 C.J1) = Spec.delta_inst.dl_ok d
    /\ Examples.eval_inst_kit.ev Q (JT0 C.J1) (JA0 C.J1) qv = Spec.eval_inst.ev_ok o
    /\ ev_concl C.F1 (JA0 C.J1) d o.
Proof.
  intro H.
  destruct (Examples.rel_toquery_kit.tq "v" C.F1) as [Q|m] eqn:EQ;
    [|exfalso; vm_compute in EQ; discriminate EQ].
  destruct (dl C.F1 (JT0 C.J1) (JA0 C.J1)) as [d|w] eqn:ED;
    [|exfalso; revert ED; vm_compute; intro ED; discriminate ED].
  destruct (Examples.eval_inst_kit.ev Q (JT0 C.J1) (JA0 C.J1) qv) as [o|w] eqn:EO;
    [|exfalso; revert EO; vm_compute in EQ; injection EQ as <-; vm_compute;
      intro EO; discriminate EO].
  exists Q, d, o. split; [reflexivity|]. split; [reflexivity|]. split; [exact EO|].
  specialize (H string string string string string string string string string
              string string string sd sd sd sd sd sd sd sd sd sd sd sd
              unit jt ot "v" "v" C.F1 C.J1 dcong 200 (JT0 C.J1) (JA0 C.J1) Q qv d o).
  cbv zeta in H.
  ev_hyps H C.F1 C.J1.
  specialize (H EQ ED EO).
  exact H.
Qed.

Theorem one_finish_met : RDE.rel_delta_eval_finish ->
  ((exists d, dl C.F1 (JT0 C.J1) (JA0 C.J1) = Spec.delta_inst.dl_ok d)
   <-> (exists o Q, Examples.rel_toquery_kit.tq "v" C.F1 = inl Q
          /\ Examples.eval_inst_kit.ev Q (JT0 C.J1) (JA0 C.J1) qv = Spec.eval_inst.ev_ok o)).
Proof.
  intro H.
  destruct (Examples.rel_toquery_kit.tq "v" C.F1) as [Q|m] eqn:EQ;
    [|exfalso; vm_compute in EQ; discriminate EQ].
  specialize (H string string string string string string string string string
              string string string sd sd sd sd sd sd sd sd sd sd sd sd
              unit jt ot "v" "v" C.F1 C.J1 dcong 200 (JT0 C.J1) (JA0 C.J1) Q qv).
  cbv zeta in H.
  ev_hyps H C.F1 C.J1.
  specialize (H EQ).
  rewrite H. split.
  - intros [o Ho]. exists o, Q. split; [reflexivity|exact Ho].
  - intros [o [Q' [HQ Ho]]]. injection HQ as <-. exists o. exact Ho.
Qed.

(* The eval conclusion on one, proved outright: the bijection is f_tq
   (delta's row x of A goes to the eval row {v:= x}). *)
Ltac some_pair :=
  match goal with |- exists w1 w2, ?a = Some w1 /\ ?b = Some w2 /\ _ =>
    let r1 := eval vm_compute in a in
    let r2 := eval vm_compute in b in
    match r1 with Some ?x1 => match r2 with Some ?x2 => exists x1, x2 end end end.

Lemma one_runs :
  exists Q d o,
    Examples.rel_toquery_kit.tq "v" C.F1 = inl Q
    /\ dl C.F1 (JT0 C.J1) (JA0 C.J1) = Spec.delta_inst.dl_ok d
    /\ Examples.eval_inst_kit.ev Q (JT0 C.J1) (JA0 C.J1) qv = Spec.eval_inst.ev_ok o
    /\ ev_concl C.F1 (JA0 C.J1) d o.
Proof.
  destruct (Examples.rel_toquery_kit.tq "v" C.F1) as [Q|m] eqn:EQ;
    [|exfalso; vm_compute in EQ; discriminate EQ].
  destruct (dl C.F1 (JT0 C.J1) (JA0 C.J1)) as [d|w] eqn:ED;
    [|exfalso; revert ED; vm_compute; intro ED; discriminate ED].
  destruct (Examples.eval_inst_kit.ev Q (JT0 C.J1) (JA0 C.J1) qv) as [o|w] eqn:EO;
    [|exfalso; revert EO; vm_compute in EQ; injection EQ as <-; vm_compute;
      intro EO; discriminate EO].
  exists Q, d, o. split; [reflexivity|]. split; [reflexivity|]. split; [exact EO|].
  vm_compute in EQ. injection EQ as <-.
  vm_compute in ED. injection ED as <-.
  vm_compute in EO. injection EO as <-.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  exists (f_tq "v").
  split; [|split].
  - intros e He. vm_compute in He. destruct He as [<-|[]].
    some_pair.
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    split.
    + vm_compute. first [apply Permutation_refl | apply perm_swap].
    + intros x y Hx Hy. simpl in Hx, Hy.
      destruct Hx as [<-|[<-|[]]]; destruct Hy as [<-|[<-|[]]];
        intro Hf; first [reflexivity | vm_compute in Hf; discriminate Hf].
  - intros k e e' x l1 Hk. vm_compute in Hk. discriminate Hk.
  - intros a e ty x l1 Ha Hr Hx.
    change (Spec.base_schema.sch_atts (map_src C.F1)) with [("n", ("A", "String"))] in Ha.
    cbv [key_lookup] in Ha.
    match type of Ha with context [if ?c then _ else _] => destruct c as [->|ne] end;
      [|discriminate Ha].
    injection Ha as <- <-.
    vm_compute in Hr. injection Hr as <-.
    simpl in Hx.
    destruct Hx as [<-|[<-|[]]];
      (some_pair; split; [vm_compute; reflexivity|];
       split; [vm_compute; reflexivity|]; reflexivity).
Qed.

Print Assumptions one_coeval_met.
Print Assumptions dupall_coeval_met.
Print Assumptions one_eval_met.
Print Assumptions one_finish_met.
Print Assumptions one_runs.
