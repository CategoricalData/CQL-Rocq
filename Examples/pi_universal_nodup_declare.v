(* pi-universal-nodup: the declare input.

   This input refutes a statement that reads I's judgments as
   pi_universal.v's pu_sortI / pu_eqI. Spec.pi_universal_nodup reads
   them as pic_sort / pic_eq of Spec.pi_inst_complete. This file holds:
     - pu_declare_false: ~ Spec.pi_universal.pi_universal (which reads
       pu_eqI). It is proved by the pu_eqI-reading lemmas f1_valid,
       no_h_for_f1 and claim4_fails.
     - every hypothesis of
       Spec.pi_universal_nodup.pi_universal_nodup holds at these values
       (all_hypotheses). Its whole bijection, pun_bijection, holds here
       (bijection_new). In particular the case that refutes
       pi_universal goes through: f1 is pun_flat_valid_tf (f1_valid_new), h1 is
       pun_hom_valid (h1_valid_new), and flat h1 is pun_flat_same_tf to
       f1 (f1_reached_new), via js = [o'] and c = d.

   Input (that of Examples/pi_inst_complete_declare.v, reused by
   import). Typeside: types ty, ty'; ty' is external (class C; the class
   test accepts only o'; the listing is [o']). Symbols d c: ty and
   f: ty' -> ty. Equations in context y: ty': c = d, f(y) = c.
   S = {s}. T = {t; b: t -> ty; forall x:t. b(x) = f(o')}.
   M: s |-> t. I = {e: s}. The deciders of the Pi run are dIq and dYq
   (proved right there). Pi_M(I) = o0: one row at t, where b of that
   row = d, and po_declared o0 = [].

   J = {x: t} (no nulls, no equations). Its decider dJ never decides
   anything (d_undecided on every question). That answers rightly
   trivially (dJ_right), and saturating J asks it nothing that matters.

   Delta_M(J) = D1: one generator (s,0), one labelled null ?0.b of type
   ty, and one equation ?0.b = f(o').
   f1: D1 -> I sends (s,0) to e and ?0.b to c. *)
From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_term Spec.base_instance Spec.base_mapping Spec.base_saturate
  Spec.pi_inst Spec.delta_inst Spec.pi_universal Examples.base_saturate_kit Examples.base_talg_kit
  Examples.delta_inst_kit Examples.pi_inst_kit Examples.pi_universal_kit
  Examples.pi_inst_complete_declare Spec.base_transform Spec.base_decide Spec.base_collage
  Spec.base_term_type Spec.base_talg Spec.base_decide_sound.
From CqlCoq Require Spec.pi_universal_nodup Spec.base_schema Proofs.base_instance_check Spec.base_transform_check.
Import ListNotations.
Open Scope string_scope.
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* J, its decider, its tables, Delta_M(J).                             *)
(* ------------------------------------------------------------------ *)
Definition J : IP := mk_inst Tsch [("x", "t")] [] [].

Definition dJ : DEC := fun _ _ => built_ok (fun _ _ _ => d_undecided (dr_cannot "never decides")).

Lemma dJ_right : pu_decider_right java otest sd sd sd sd sd sd sd sd sd dJ.
Proof.
  intros fuel Z q js Hb _. unfold dJ in Hb. injection Hb as <-.
  intros c l r _. split; intro E; discriminate E.
Qed.

Definition satJ := saturate_inst sd sd sd dJ 50 J.
Compute satJ.
Ltac get_JT := let v := eval vm_compute in satJ in
  match v with run_ok ?a => exact a end.
Definition JT : TB := ltac:(get_JT).

Definition taJ := Spec.base_talg.talg_of sd sd sd sd sd sd sd sd sd (map_dst Mst) (inst_collage J) JT.
Ltac get_JA := let v := eval vm_compute in taJ in
  match v with ta_ok ?a => exact a end.
Definition JA : TA := ltac:(get_JA).

Definition dlJ := Spec.delta_inst.delta_inst string string string string string string string string
  string string string string sd sd sd sd sd sd sd sd sd sd sd sd Mst JT JA.
Ltac get_DJ := let v := eval vm_compute in dlJ in
  match v with dl_ok ?a => exact a end.
Definition DJ : DOUT := ltac:(get_DJ).
Definition D1 := dlo_pres DJ.

(* What Delta_M(J) is: one generator (s,0), one labelled null ?0.b of
   type ty, one equation ?0.b = f(o'). *)
Compute (inst_gens D1, inst_sks D1, map (fun e => (dshow' (ieq_lhs e), dshow' (ieq_rhs e))) (inst_eqs D1)).

Lemma settingJ :
  pu_setting_J java otest sd sd sd sd sd sd sd sd sd sd sd sd Mst dJ 50 J JT JA DJ.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - reflexivity.
  - apply (proj1 (Proofs.base_instance_check.inst_check_correct_proof string string string string string string string string string string java otest sd sd sd sd sd sd sd sd _)); vm_compute; reflexivity.
  - exact dJ_right.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
Qed.

Lemma nodup_src : NoDup (Spec.base_schema.sch_ens (map_src Mst)).
Proof. vm_compute. constructor; [intros []|constructor]. Qed.
Lemma nodup_dst : NoDup (Spec.base_schema.sch_ens (map_dst Mst)).
Proof. vm_compute. constructor; [intros []|constructor]. Qed.

(* ------------------------------------------------------------------ *)
(* f1: Delta_M(J) -> I, ?0.b |-> c, is valid.                         *)
(* ------------------------------------------------------------------ *)
Definition f1 : TFD := {| tf_src := D1; tf_dst := Ie;
  tf_gens := [(("s", 0), gen "e")]; tf_sks := [(inr (0, "b"), con "c")] |}.
Abbreviation VAL := (pu_flat_valid_tf java otest sd sd sd sd sd sd sd sd sd sd sd Ie o0 D1).
Abbreviation SAME := (pu_flat_same_tf java otest sd sd sd sd sd sd sd sd sd sd sd Ie o0 D1).
Abbreviation VALH := (pu_hom_valid java otest sd sd sd sd sd sd sd sd sd sd sd sd sd sd Ie o0 J).
Abbreviation FLAT := (pu_flat sd sd sd sd sd sd Ie o0 JT D1).

Lemma f1_valid : VAL f1.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [|split].
  - intros g en Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (gen "e"). split; vm_compute; reflexivity.
  - intros s ty Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (con "c"). split; vm_compute; reflexivity.
  - intros e He. vm_compute in He. destruct He as [<-|[]]. exists (con "c"), ifo.
    split; [split; vm_compute; reflexivity|].
    unfold pu_eqI, pu_eq_with, pu_th_with. rewrite o0_declared.
    replace (pu_term_values java otest sd _ [con "c"; ifo]) with [p0] by (vm_compute; reflexivity).
    change (provI [p0] [] (con "c") ifo). unfold provI. apply pv_symm.
    exact (proj1 (I_steps [p0] (Forall_cons _ eq_refl (Forall_nil _)) (fun E => nil_cons (eq_sym E)))).
Qed.

(* ------------------------------------------------------------------ *)
(* Every valid h: J -> Pi_M(I) sends x to (t,0), and its flat sends    *)
(* ?0.b to d.                                                          *)
(* ------------------------------------------------------------------ *)
Lemma valid_h_x (h : PH) : VALH h -> key_lookup sd "x" (ph_gens h) = Some ("t", 0).
Proof.
  intros [Hg _].
  assert (Hm : maps_to (inst_gens J) "x" "t")
    by (exists [], []; split; [reflexivity | intros v []]).
  destruct (Hg _ _ Hm) as (j & alpha & Hk & Hr).
  rewrite Hk. unfold pu_row in Hr. vm_compute in Hr.
  destruct j as [|j]; [reflexivity|]. destruct j; discriminate Hr.
Qed.

Definition h1 : PH := mk_ph [("x", ("t", 0))] [].

Lemma flat_only_x (h : PH) : key_lookup sd "x" (ph_gens h) = Some ("t", 0) ->
  FLAT h = FLAT h1.
Proof.
  destruct h as [hg hs]. cbn [ph_gens]. intro Hx.
  unfold pu_flat, pu_map, pu_bind, pu_flat_gen, pu_flat_sk, pu_eval_row.
  replace (inst_gens D1) with [(("s", 0), "s")] by (vm_compute; reflexivity).
  replace (inst_sks D1) with [((inr (0, "b") : TGEN), "ty")] by (vm_compute; reflexivity).
  cbn [snd fst pu_map pu_bind].
  replace (sat_repr JT 0) with (Some (gen "x")) by (vm_compute; reflexivity).
  assert (E : pu_eval sd sd sd sd sd o0 {| ph_gens := hg; ph_sks := hs |} (gen "x")
             = pu_ok (pv_row ("t", 0)))
    by (unfold gen; cbn [pu_eval ph_gens]; rewrite Hx; reflexivity).
  rewrite E. vm_compute. reflexivity.
Qed.

Lemma flat_h1 : exists f', FLAT h1 = pu_ok f' /\ tf_sks f' = [(inr (0, "b"), con "d")].
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma no_h_for_f1 : ~ exists (h : PH) (f' : TFD), VALH h /\ FLAT h = pu_ok f' /\ SAME f' f1.
Proof.
  intros (h & f' & Hv & Hf & [_ Hsk]).
  rewrite (flat_only_x h (valid_h_x h Hv)) in Hf.
  destruct flat_h1 as (f'' & Hf'' & Hs''). rewrite Hf'' in Hf. injection Hf as <-.
  assert (Hm : maps_to (inst_sks D1) (inr (0, "b")) "ty")
    by (exists [], []; split; [vm_compute; reflexivity | intros v []]).
  destruct (Hsk _ _ Hm) as (u1 & u2 & H1 & H2 & H3).
  unfold tf_sk_img in H1. rewrite Hs'' in H1. vm_compute in H1, H2.
  injection H1 as <-. injection H2 as <-.
  unfold pu_eqI, pu_eq_with, pu_th_with in H3. rewrite o0_declared in H3.
  replace (pu_term_values java otest sd (Spec.base_sig.sig_sorts (col_sig (inst_collage Ie))) [con "d"; con "c"]) with (@nil (string * string)) in H3 by (vm_compute; reflexivity).
  apply not_cd. apply pv_symm. exact H3.
Qed.

(* ------------------------------------------------------------------ *)
(* The hypotheses hold and claim (4) fails under the reading pu_eqI,  *)
(* so pi_universal is false.                                          *)
(* ------------------------------------------------------------------ *)
Lemma all_hypotheses :
  pu_enum_complete java otest oenum /\
  pu_setting_pi java otest oenum sd sd sd sd sd sd sd sd sd sd sd sd "v" dIq dYq 50 3 Mst Ie o0 /\
  NoDup (Spec.base_schema.sch_ens (map_src Mst)) /\
  NoDup (Spec.base_schema.sch_ens (map_dst Mst)) /\
  pu_setting_J java otest sd sd sd sd sd sd sd sd sd sd sd sd Mst dJ 50 J JT JA DJ.
Proof. exact (conj enum_complete (conj setting (conj nodup_src (conj nodup_dst settingJ)))). Qed.

Lemma claim4_fails :
  ~ (forall f, VAL f -> exists h f', VALH h /\ FLAT h = pu_ok f' /\ SAME f' f).
Proof.
  intro H. destruct (H f1 f1_valid) as (h & f' & Hv & Hf & Hs).
  apply no_h_for_f1. exists h, f'. exact (conj Hv (conj Hf Hs)).
Qed.

(* Spec.pi_universal.pi_universal. Its hypotheses are
   those above minus the two NoDup lines. *)
Theorem pu_declare_false : ~ Spec.pi_universal.pi_universal.
Proof.
  intro H.
  destruct (H string string string string string string string string string string string
              string string string string string string java otest oenum
              sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd
              "v" dIq dYq 50 3 Mst Ie o0 dJ 50 J JT JA DJ
              enum_complete setting settingJ) as [Hb _].
  destruct Hb as (_ & _ & _ & H4).
  exact (claim4_fails H4).
Qed.

(* ------------------------------------------------------------------ *)
(* The readings of pi_universal_nodup (pic_sort / pic_eq).            *)
(* ------------------------------------------------------------------ *)
Abbreviation NVAL := (Spec.pi_universal_nodup.pun_flat_valid_tf java otest sd sd sd sd sd sd sd sd sd sd sd Ie D1).
Abbreviation NSAME := (Spec.pi_universal_nodup.pun_flat_same_tf java otest sd sd sd sd sd sd sd sd sd sd sd Ie D1).
Abbreviation NVALH := (Spec.pi_universal_nodup.pun_hom_valid java otest sd sd sd sd sd sd sd sd sd sd sd sd sd sd Ie o0 J).
Abbreviation NHSAME := (Spec.pi_universal_nodup.pun_hom_same java otest sd sd sd sd sd sd sd sd sd sd sd sd sd Ie J).

Lemma o'_one : provI [p0] [] ifo (con "c") /\ provI [p0] [] (con "c") (con "d").
Proof. exact (I_steps [p0] (Forall_cons _ eq_refl (Forall_nil _)) (fun E => nil_cons (eq_sym E))). Qed.

Lemma pic_refl_e : PEQV (gen "e") (gen "e").
Proof.
  exists []. split; [intros p []|]. unfold pu_eq_with.
  eapply pv_refl; [intros ? ? [] | vm_compute; reflexivity].
Qed.

Lemma pic_refl_d : PEQV (con "d") (con "d").
Proof.
  exists []. split; [intros p []|]. unfold pu_eq_with.
  eapply pv_refl; [intros ? ? [] | vm_compute; reflexivity].
Qed.

(* The case that refutes pi_universal: f1 (?0.b |-> c) is valid... *)
Lemma f1_valid_new : NVAL f1.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [|split].
  - intros g en Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (gen "e"). split; vm_compute; reflexivity.
  - intros s ty Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (con "c"). split; vm_compute; reflexivity.
  - intros e He. vm_compute in He. destruct He as [<-|[]]. exists (con "c"), ifo.
    split; [split; vm_compute; reflexivity|].
    apply p0_to_pic_eq. unfold provI. apply pv_symm. exact (proj1 o'_one).
Qed.

(*... h1 (x |-> the one row) is a valid transform J -> Pi_M(I)... *)
Lemma h1_valid_new : NVALH h1.
Proof.
  split; [|split].
  - intros g t Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists 0.
    destruct (Spec.pi_universal.pu_row sd o0 ("t", 0)) as [alpha|] eqn:E.
    + exists alpha. split; [reflexivity | reflexivity].
    + vm_compute in E. discriminate E.
  - intros s ty Hm. destruct Hm as (l1 & l2 & Hl & _). destruct l1; discriminate Hl.
  - intros e [].
Qed.

Ltac get_fh1 := let v := eval vm_compute in (FLAT h1) in
  match v with pu_ok ?a => exact a end.
Definition fh1 : TFD := ltac:(get_fh1).
Lemma flat_h1_eq : FLAT h1 = pu_ok fh1.
Proof. vm_compute. reflexivity. Qed.
(* fh1: (s,0) |-> e, ?0.b |-> d. *)
Compute (tf_gens fh1, tf_sks fh1).

Lemma fh1_valid : NVAL fh1.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [|split].
  - intros g en Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (gen "e"). split; vm_compute; reflexivity.
  - intros s ty Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (con "d"). split; vm_compute; reflexivity.
  - intros e He. vm_compute in He. destruct He as [<-|[]]. exists (con "d"), ifo.
    split; [split; vm_compute; reflexivity|].
    apply p0_to_pic_eq. exact (I_d_fo [p0] (Forall_cons _ eq_refl (Forall_nil _)) (fun E => nil_cons (eq_sym E))).
Qed.

(*... and flat h1 is the same as f1: d = c holds with o' declared. *)
Lemma f1_reached_new : exists h f', NVALH h /\ FLAT h = pu_ok f' /\ NSAME f' f1.
Proof.
  exists h1, fh1. split; [exact h1_valid_new|]. split; [exact flat_h1_eq|]. split.
  - intros g en Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (gen "e"), (gen "e").
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. exact pic_refl_e.
  - intros s ty Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (con "d"), (con "c").
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    apply p0_to_pic_eq. unfold provI. apply pv_symm. exact (proj2 o'_one).
Qed.

(* ------------------------------------------------------------------ *)
(* pi_universal_nodup: the whole bijection holds on this input.       *)
(* ------------------------------------------------------------------ *)
Lemma valid_h_x_new (h : PH) : NVALH h -> key_lookup sd "x" (ph_gens h) = Some ("t", 0).
Proof.
  intros [Hg _].
  assert (Hm : maps_to (inst_gens J) "x" "t")
    by (exists [], []; split; [reflexivity | intros v []]).
  destruct (Hg _ _ Hm) as (j & alpha & Hk & Hr).
  rewrite Hk. unfold pu_row in Hr. vm_compute in Hr.
  destruct j as [|j]; [reflexivity|]. destruct j; discriminate Hr.
Qed.

Lemma flat_valid_new (h : PH) : NVALH h -> FLAT h = pu_ok fh1.
Proof. intro Hv. rewrite (flat_only_x h (valid_h_x_new h Hv)). exact flat_h1_eq. Qed.

Lemma fh1_same_fh1 : NSAME fh1 fh1.
Proof.
  split.
  - intros g en Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (gen "e"), (gen "e").
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. exact pic_refl_e.
  - intros s ty Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (con "d"), (con "d").
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. exact pic_refl_d.
Qed.

Ltac get_e1 := let v := eval vm_compute in (inst_eqs D1) in
  match v with [?e] => exact e end.
Definition e1 := ltac:(get_e1).
Lemma D1_eqs : inst_eqs D1 = [e1].
Proof. vm_compute. reflexivity. Qed.

(* Claim (4) for every valid f, not only f1. *)
Lemma onto_new (f : TFD) : NVAL f -> exists h f', NVALH h /\ FLAT h = pu_ok f' /\ NSAME f' f.
Proof.
  intros Hv. destruct Hv as (Hsrc & _ & Hg & Hs & He).
  exists h1, fh1. split; [exact h1_valid_new|]. split; [exact flat_h1_eq|]. split.
  - intros g en Hm.
    assert (Hm' := Hm). destruct Hm' as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _.
    destruct (Hg _ _ Hm) as (u & Hu & Hsu). apply pic_sort_s in Hsu. subst u.
    exists (gen "e"), (gen "e"). split; [vm_compute; reflexivity|]. split; [exact Hu|].
    exact pic_refl_e.
  - intros s ty Hm.
    assert (Hm' := Hm). destruct Hm' as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _.
    destruct (Hs _ _ Hm) as (u & Hu & _).
    exists (con "d"), u. split; [vm_compute; reflexivity|]. split; [exact Hu|].
    destruct (He e1) as (l & r & [Hl Hr] & Hlr).
    { rewrite Hsrc, D1_eqs. left. reflexivity. }
    unfold Spec.base_transform_check.tfc_trans in Hl, Hr. vm_compute in Hr. cbn -[tf_sk_img] in Hl.
    rewrite Hu in Hl. injection Hl as <-. injection Hr as <-.
    apply p0_to_pic_eq. apply pic_eq_to_p0 in Hlr.
    + unfold provI in *. eapply pv_trans; [|apply pv_symm; exact Hlr].
      exact (I_d_fo [p0] (Forall_cons _ eq_refl (Forall_nil _)) (fun E => nil_cons (eq_sym E))).
    + unfold pu_term_values. cbn [flat_map]. rewrite filter_app.
      replace (filter _ (Spec.base_collage.term_objs ifo ++ [])) with [p0] by (vm_compute; reflexivity).
      intro E. destruct (filter _ _); discriminate E.
Qed.

Theorem bijection_new :
  Spec.pi_universal_nodup.pun_bijection java otest sd sd sd sd sd sd sd sd sd sd sd sd sd sd Ie o0 J JT DJ.
Proof.
  split; [|split; [|split]].
  - intros h Hv. exists fh1. split; [exact (flat_valid_new h Hv) | exact fh1_valid].
  - intros h h' g g' Hv Hv' _ Hf Hf'.
    change (FLAT h = pu_ok g) in Hf. change (FLAT h' = pu_ok g') in Hf'.
    rewrite (flat_valid_new h Hv) in Hf. rewrite (flat_valid_new h' Hv') in Hf'.
    injection Hf as <-. injection Hf' as <-. exact fh1_same_fh1.
  - intros h h' g g' Hv Hv' _ _ _. split.
    + intros x t Hm. assert (Hm' := Hm). destruct Hm' as (l1 & l2 & Hl & _).
      destruct l1 as [|y l1]; [|destruct l1; discriminate Hl].
      injection Hl as <- <- _. exists ("t", 0).
      exact (conj (valid_h_x_new h Hv) (valid_h_x_new h' Hv')).
    + intros s ty Hm. destruct Hm as (l1 & l2 & Hl & _). destruct l1; discriminate Hl.
  - exact onto_new.
Qed.

Print Assumptions all_hypotheses.
Print Assumptions claim4_fails.
Print Assumptions pu_declare_false.
Print Assumptions f1_valid_new.
Print Assumptions h1_valid_new.
Print Assumptions f1_reached_new.
Print Assumptions bijection_new.
