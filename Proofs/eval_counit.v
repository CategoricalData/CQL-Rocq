(* Proofs for piece eval-counit, against Spec/eval_counit.v:
   eval_counit_ends_proof, eval_counit_gen_img_proof,
   eval_counit_sk_img_proof and eval_counit_no_att_null_proof, all closed
   with Qed. Nothing is admitted and no axiom is used.

   How the proofs go:
   1. counit_inv: an ok answer of eval_counit unfolds, match by match, into
      the ok answers of its steps (eval_inst, the J tables, the co-eval run,
      and the images of the generators and labelled nulls).
   2. rc_inv / kt_out: an ok co-eval run gives its presentation, and the
      output's presentation is that one.
   3. ends: from 1-2 plus map-key lemmas for ecu_map (the key of each image
      is the key of its input).
   4. gen_img / sk_img: ecu_map success gives each image; the images depend
      only on the key, so the first entry found by lookup carries the same
      value.
   5. no_att_null (kp_no_att): the labelled nulls of the co-eval
      presentation are J's type-algebra nulls and the per-row nulls, and
      neither kind is an attribute cell. *)

From Stdlib Require Import List PeanoNat ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.eval_counit.

Import Spec.eval_counit.
Set Warnings "-register-all".
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.

Lemma ce_all_forall {A B E : Type} (P : B -> Prop) (f : A -> list B + E)
    (l : list A) (r : list B) :
  (forall a l', f a = inl l' -> Forall P l') ->
  Spec.eval_coeval_pres.ce_all f l = inl r -> Forall P r.
Proof.
  intros Hf. revert r. induction l as [|a l IH]; simpl; intros r H.
  - injection H as <-. constructor.
  - destruct (f a) as [bs|e] eqn:E1; [|discriminate].
    destruct (Spec.eval_coeval_pres.ce_all f l) as [cs|e] eqn:E2; [|discriminate].
    injection H as <-. apply Forall_app. split; [exact (Hf _ _ E1)|exact (IH _ eq_refl)].
Qed.

Section EvalCounitProof.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation EC := (eval_counit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation EJT := (ecu_j_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation EJA := (ecu_j_talg V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation RC := (ecu_run_coeval V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation KP := (ecu_k_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation KT := (ecu_k_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation GI := (ecu_gen_img V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation SI := (ecu_sk_img V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation CELL := (ecu_cell V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation RPT := (ecu_reprT_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation EV := (Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec).

  Lemma counit_inv o d fuel order reduction require fast Q IP IT IA iq out :
    EC o d fuel order reduction require fast Q IP IT IA iq = ecr_ok out ->
    EV Q IT IA iq = Spec.eval_inst.ev_ok (eco_eval out) /\
    EJT (eco_eval out) = ecr_ok (eco_jt out) /\
    eco_ja out = EJA (eco_eval out) /\
    RC o d fuel order reduction require fast Q (eco_eval out) (eco_jt out)
       (eco_ja out) = ecr_ok (eco_coeval out) /\
    Spec.base_transform.tf_src (eco_trans out)
      = Spec.eval_coeval.cv_out_pres (eco_coeval out) /\
    Spec.base_transform.tf_dst (eco_trans out) = IP /\
    ecu_map (GI IT (eco_eval out))
      (Spec.base_instance.inst_gens (Spec.eval_coeval.cv_out_pres (eco_coeval out)))
      = ecr_ok (Spec.base_transform.tf_gens (eco_trans out)) /\
    ecu_map (SI IT (eco_eval out))
      (Spec.base_instance.inst_sks (Spec.eval_coeval.cv_out_pres (eco_coeval out)))
      = ecr_ok (Spec.base_transform.tf_sks (eco_trans out)).
  Proof.
    intros H. unfold eval_counit in H.
    match type of H with
    | context [match ?x with Spec.eval_inst.ev_ok _ => _ | Spec.eval_inst.ev_stop _ => _ end] =>
        destruct x as [E|w] eqn:E1
    end; [|discriminate].
    unfold ecu_bind in H.
    destruct (EJT E) as [JT|w] eqn:E2; [|discriminate].
    destruct (RC o d fuel order reduction require fast Q E JT (EJA E)) as [KO|w] eqn:E3; [|discriminate].
    destruct (ecu_map (GI IT E) _) as [gs|w] eqn:E4; [|discriminate].
    destruct (ecu_map (SI IT E) _) as [ss|w] eqn:E5; [|discriminate].
    injection H as <-. simpl. 
    repeat split; auto.
  Qed.


  Lemma kt_out o d fuel order reduction require fast Q P KO :
    KT o d fuel order reduction require fast Q P = ecr_ok KO ->
    Spec.eval_coeval.cv_out_pres KO = P.
  Proof.
    intro H. unfold ecu_k_tables in H.
    repeat match type of H with
    | context [match ?x with _ => _ end] =>
        let h := fresh in destruct x eqn:h; cbv iota in H; try discriminate; clear h
    end.
    injection H as <-. reflexivity.
  Qed.

  Lemma rc_inv o d fuel order reduction require fast Q E JT JA KO :
    RC o d fuel order reduction require fast Q E JT JA = ecr_ok KO ->
    KP E JT JA Q = ecr_ok (Spec.eval_coeval.cv_out_pres KO).
  Proof.
    intro H. unfold ecu_run_coeval in H.
    destruct (Spec.base_map_comp.sch_equalsb _ _ _ _ _ _ _ _ _) ; [|discriminate].
    unfold ecu_bind in H.
    destruct (KP E JT JA Q) as [P|w] eqn:E1; [|discriminate].
    rewrite (kt_out _ _ _ _ _ _ _ _ _ _ H). reflexivity.
  Qed.


  Lemma ecu_map_lookup {A B K : Type}
      (dec : forall x y : K, {x = y} + {x <> y})
      (f : (K * A) -> eval_counit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (K * B))
      (l : list (K * A)) (bs : list (K * B)) :
    ecu_map f l = ecr_ok bs ->
    (forall k e b, f (k, e) = ecr_ok b -> fst b = k) ->
    (forall k e e', f (k, e) = f (k, e')) ->
    forall k e, In (k, e) l ->
      exists w, f (k, e) = ecr_ok (k, w) /\
                Spec.base_term_type.assoc_lookup dec k bs = Some w.
  Proof.
    intros H Hk Hi. revert bs H.
    induction l as [|[k0 e0] l IH]; intros bs H k e Hin; [destruct Hin|].
    simpl in H.
    destruct (f (k0, e0)) as [b|w] eqn:E1; [|discriminate].
    destruct (ecu_map f l) as [bs'|w] eqn:E2; [|discriminate].
    injection H as <-.
    pose proof (Hk _ _ _ E1) as Hb. destruct b as [k1 w1]. simpl in Hb. subst k1.
    destruct Hin as [Hin|Hin].
    - injection Hin as Hk0 He0. subst k0 e0. exists w1. split; [exact E1|].
      simpl. destruct (dec k k); [reflexivity|contradiction].
    - destruct (IH _ eq_refl k e Hin) as [w [F1 F2]].
      exists w. split; [exact F1|]. simpl.
      destruct (dec k k0) as [->|Hne].
      + rewrite (Hi k0 e e0) in F1. rewrite E1 in F1. injection F1 as <-. reflexivity.
      + exact F2.
  Qed.

  Lemma ecu_map_key {A B K : Type}
      (f : (K * A) -> eval_counit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (K * B))
      (l : list (K * A)) (bs : list (K * B)) :
    ecu_map f l = ecr_ok bs ->
    (forall k e b, f (k, e) = ecr_ok b -> fst b = k) ->
    map fst bs = map fst l.
  Proof.
    intros H Hk. revert bs H.
    induction l as [|[k0 e0] l IH]; intros bs H; simpl in H.
    - injection H as <-. reflexivity.
    - destruct (f (k0, e0)) as [b|w] eqn:E1; [|discriminate].
      destruct (ecu_map f l) as [bs'|w] eqn:E2; [|discriminate].
      injection H as <-. simpl. rewrite (Hk _ _ _ E1). f_equal. exact (IH _ eq_refl).
  Qed.

  Lemma gi_inv IT E v j t e b :
    GI IT E ((v, j, t), e) = ecr_ok b ->
    exists x u, ecu_cell V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec E v j = ecr_ok (inl x) /\
      Spec.base_saturate.sat_repr IT x = Some u /\ b = ((v, j, t), u).
  Proof.
    intro H. unfold ecu_gen_img in H. simpl in H. unfold ecu_bind in H.
    destruct (CELL E v j) as [c|w] eqn:E1; [|discriminate].
    destruct c as [x|z]; [|discriminate].
    destruct (Spec.base_saturate.sat_repr IT x) as [u|] eqn:E2; [|discriminate].
    simpl in H. injection H as <-. eauto.
  Qed.

  Lemma gi_key IT E p b : GI IT E p = ecr_ok b -> fst b = fst p.
  Proof.
    destruct p as [[[v j] t] e]. intro H. destruct (gi_inv _ _ _ _ _ _ _ H) as (x&u&_&_&->). reflexivity.
  Qed.

  Lemma gi_indep IT E k e e' : GI IT E (k, e) = GI IT E (k, e').
  Proof. reflexivity. Qed.

  Lemma si_key IT E p b : SI IT E p = ecr_ok b -> fst b = fst p.
  Proof.
    destruct p as [s ty]. unfold ecu_sk_img. simpl.
    destruct s as [g|[y|y]]; simpl.
    - destruct g as [[v j] t]. unfold ecu_bind.
      destruct (CELL E v j) as [c|w]; [|discriminate].
      destruct c as [x|z]; [discriminate|]. intro H. injection H as <-. reflexivity.
    - unfold ecu_bind. destruct (RPT IT _ _) as [t|w]; [|discriminate].
      intro H. injection H as <-. reflexivity.
    - intro H. discriminate.
  Qed.

  Lemma si_indep IT E k e e' : SI IT E (k, e) = SI IT E (k, e').
  Proof. reflexivity. Qed.

  Lemma si_inv IT E y ty b :
    SI IT E (inr (inl y), ty) = ecr_ok b ->
    exists u, Spec.eval_inst.ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj IT
                (Spec.base_term.t_sk y) = Spec.eval_inst.ev_ok u.
  Proof.
    intro H. unfold ecu_sk_img in H. simpl in H. unfold ecu_bind, ecu_reprT_of in H.
    destruct (Spec.eval_inst.ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj IT
                (Spec.base_term.t_sk y)) as [u|w]; [eauto|discriminate].
  Qed.

  Lemma cell_inv E v j c :
    ecu_cell V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec E v j = ecr_ok c ->
    exists r,
      Spec.base_saturate.key_lookup Nat.eq_dec j
        (ecu_numbered V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
           Gen_eq_dec Sk_eq_dec Obj_eq_dec E) = Some r /\
      Spec.base_term_type.assoc_lookup V_eq_dec v (Spec.eval_inst.er_cells r) = Some c.
  Proof.
    intro H. unfold ecu_cell, ecu_row_of, ecu_bind, ecu_of_option in H.
    destruct (Spec.base_saturate.key_lookup Nat.eq_dec j _) as [r|] eqn:E1; [|discriminate].
    destruct (Spec.base_term_type.assoc_lookup V_eq_dec v _) as [c'|] eqn:E2; [|discriminate].
    injection H as <-. eauto.
  Qed.

  Lemma gen_lookup IT E l bs g e :
    ecu_map (GI IT E) l = ecr_ok bs -> In (g, e) l ->
    exists w, GI IT E (g, e) = ecr_ok (g, w) /\
      Spec.base_term_type.assoc_lookup
        (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec) g bs = Some w.
  Proof.
    intros H Hin. eapply ecu_map_lookup; [exact H| |intros; apply gi_indep|exact Hin].
    intros k e0 b H0. change (fst b = fst (k, e0)). eapply gi_key; exact H0.
  Qed.

  Lemma sk_lookup IT E l bs s e :
    ecu_map (SI IT E) l = ecr_ok bs -> In (s, e) l ->
    exists w, SI IT E (s, e) = ecr_ok (s, w) /\
      Spec.base_term_type.assoc_lookup
        (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
           (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Att2_eq_dec) s bs = Some w.
  Proof.
    intros H Hin. eapply ecu_map_lookup; [exact H| |intros; apply si_indep|exact Hin].
    intros k e0 b H0. change (fst b = fst (k, e0)). eapply si_key; exact H0.
  Qed.

  Lemma pp_inv {A : Type}
      (r : A + Spec.eval_coeval_pres.coeval_error V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (a : A) :
    ecu_pres_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj r = ecr_ok a -> r = inl a.
  Proof. destruct r as [a'|e]; simpl; [intro H; injection H as ->; reflexivity|discriminate]. Qed.

  Lemma kp_no_att E JT Q P :
    KP E JT (EJA E) Q = ecr_ok P ->
    forall x a ty,
      ~ In (inr (inr (x, a)), ty) (Spec.base_instance.inst_sks P).
  Proof.
    intro H. unfold ecu_k_pres, ecu_bind in H.
    match type of H with
    | context [ecu_pres_part ?r] =>
        destruct (ecu_pres_part r) as [gs|w] eqn:Eg; [|discriminate]
    end.
    cbv iota in H.
    match type of H with
    | context [ecu_pres_part ?r] =>
        destruct (ecu_pres_part r) as [ss|w] eqn:Es; [|discriminate]
    end.
    cbv iota in H.
    match type of H with
    | context [match ?r with ecr_ok _ => _ | ecr_stop _ => _ end] =>
        destruct r as [es|w] eqn:Ee; [|discriminate]
    end.
    cbv iota in H.
    match type of H with
    | context [match ?r with ecr_ok _ => _ | ecr_stop _ => _ end] =>
        destruct r as [es2|w] eqn:Ee2; [|discriminate]
    end.
    cbv iota in H.
    injection H as <-. simpl.
    apply pp_inv in Ee.
    assert (Hss : Forall (fun p => exists g, fst p = inl g) es).
    { unfold Spec.eval_coeval_pres.ce_per_row in Ee.
      eapply ce_all_forall; [|exact Ee].
      intros t l1 H1. eapply ce_all_forall; [|exact H1].
      intros j l2 H2. unfold Spec.eval_coeval_pres.ce_row_sks in H2.
      destruct (Spec.eval_coeval_pres.ce_block _ _ _ _ _ _ _ _ _ _ _ _ _) as [b|e]; [|discriminate].
      injection H2 as <-. apply Forall_forall. intros p Hp.
      apply in_map_iff in Hp as (q & <- & _). simpl. eauto. }
    intros x a ty Hin. apply in_app_or in Hin as [Hin|Hin].
    - unfold Spec.eval_coeval_pres.ce_talg_sks in Hin.
      apply in_map_iff in Hin as ([y ty'] & Heq & Hy). simpl in Heq.
      unfold EJA, ecu_j_talg in Hy. simpl in Hy.
      apply in_map_iff in Hy as ([y' ty''] & Heq2 & _). simpl in Heq2.
      injection Heq2 as <- _. injection Heq as Hxa _. discriminate.
    - rewrite Forall_forall in Hss. destruct (Hss _ Hin) as [g Hg]. simpl in Hg. discriminate.
  Qed.

End EvalCounitProof.

Theorem eval_counit_ends_proof : eval_counit_ends.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast Q IP IT IA iq out H P.
  pose proof (counit_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    o d fuel order reduction require fast Q IP IT IA iq out H)
    as (A1&A2&A3&A4&A5&A6&A7&A8).
  pose proof (rc_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    o d fuel order reduction require fast Q _ _ _ _ A4) as A9.
  repeat split; try assumption.
  - eapply ecu_map_key; [exact A7|]. intros k e b H0. change (fst b = fst (k, e)). eapply gi_key; exact H0.
  - eapply ecu_map_key; [exact A8|]. intros k e b H0. change (fst b = fst (k, e)). eapply si_key; exact H0.
Qed.


Theorem eval_counit_gen_img_proof : eval_counit_gen_img.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast Q IP IT IA iq out
    v j t e H Hin.
  pose proof (counit_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    o d fuel order reduction require fast Q IP IT IA iq out H)
    as (A1&A2&A3&A4&A5&A6&A7&A8).
  edestruct gen_lookup as (w & W1 & W2); [exact A7|exact Hin|].
  edestruct gi_inv as (x & u & C & R & Eq); [exact W1|].
  injection Eq as <-.
  edestruct cell_inv as (r & K & L); [exact C|].
  exists r, x, w. repeat split; try assumption.
Qed.

Theorem eval_counit_sk_img_proof : eval_counit_sk_img.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast Q IP IT IA iq out
    y ty H Hin.
  pose proof (counit_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    o d fuel order reduction require fast Q IP IT IA iq out H)
    as (A1&A2&A3&A4&A5&A6&A7&A8).
  edestruct sk_lookup as (w & W1 & W2); [exact A8|exact Hin|].
  edestruct si_inv as (u & U); [exact W1|].
  exists u. split; [exact U|].
  unfold Spec.base_transform.tf_sk_img. 
  assert (w = u) as ->.
  { unfold ecu_sk_img in W1. simpl in W1. unfold ecu_bind, ecu_reprT_of in W1.
    rewrite U in W1. injection W1 as ->. reflexivity. }
  exact W2.
Qed.

Theorem eval_counit_no_att_null_proof : eval_counit_no_att_null.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast Q IP IT IA iq out
    x a ty H.
  pose proof (counit_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    o d fuel order reduction require fast Q IP IT IA iq out H)
    as (A1&A2&A3&A4&A5&A6&A7&A8).
  pose proof (rc_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    o d fuel order reduction require fast Q _ _ _ _ A4) as A9.
  rewrite A3 in A9.
  eapply kp_no_att; exact A9.
Qed.
