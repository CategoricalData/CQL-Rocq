(* Proofs for piece pi-stops. Statements: Spec/pi_stops.v.
   Proved here: pi_ok_types_listable_proof, pi_ok_values_closed_proof,
   pi_more_fuel_same_answer_proof, pi_says_so_when_out_of_steps_proof.
   The two fuel statements share one simulation, generic in a predicate P
   on answers that the deciders must keep with more fuel (answer_decided
   for the first, answer_settled for the second):
     - saturation: Rs, with the step counter of the larger run offset by
       m - n (bump), from scan/nf0 up to saturate_inst_mono;
     - the Pi pipeline: Rr, "same ok answer; a stop is either the same
       stop or one whose reason is fuzzy (pi_fz P)", from pi_seen up to
       inst_mono; pi_fz answer_settled is pi_stop_out_of_steps. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_transform_check
  Spec.base_term_type Spec.pi_repr Spec.delta_inst Spec.pi_inst.
From CqlCoq Require Spec.base_sig Spec.base_typeside.
From CqlCoq Require Import Spec.pi_stops.
From CqlCoq Require Proofs.base_saturate.
From Stdlib Require Import Lia Bool.
Set Warnings "-register-all,-notation-for-abbreviation".

Arguments pi_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B} r f.
Arguments pi_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B} f l.

(* Inverting a bind that ends in pi_ok. *)
Lemma pib_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
  (r : pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A)
  (f : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B) (b : B) :
  pi_bind r f = pi_ok b -> exists a, r = pi_ok a /\ f a = pi_ok b.
Proof.
  unfold pi_bind. destruct r as [a|w].
  - intro H. exists a. split; [reflexivity | exact H].
  - intro H. discriminate H.
Qed.

(* Inverting a map over a cons that ends in pi_ok. *)
Lemma pi_map_cons_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
  (f : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B)
  (a : A) (l : list A) (bs : list B) :
  pi_map f (a :: l) = pi_ok bs ->
  exists b bs', bs = b :: bs' /\ f a = pi_ok b /\ pi_map f l = pi_ok bs'.
Proof.
  cbn [pi_map]. destruct (f a) as [b|w] eqn:Fa; [|intro H; discriminate H].
  destruct (pi_map f l) as [bs'|w'] eqn:Fl; [|intro H; discriminate H].
  intro H. inversion H; subst. exists b, bs'. split; [reflexivity|]. split; reflexivity.
Qed.

(* A map that ends in pi_ok: every element of the input has an answer pi_ok. *)
Lemma pi_map_each {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
  (f : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B)
  (l : list A) (bs : list B) :
  pi_map f l = pi_ok bs ->
  forall a, In a l -> exists b, f a = pi_ok b.
Proof.
  revert bs. induction l as [|x l IH]; intros bs H a Ha.
  - destruct Ha.
  - destruct (pi_map_cons_inv f x l bs H) as (b & bs' & _ & Fx & Fl).
    destruct Ha as [<-|Ha].
    + exists b. exact Fx.
    + exact (IH bs' Fl a Ha).
Qed.

(* ------------------------------------------------------------------ *)
(* pi_ok_types_listable                                                *)
(* ------------------------------------------------------------------ *)

(* If Pi answers with listed values, the external values of every type
   of I's typeside were listed (pi_java_all succeeded, and it fails on a
   class that cannot be listed). *)
Lemma pi_ok_types_listable_proof : pi_ok_types_listable.
Proof.
  unfold pi_ok_types_listable.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o vs ty c
    H Hvs Hty Hc.
  unfold Spec.pi_inst.pi_inst in H.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HS.
  - cbn zeta in H. unfold Spec.pi_inst.pi_of_tables in H.
    destruct (pib_inv _ _ _ H) as (pres & _ & H1). cbv beta in H1.
    destruct (pib_inv _ _ _ H1) as (js & HJ & H2). cbv beta zeta in H2.
    destruct (pib_inv _ _ _ H2) as (ovs & HO & H3). cbv beta zeta in H3.
    destruct (pib_inv _ _ _ H3) as (parts & _ & H4). cbv beta zeta in H4.
    destruct (pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
    destruct (pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
    injection H6 as Ho. subst o. cbn [Spec.pi_inst.po_values] in Hvs.
    subst ovs.
    match type of HJ with context [if ?b then _ else _] => destruct b eqn:Hany end.
    + try rewrite Hany in HJ. try cbv iota in HJ.
      unfold Spec.pi_inst.pi_java_all in HJ.
      destruct (pib_inv _ _ _ HJ) as (ls & HM & _).
      destruct (pi_map_each _ _ _ HM ty Hty) as (b & Hb).
      unfold Spec.pi_inst.pi_java_values in Hb. cbv beta in Hb.
      rewrite Hc in Hb. cbv iota in Hb.
      destruct (cls_enum c) as [os|] eqn:Ec.
      * exists os. reflexivity.
      * cbn in Hb. discriminate Hb.
    + try rewrite Hany in HO. try cbv iota in HO.
      unfold pi_bind in HO. cbn in HO.
      injection HO as HO. discriminate HO.
  - cbn in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* pi_ok_values_closed                                                 *)
(* ------------------------------------------------------------------ *)

Definition FUNC {K X : Type} (vs : list (K * X)) : Prop :=
  forall k a b, In (k, a) vs -> In (k, b) vs -> a = b.

Section Closed.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable dp : Spec.base_decide.built V Ty En1 Sym Fk1 Att1 Gen Sk Obj.

  Local Notation tmI := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Notation valsT := (list (Ty * list tmI)).
  Local Notation RUN := (pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation ADDALL := (Spec.pi_inst.pi_add_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls dp).
  Local Notation ADDTO := (Spec.pi_inst.pi_add_to V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp).
  Local Notation ROUND := (Spec.pi_inst.pi_round V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp).
  Local Notation ROUNDS := (Spec.pi_inst.pi_rounds V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp).
  Local Notation VSET := (Spec.pi_inst.pi_vals_set V Ty Sym Fk1 Att1 Gen Sk Obj Ty_eq_dec).
  Local Notation VGET := (Spec.pi_inst.pi_vals_get V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec).

  Lemma add_all_inv : forall us l c l' c',
    ADDALL us l c = pi_ok (l', c') -> c' = false -> c = false /\ l' = l.
  Proof.
    induction us as [|u us IH]; intros l c l' c' H Hc.
    - cbn in H. injection H as <- <-. auto.
    - cbn [Spec.pi_inst.pi_add_all] in H.
      destruct (pib_inv _ _ _ H) as (seen & _ & H1). cbv beta in H1.
      destruct seen.
      + exact (IH _ _ _ _ H1 Hc).
      + destruct (IH _ _ _ _ H1 Hc) as [E _]. discriminate E.
  Qed.

  Lemma key_lookup_in : forall (vs : valsT) k l,
    Spec.base_saturate.key_lookup Ty_eq_dec k vs = Some l -> In (k, l) vs.
  Proof.
    induction vs as [|[k' v] vs IH]; intros k l H; cbn in H.
    - discriminate H.
    - destruct (Ty_eq_dec k k') as [->|Hne].
      + injection H as <-. left. reflexivity.
      + right. exact (IH _ _ H).
  Qed.

  Lemma vset_id_aux : forall (vs : valsT) ty l,
    (forall k a, In (k, a) vs -> k = ty -> a = l) -> VSET ty l vs = vs.
  Proof.
    intros vs ty l HF. unfold Spec.pi_inst.pi_vals_set.
    induction vs as [|[k a] vs IH]; [reflexivity|].
    cbn. destruct (Ty_eq_dec k ty) as [->|Hne].
    - assert (a = l) as ->.
      { apply (HF ty); [left; reflexivity | reflexivity]. }
      f_equal. apply IH. intros k0 a0 H1 H2. apply (HF k0 a0); [right; exact H1 | exact H2].
    - f_equal. apply IH. intros k0 a0 H1 H2. apply (HF k0 a0); [right; exact H1 | exact H2].
  Qed.

  Lemma vset_id : forall (vs : valsT) ty l, FUNC vs -> In (ty, l) vs -> VSET ty l vs = vs.
  Proof.
    intros vs ty l HF Hin. apply vset_id_aux.
    intros k a Ha ->. exact (HF ty a l Ha Hin).
  Qed.

  Lemma vset_func : forall (vs : valsT) ty l, FUNC vs -> FUNC (VSET ty l vs).
  Proof.
    intros vs ty l HF k a b Ha Hb. unfold Spec.pi_inst.pi_vals_set in *.
    apply in_map_iff in Ha as ([k1 a1] & E1 & I1).
    apply in_map_iff in Hb as ([k2 a2] & E2 & I2).
    cbn in E1, E2.
    destruct (Ty_eq_dec k1 ty) as [->|N1]; destruct (Ty_eq_dec k2 ty) as [->|N2].
    - congruence.
    - congruence.
    - congruence.
    - injection E1 as <- <-. injection E2 as <- <-. eapply HF; eassumption.
  Qed.

  Lemma add_to_inv : forall ty us (vs vs' : valsT) c',
    FUNC vs -> ADDTO ty us vs = pi_ok (vs', c') ->
    FUNC vs' /\ (c' = false -> vs' = vs).
  Proof.
    intros ty us vs vs' c' HF H. unfold Spec.pi_inst.pi_add_to in H.
    destruct (pib_inv _ _ _ H) as (l & Hl & H1). cbv beta in H1.
    destruct (pib_inv _ _ _ H1) as ([l' c0] & Hc & H2). cbv beta in H2.
    injection H2 as <- <-.
    split.
    - apply vset_func. exact HF.
    - intro Hc'. destruct (add_all_inv _ _ _ _ _ Hc Hc') as [_ ->].
      apply vset_id; [exact HF|].
      unfold Spec.pi_inst.pi_vals_get in Hl.
      destruct (Spec.base_saturate.key_lookup Ty_eq_dec ty vs) as [l0|] eqn:K;
        [|discriminate Hl].
      injection Hl as <-. exact (key_lookup_in _ _ _ K).
  Qed.

  Lemma round_inv : forall syms (vs vs' : valsT) ch c',
    FUNC vs -> ROUND syms vs ch = pi_ok (vs', c') ->
    FUNC vs' /\ (c' = false -> ch = false /\ vs' = vs).
  Proof.
    induction syms as [|[f [args ty]] syms IH]; intros vs vs' ch c' HF H.
    - cbn in H. injection H as <- <-. split; [exact HF|]. auto.
    - cbn [Spec.pi_inst.pi_round] in H.
      destruct (pib_inv _ _ _ H) as (ls & _ & H1). cbv beta in H1.
      destruct (pib_inv _ _ _ H1) as ([vs1 c1] & Ha & H2). cbv beta in H2.
      destruct (add_to_inv _ _ _ _ _ HF Ha) as [F1 E1].
      destruct (IH _ _ _ _ F1 H2) as [F2 E2].
      split; [exact F2|]. intro Hc.
      destruct (E2 Hc) as [E3 E4]. cbn in E3.
      apply Bool.orb_false_iff in E3 as [-> E5].
      split; [reflexivity|]. rewrite E4. cbn in E5. apply E1. exact E5.
  Qed.

  Lemma rounds_closed : forall syms n (vs vs' : valsT),
    FUNC vs -> ROUNDS syms n vs = pi_ok vs' ->
    FUNC vs' /\ ROUND syms vs' false = pi_ok (vs', false).
  Proof.
    induction n as [|n IH]; intros vs vs' HF H.
    - cbn in H. discriminate H.
    - cbn [Spec.pi_inst.pi_rounds] in H.
      destruct (pib_inv _ _ _ H) as ([vs1 c1] & Hr & H1). cbv beta in H1.
      destruct (round_inv _ _ _ _ _ HF Hr) as [F1 E1].
      cbn in H1. destruct c1.
      + exact (IH _ _ F1 H1).
      + injection H1 as <-.
        destruct (E1 eq_refl) as [_ ->]. split; [exact HF|]. exact Hr.
  Qed.

  Lemma add_java_func : forall js (vs vs' : valsT),
    FUNC vs -> Spec.pi_inst.pi_add_java V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                 Ty_eq_dec dp js vs = pi_ok vs' -> FUNC vs'.
  Proof.
    induction js as [|[o ty] js IH]; intros vs vs' HF H.
    - cbn in H. injection H as <-. exact HF.
    - cbn [Spec.pi_inst.pi_add_java] in H.
      destruct (pib_inv _ _ _ H) as ([vs1 c1] & Ha & H1). cbv beta in H1.
      destruct (add_to_inv _ _ _ _ _ HF Ha) as [F1 _].
      exact (IH _ _ F1 H1).
  Qed.

  Lemma add_gens_func : forall IT gs (vs vs' : valsT),
    FUNC vs -> Spec.pi_inst.pi_add_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                 Ty_eq_dec dp IT gs vs = pi_ok vs' -> FUNC vs'.
  Proof.
    induction gs as [|[g ty] gs IH]; intros vs vs' HF H.
    - cbn in H. injection H as <-. exact HF.
    - cbn [Spec.pi_inst.pi_add_gens] in H.
      destruct (pib_inv _ _ _ H) as (u & _ & H0). cbv beta in H0.
      destruct (pib_inv _ _ _ H0) as ([vs1 c1] & Ha & H1). cbv beta in H1.
      destruct (add_to_inv _ _ _ _ _ HF Ha) as [F1 _].
      exact (IH _ _ F1 H1).
  Qed.

  Lemma init_func : forall tys : list Ty,
    FUNC (map (fun ty => (ty, @nil tmI)) tys).
  Proof.
    intros tys k a b Ha Hb.
    apply in_map_iff in Ha as (t1 & E1 & _). apply in_map_iff in Hb as (t2 & E2 & _).
    injection E1 as <- <-. injection E2 as _ <-. reflexivity.
  Qed.
End Closed.

Lemma pi_ok_values_closed_proof : pi_ok_values_closed.
Proof.
  unfold pi_ok_values_closed.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o vs
    H Hvs.
  unfold Spec.pi_inst.pi_inst in H.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HS; [|cbn in H; discriminate H].
  cbn zeta in H. unfold Spec.pi_inst.pi_of_tables in H.
  destruct (pib_inv _ _ _ H) as (pres & _ & H1). cbv beta in H1.
  destruct (pib_inv _ _ _ H1) as (js & HJ & H2). cbv beta zeta in H2.
  destruct (pib_inv _ _ _ H2) as (ovs & HO & H3). cbv beta zeta in H3.
  destruct (pib_inv _ _ _ H3) as (parts & _ & H4). cbv beta zeta in H4.
  destruct (pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
  destruct (pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
  injection H6 as Ho. subst o. cbn [Spec.pi_inst.po_values Spec.pi_inst.po_declared] in *.
  subst ovs.
  match type of HO with context [if ?b then _ else _] => destruct b eqn:Hany end.
  - destruct (pib_inv _ _ _ HO) as (vs0 & Hv & E). injection E as <-.
    unfold Spec.pi_inst.pi_values in Hv. cbv zeta in Hv.
    destruct (pib_inv _ _ _ Hv) as (vs1 & Hj & Hv1). cbv beta in Hv1.
    destruct (pib_inv _ _ _ Hv1) as (vs2 & Hg & Hv2). cbv beta in Hv2.
    assert (F1 : FUNC vs1) by (eapply add_java_func; [apply init_func | exact Hj]).
    assert (F2 : FUNC vs2) by (eapply add_gens_func; [exact F1 | exact Hg]).
    eapply (proj2 (A := FUNC vs0)). eapply rounds_closed; [exact F2 | exact Hv2].
  - cbn in HO. discriminate HO.
Qed.

(* ------------------------------------------------------------------ *)
(* More fuel: a simulation, generic in which answers must be kept.     *)
(* ------------------------------------------------------------------ *)

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* P marks the answers a decider must keep with more fuel. A reason is
   "fuzzy" when an answer "did not decide" for it need not be kept. *)
Definition fzr (P : decide_answer -> bool) (why : decide_reason) : bool :=
  negb (P (d_undecided why)).

Definition agreeQ (P : decide_answer -> bool) {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (q q' : question_fn V Ty En Sym Fk Att Gen Sk Obj) : Prop :=
  forall c l r, P (q c l r) = true -> q' c l r = q c l r.

Definition agreeB (P : decide_answer -> bool) {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (b b' : built V Ty En Sym Fk Att Gen Sk Obj) : Prop :=
  agreeQ P (ask b) (ask b').

Definition DecMono (P : decide_answer -> bool) {V Ty En Sym Fk Att Gen Sk Obj Th : Type}
    (d : decider V Ty En Sym Fk Att Gen Sk Obj Th) : Prop :=
  forall n m th, n <= m ->
    (forall why, d n th = built_refused why -> P (d_undecided why) = true ->
       d m th = built_refused why) /\
    (forall q, d n th = built_ok q ->
       exists q', d m th = built_ok q' /\ agreeQ P q q').

Definition sat_fz (P : decide_answer -> bool) {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (w : sat_stop V Ty En Sym Fk Att Gen Sk Obj) : bool :=
  match w with
  | ss_out_of_steps => true
  | ss_refused why => fzr P why
  | ss_undecided _ _ why => fzr P why
  | _ => false
  end.

Definition Rs (P : decide_answer -> bool) {V Ty En Sym Fk Att Gen Sk Obj A B : Type}
    (f : A -> B) (r : sat_run V Ty En Sym Fk Att Gen Sk Obj A)
    (r' : sat_run V Ty En Sym Fk Att Gen Sk Obj B) : Prop :=
  match r with
  | run_ok a => r' = run_ok (f a)
  | run_stop w => sat_fz P w = true \/ r' = run_stop w
  end.

Section Agree.
  Variable P : decide_answer -> bool.
  Variable HPe : P d_equal = true.
  Variable HPn : P d_not_equal = true.

  Lemma agree_cases {V Ty En Sym Fk Att Gen Sk Obj : Type}
      (q q' : question_fn V Ty En Sym Fk Att Gen Sk Obj) :
    agreeQ P q q' -> forall c l r,
      q' c l r = q c l r \/ (exists why, q c l r = d_undecided why /\ fzr P why = true).
  Proof.
    intros H c l r. destruct (q c l r) as [| |why] eqn:E.
    - left. rewrite <- E. apply (H c l r). rewrite E. exact HPe.
    - left. rewrite <- E. apply (H c l r). rewrite E. exact HPn.
    - destruct (P (d_undecided why)) eqn:EP.
      + left. rewrite <- E. apply (H c l r). rewrite E. exact EP.
      + right. exists why. split; [reflexivity|]. unfold fzr. rewrite EP. reflexivity.
  Qed.

  Lemma DecMono_agreeB {V Ty En Sym Fk Att Gen Sk Obj Th : Type}
      (d : decider V Ty En Sym Fk Att Gen Sk Obj Th) :
    DecMono P d -> forall n m th, n <= m -> agreeB P (d n th) (d m th).
  Proof.
    intros HD n m th Hnm. destruct (d n th) as [q|why] eqn:E.
    - destruct (proj2 (HD n m th Hnm) q E) as (q' & E' & HQ). rewrite E'. exact HQ.
    - intros c l r Hp. cbn in Hp. rewrite (proj1 (HD n m th Hnm) why E Hp). reflexivity.
  Qed.
End Agree.

Section SatMono.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
  Context (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}).
  Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).
  Variable P : decide_answer -> bool.
  Variable HPe : P d_equal = true.
  Variable HPn : P d_not_equal = true.

  Local Notation QF := (question_fn V Ty En Sym Fk Att Gen Sk Obj).
  Local Notation SS := (sat_state V Ty En Sym Fk Att Gen Sk Obj).
  Local Notation TM := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Notation SC := (schema V Ty En Sym Fk Att Obj).

  Definition bump (k : nat) (st : SS) : SS :=
    mk_sat_state (st_rows st) (st_fks st) (st_nfs st) (st_fresh st) (st_steps st + k).
  Definition bumpp {X : Type} (k : nat) (p : SS * X) : SS * X :=
    match p with (st, x) => (bump k st, x) end.
  Ltac bred := cbv beta iota delta [bumpp].

  Lemma scan_cons (q : QF) (t : TM) x r rs :
    Proofs.base_saturate.scan_ref q t ((x, r) :: rs) =
    match q [] t r with
    | d_equal => run_ok (Some x)
    | d_not_equal => Proofs.base_saturate.scan_ref q t rs
    | d_undecided why => run_stop (ss_undecided t r why)
    end.
  Proof. reflexivity. Qed.

  Lemma scan_mono (q q' : QF) (t : TM) : agreeQ P q q' -> forall rs,
    Rs P (fun x => x) (Proofs.base_saturate.scan_ref q t rs)
                      (Proofs.base_saturate.scan_ref q' t rs).
  Proof.
    intros HQ rs. induction rs as [|[x r] rs IH].
    - reflexivity.
    - rewrite !scan_cons.
      destruct (agree_cases P HPe HPn q q' HQ [] t r) as [E | (why & E & F)].
      + rewrite E. destruct (q [] t r).
        * reflexivity.
        * exact IH.
        * right. reflexivity.
      + rewrite E. left. exact F.
  Qed.

  Lemma nf0_mono (q q' : QF) k (st : SS) en t : agreeQ P q q' ->
    Rs P (bumpp k) (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st en t)
                   (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q' (bump k st) en t).
  Proof.
    intro HQ. rewrite !Proofs.base_saturate.nf0_unfold.
    change (st_nfs (bump k st)) with (st_nfs st).
    change (st_rows (bump k st)) with (st_rows st).
    destruct (nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st)) as [x|].
    - reflexivity.
    - pose proof (scan_mono q q' t HQ (rows_of En_eq_dec (st_rows st) en)) as H.
      destruct (Proofs.base_saturate.scan_ref q t (rows_of En_eq_dec (st_rows st) en))
        as [[x|]|w]; cbn in H.
      + rewrite H. reflexivity.
      + rewrite H. reflexivity.
      + destruct H as [H|H]; [left; exact H | right; rewrite H; reflexivity].
  Qed.

  Definition AddRel (q q' : QF) (sc : SC) (N N' : nat) : Prop :=
    forall k st en t,
      Rs P (bumpp k) (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc N st en t)
                     (add En_eq_dec Fk_eq_dec Gen_eq_dec q' sc N' (bump k st) en t).

  Lemma go_mono (q q' : QF) (sc : SC) N N' (t : TM) :
    agreeQ P q q' -> AddRel q q' sc N N' -> forall fs k st acc,
    Rs P (bumpp k)
      (Proofs.base_saturate.go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc N t fs st acc)
      (Proofs.base_saturate.go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q' sc N' t fs (bump k st) acc).
  Proof.
    intros HQ HA fs. induction fs as [|[fk e] fs IH]; intros k st acc.
    - rewrite !Proofs.base_saturate.go_nil. reflexivity.
    - rewrite !Proofs.base_saturate.go_cons.
      pose proof (HA k st e (t_fk fk t)) as H1.
      destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc N st e (t_fk fk t))
        as [[st2 b]|w]; cbn in H1.
      + rewrite H1. bred.
        pose proof (nf0_mono q q' k st2 e (t_fk fk t) HQ) as H2.
        destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st2 e (t_fk fk t))
          as [[st3 [y|]]|w]; cbn in H2.
        * rewrite H2. exact (IH k st3 ((fk, y) :: acc)).
        * rewrite H2. right. reflexivity.
        * destruct H2 as [H2|H2]; [left; exact H2 | right; rewrite H2; reflexivity].
      + destruct H1 as [H1|H1]; [left; exact H1 | right; rewrite H1; reflexivity].
  Qed.

  Lemma add_mono (q q' : QF) (sc : SC) : agreeQ P q q' ->
    forall N N', N <= N' -> AddRel q q' sc N N'.
  Proof.
    intros HQ N. induction N as [|N IH]; intros N' HN k st en t.
    - rewrite Proofs.base_saturate.add_zero. left. reflexivity.
    - destruct N' as [|N']; [lia|].
      rewrite !Proofs.base_saturate.add_succ.
      change (st_steps (bump k st)) with (st_steps st + k).
      destruct (st_steps st) as [|s] eqn:Es.
      + left. reflexivity.
      + change (S s + k) with (S (s + k)). cbv iota beta.
        change (Proofs.base_saturate.dec1 (bump k st) (s + k))
          with (bump k (Proofs.base_saturate.dec1 st s)).
        pose proof (nf0_mono q q' k (Proofs.base_saturate.dec1 st s) en t HQ) as H0.
        destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q (Proofs.base_saturate.dec1 st s) en t)
          as [[st1 [x|]]|w]; cbn in H0.
        * rewrite H0. reflexivity.
        * rewrite H0. bred.
          change (Proofs.base_saturate.newst (bump k st1) en t)
            with (bump k (Proofs.base_saturate.newst st1 en t)).
          pose proof (go_mono q q' sc N N' t HQ (IH N' ltac:(lia))
                        (fks_from En_eq_dec Fk_eq_dec sc en) k
                        (Proofs.base_saturate.newst st1 en t) []) as H1.
          destruct (Proofs.base_saturate.go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc N t
                      (fks_from En_eq_dec Fk_eq_dec sc en)
                      (Proofs.base_saturate.newst st1 en t) []) as [[st3 mm]|w]; cbn in H1.
          -- rewrite H1. reflexivity.
          -- destruct H1 as [H1|H1]; [left; exact H1 | right; rewrite H1; reflexivity].
        * destruct H0 as [H0|H0]; [left; exact H0 | right; rewrite H0; reflexivity].
  Qed.

  Section Loops.
    Variables (q q' : QF) (sc : SC) (N N' : nat).
    Variable HA : AddRel q q' sc N N'.

    Lemma lg_mono : forall gs k st ch,
      Rs P (bumpp k)
        (Proofs.base_saturate.lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc N gs st ch)
        (Proofs.base_saturate.lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q' sc N' gs (bump k st) ch).
    Proof.
      induction gs as [|[g en] gs IH]; intros k st ch.
      - reflexivity.
      - rewrite !Proofs.base_saturate.lg_cons.
        pose proof (HA k st en (t_gen g)) as H1.
        destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc N st en (t_gen g))
          as [[st2 b]|w]; cbn in H1.
        + rewrite H1. exact (IH k st2 (orb ch b)).
        + destruct H1 as [H1|H1]; [left; exact H1 | right; rewrite H1; reflexivity].
    Qed.

    Lemma lr_mono : forall fk e2 rs k st ch,
      Rs P (bumpp k)
        (Proofs.base_saturate.lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc N fk e2 rs st ch)
        (Proofs.base_saturate.lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q' sc N' fk e2 rs (bump k st) ch).
    Proof.
      intros fk e2 rs. induction rs as [|[x r] rs IH]; intros k st ch.
      - reflexivity.
      - rewrite !Proofs.base_saturate.lr_cons.
        pose proof (HA k st e2 (t_fk fk r)) as H1.
        destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc N st e2 (t_fk fk r))
          as [[st2 b]|w]; cbn in H1.
        + rewrite H1. exact (IH k st2 (orb ch b)).
        + destruct H1 as [H1|H1]; [left; exact H1 | right; rewrite H1; reflexivity].
    Qed.

    Lemma lf_mono : forall fs k st ch,
      Rs P (bumpp k)
        (Proofs.base_saturate.lf_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc N fs st ch)
        (Proofs.base_saturate.lf_ref En_eq_dec Fk_eq_dec Gen_eq_dec q' sc N' fs (bump k st) ch).
    Proof.
      induction fs as [|[fk [e1 e2]] fs IH]; intros k st ch.
      - reflexivity.
      - rewrite !Proofs.base_saturate.lf_cons.
        change (st_rows (bump k st)) with (st_rows st).
        pose proof (lr_mono fk e2 (rows_of En_eq_dec (st_rows st) e1) k st ch) as H1.
        destruct (Proofs.base_saturate.lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc N fk e2
                    (rows_of En_eq_dec (st_rows st) e1) st ch) as [[st2 b]|w]; cbn in H1.
        + rewrite H1. exact (IH k st2 b).
        + destruct H1 as [H1|H1]; [left; exact H1 | right; rewrite H1; reflexivity].
    Qed.

    Lemma saturate1_mono C k st :
      Rs P (bumpp k) (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C N st)
                     (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q' sc C N' (bump k st)).
    Proof.
      rewrite !Proofs.base_saturate.saturate1_eq.
      pose proof (lg_mono (first_keys Gen_eq_dec (col_gens C)) k st false) as H1.
      destruct (Proofs.base_saturate.lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc N
                  (first_keys Gen_eq_dec (col_gens C)) st false) as [[st2 b]|w]; cbn in H1.
      + rewrite H1. exact (lf_mono _ k st2 b).
      + destruct H1 as [H1|H1]; [left; exact H1 | right; rewrite H1; reflexivity].
    Qed.

    Lemma sat_loop_mono C : forall R R' k st, R <= R' ->
      Rs P (bump k) (sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C N R st)
                    (sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q' sc C N' R' (bump k st)).
    Proof.
      induction R as [|R IH]; intros R' k st HR.
      - rewrite Proofs.base_saturate.sat_loop_zero. left. reflexivity.
      - destruct R' as [|R']; [lia|].
        rewrite !Proofs.base_saturate.sat_loop_succ.
        pose proof (saturate1_mono C k st) as H1.
        destruct (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C N st)
          as [[st2 [|]]|w]; cbn in H1.
        + rewrite H1. bred. apply IH. lia.
        + rewrite H1. reflexivity.
        + destruct H1 as [H1|H1]; [left; exact H1 | right; rewrite H1; reflexivity].
    Qed.
  End Loops.

  Lemma saturate_mono
      (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
      (n m : nat) (sc : SC) (C : collage V Ty En Sym Fk Att Gen Sk Obj) :
    DecMono P d -> n <= m ->
    Rs P (fun x => x) (saturate En_eq_dec Fk_eq_dec Gen_eq_dec d n sc C)
                      (saturate En_eq_dec Fk_eq_dec Gen_eq_dec d m sc C).
  Proof.
    intros HD Hnm. unfold saturate.
    destruct (sat_en_collage sc C) as [Z|w].
    2:{ right. reflexivity. }
    cbv beta iota.
    destruct (d n Z) as [q|why] eqn:Ed.
    - destruct (proj2 (HD n m Z Hnm) q Ed) as (q' & Ed' & HQ). rewrite Ed'.
      assert (E0 : mk_sat_state [] [] [] 0 m = bump (m - n) (mk_sat_state [] [] [] 0 n)).
      { unfold bump. cbn. f_equal. lia. }
      rewrite E0.
      pose proof (sat_loop_mono q q' sc n m (add_mono q q' sc HQ n m Hnm) C
                    (S n) (S m) (m - n) (mk_sat_state [] [] [] 0 n) ltac:(lia)) as H1.
      destruct (sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n (S n)
                  (mk_sat_state [] [] [] 0 n)) as [st|w]; hnf in H1.
      + rewrite H1. reflexivity.
      + destruct H1 as [H1|H1]; [left; exact H1 | right; rewrite H1; reflexivity].
    - destruct (P (d_undecided why)) eqn:EP.
      + right. rewrite (proj1 (HD n m Z Hnm) why Ed EP). reflexivity.
      + left. change (fzr P why = true). unfold fzr. rewrite EP. reflexivity.
  Qed.

  Lemma saturate_inst_mono
      (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
      (n m : nat) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) :
    DecMono P d -> n <= m ->
    Rs P (fun x => x) (saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d n I)
                      (saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d m I).
  Proof. intros. unfold saturate_inst. apply saturate_mono; assumption. Qed.
End SatMono.

(* ------------------------------------------------------------------ *)
(* The Pi pipeline: a simulation relation on pi_run.                   *)
(* ------------------------------------------------------------------ *)

(* Stops that more fuel may turn into something else: a fuzzy reason. *)
Definition pi_fz (P : decide_answer -> bool) {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (w : pi_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls) : bool :=
  match w with
  | pis_inst_sat s => sat_fz P s
  | pis_repr _ (rs_sat s) => sat_fz P s
  | pis_talg _ (ta_sat s) => sat_fz P s
  | pis_fix_undecided _ _ _ why => fzr P why
  | pis_list_undecided _ _ why => fzr P why
  | pis_list_out_of_steps => true
  | pis_fk_undecided _ _ why => fzr P why
  | pis_check _ (tce_undecided _ _ _ why) => fzr P why
  | _ => false
  end.

Definition Rr (P : decide_answer -> bool) {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A : Type}
    (r r' : pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A) : Prop :=
  match r with
  | pi_ok a => r' = pi_ok a
  | pi_fail w => pi_fz P w = true \/ r' = pi_fail w
  end.

Lemma Rr_refl (P : decide_answer -> bool) {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A : Type} (r : pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A) :
  Rr P r r.
Proof. destruct r as [a|w]; hnf; [reflexivity | right; reflexivity]. Qed.

Lemma Rr_bind (P : decide_answer -> bool) {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
    (r r' : pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A) (f f' : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B) :
  Rr P r r' -> (forall a, Rr P (f a) (f' a)) -> Rr P (pi_bind r f) (pi_bind r' f').
Proof.
  intros H1 H2. destruct r as [a|w]; hnf in H1.
  - rewrite H1. exact (H2 a).
  - destruct H1 as [H1|H1].
    + hnf. left. exact H1.
    + rewrite H1. hnf. right. reflexivity.
Qed.

Lemma Rr_map (P : decide_answer -> bool) {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
    (f f' : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B) (l : list A) :
  (forall a, In a l -> Rr P (f a) (f' a)) -> Rr P (pi_map f l) (pi_map f' l).
Proof.
  induction l as [|a l IH]; intro H.
  - hnf. reflexivity.
  - cbn [pi_map].
    pose proof (H a (or_introl eq_refl)) as Ha.
    destruct (f a) as [b|w]; hnf in Ha.
    + rewrite Ha.
      pose proof (IH (fun x Hx => H x (or_intror Hx))) as Hl.
      destruct (pi_map f l) as [bs|w]; hnf in Hl.
      * rewrite Hl. hnf. reflexivity.
      * destruct Hl as [Hl|Hl]; [hnf; left; exact Hl | rewrite Hl; hnf; right; reflexivity].
    + destruct Ha as [Ha|Ha]; [hnf; left; exact Ha | rewrite Ha; hnf; right; reflexivity].
Qed.

Lemma pi_fz_settled {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type} (w : pi_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls) :
  pi_fz answer_settled w = pi_stop_out_of_steps w.
Proof.
  destruct w; unfold pi_fz, pi_stop_out_of_steps, sat_fz, fzr, sat_stop_out_of_steps,
    repr_stop_out_of_steps, talg_stop_out_of_steps, tfc_error_out_of_steps,
    answer_settled, reason_out_of_steps;
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
  reflexivity.
Qed.

Lemma keeps_DecMono {V Ty En Sym Fk Att Gen Sk Obj Th : Type}
    (d : decider V Ty En Sym Fk Att Gen Sk Obj Th) :
  decider_keeps_decided d -> DecMono answer_decided d.
Proof.
  intros H n m th Hnm. split.
  - intros why _ Hp. exfalso. exact (diff_false_true Hp).
  - intros q Hq. destruct (H n m th q Hnm Hq) as (q' & E & A).
    exists q'. split; [exact E | exact A].
Qed.

Lemma says_DecMono {V Ty En Sym Fk Att Gen Sk Obj Th : Type}
    (d : decider V Ty En Sym Fk Att Gen Sk Obj Th) :
  decider_says_so d -> DecMono answer_settled d.
Proof.
  intros H n m th Hnm. destruct (H n m th Hnm) as [H1 H2]. split.
  - intros why E Hp. apply H1; [exact E|].
    destruct why; first [reflexivity | exfalso; exact (diff_false_true Hp)].
  - intros q Hq. destruct (H2 q Hq) as (q' & E & A).
    exists q'. split; [exact E | exact A].
Qed.

(* Asking a "not quite" decider through delta's translation. *)
Lemma dq_mono {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (P : decide_answer -> bool)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (q q' : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj) :
  agreeQ P q q' ->
  agreeQ P (delta_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              V_eq_dec Fk1_eq_dec Att1_eq_dec M J q)
           (delta_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              V_eq_dec Fk1_eq_dec Att1_eq_dec M J q').
Proof.
  intros H c l r. unfold delta_question. cbv beta.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
  intro Hp; first [reflexivity | exact (H _ _ _ Hp)].
Qed.

Ltac dnask :=
  match goal with
  | |- context [match ?x with _ => _ end] =>
      lazymatch x with
      | ask _ _ _ _ => fail
      | _ => destruct x
      end
  end.

(* The transform check: same verdict, or it stopped on a fuzzy "did not decide". *)
Section TfcMono.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
  Variable P : decide_answer -> bool.
  Variable HPe : P d_equal = true.
  Variable HPn : P d_not_equal = true.
  Variables dp dp' : built V Ty En Sym Fk Att Gen2 Sk2 Obj.
  Variable HB : agreeB P dp dp'.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable En_eq_dec   : forall x y : En,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.

  Local Notation P2one := (tfc_pass2_one (Cls:=Cls) java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
     Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec).
  Local Notation P2 := (tfc_pass2 (Cls:=Cls) java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
     Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec).
  Local Notation P1 := (tfc_pass1 (Cls:=Cls) java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
     Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec).
  Local Notation CHK := (tf_eqs_check (Cls:=Cls) java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
     Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec).

  Lemma pass2_one_mono T e :
    P2one dp' T e = P2one dp T e \/
    exists l r why, P2one dp T e = Some (tce_undecided e l r why) /\ fzr P why = true.
  Proof.
    unfold tfc_pass2_one, tfc_ask.
    repeat dnask.
    all: try (left; reflexivity).
    all: match goal with
         | |- context [ask dp [] ?l ?r] =>
             destruct (agree_cases P HPe HPn _ _ HB [] l r) as [E|(why & E & F)];
             rewrite E;
             [left; reflexivity
             | right; exists l, r, why; split; [reflexivity | exact F]]
         end.
  Qed.

  Lemma pass2_mono T l :
    P2 dp' T l = P2 dp T l \/
    exists e l0 r why, P2 dp T l = Some (tce_undecided e l0 r why) /\ fzr P why = true.
  Proof.
    induction l as [|e l IH]; [left; reflexivity|].
    cbn [tfc_pass2].
    destruct (pass2_one_mono T e) as [E|(l0 & r & why & E & F)].
    - rewrite E. destruct (P2one dp T e) as [err|]; [left; reflexivity | exact IH].
    - rewrite E. right. exists e, l0, r, why. split; [reflexivity | exact F].
  Qed.

  Lemma eqs_check_mono dv T :
    CHK dv dp' T = CHK dv dp T \/
    exists e l r why, CHK dv dp T = tfc_bad (tce_undecided e l r why) /\ fzr P why = true.
  Proof.
    unfold tf_eqs_check.
    destruct (P1 T (inst_eqs (tf_src T))) as [err|]; [left; reflexivity|].
    destruct dv; [left; reflexivity|].
    destruct (pass2_mono T (inst_eqs (tf_src T))) as [E|(e & l & r & why & E & F)];
      rewrite E;
      [left; reflexivity | right; exists e, l, r, why; split; [reflexivity | exact F]].
  Qed.
End TfcMono.

Section PiMono.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable cls_enum : Cls -> option (list Obj).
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
  Variable P : decide_answer -> bool.
  Variable HPe : P d_equal = true.
  Variable HPn : P d_not_equal = true.

  Local Notation dpI := (built V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Notation SEEN := (pi_seen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation ADDALL := (pi_add_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation ADDTO := (pi_add_to V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec).
  Local Notation ADDJAVA := (pi_add_java V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec).
  Local Notation ADDGENS := (pi_add_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec).
  Local Notation ROUND := (pi_round V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec).
  Local Notation ROUNDS := (pi_rounds V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec).
  Local Notation VALUES := (pi_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec Sym_eq_dec En1_eq_dec Att1_eq_dec Sk_eq_dec).
  Local Notation FIXASK := (pi_fix_ask V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec En1_eq_dec).
  Local Notation SEARCH := (pi_fix_search V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                              Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec).
  Local Notation PLAN := (pi_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                              Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec).
  Local Notation PREP := (pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec).
  Local Notation PARTOF := (pi_part_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                              En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
  Local Notation ELEMS := (pi_elems V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                              En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
  Local Notation KEEP := (pi_keep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                              En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
  Local Notation FKTABLE := (pi_fk_table V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec).
  Local Notation FKONE := (pi_fk_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec).
  Local Notation INDEX := (pi_index V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls En1_eq_dec Att2_eq_dec).
  Local Notation NULLS := (pi_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Att2_eq_dec).
  Local Notation OFT := (pi_of_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
                           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                           Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation INST := (pi_inst (Cls:=Cls) java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
                           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                           Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Section Dp.
    Variables dp dp' : dpI.
    Variable HB : agreeB P dp dp'.

    Lemma seen_mono u l : Rr P (SEEN dp u l) (SEEN dp' u l).
    Proof.
      induction l as [|v l IH].
      - apply Rr_refl.
      - cbn [pi_seen].
        destruct (agree_cases P HPe HPn _ _ HB [] u v) as [E|(why & E & F)];
          rewrite E.
        + destruct (ask dp [] u v); [apply Rr_refl | exact IH | apply Rr_refl].
        + hnf. left. exact F.
    Qed.

    Lemma add_all_mono us : forall l ch, Rr P (ADDALL dp us l ch) (ADDALL dp' us l ch).
    Proof.
      induction us as [|u us IH]; intros l ch.
      - apply Rr_refl.
      - cbn [pi_add_all]. apply Rr_bind; [apply seen_mono|].
        intros [|]; cbv beta iota; apply IH.
    Qed.

    Lemma add_to_mono ty us vs : Rr P (ADDTO dp ty us vs) (ADDTO dp' ty us vs).
    Proof.
      unfold pi_add_to. apply Rr_bind; [apply Rr_refl|]. intro l. cbv beta.
      apply Rr_bind; [apply add_all_mono|]. intro. apply Rr_refl.
    Qed.

    Lemma add_java_mono js : forall vs, Rr P (ADDJAVA dp js vs) (ADDJAVA dp' js vs).
    Proof.
      induction js as [|[o ty] js IH]; intro vs; cbn [pi_add_java]; [apply Rr_refl|].
      apply Rr_bind; [apply add_to_mono|]. intro vc. cbv beta. apply IH.
    Qed.

    Lemma add_gens_mono IT gs : forall vs, Rr P (ADDGENS dp IT gs vs) (ADDGENS dp' IT gs vs).
    Proof.
      induction gs as [|[g ty] gs IH]; intro vs; cbn [pi_add_gens]; [apply Rr_refl|].
      apply Rr_bind; [apply Rr_refl|]. intro u. cbv beta.
      apply Rr_bind; [apply add_to_mono|]. intro vc. cbv beta. apply IH.
    Qed.

    Lemma round_mono syms : forall vs ch, Rr P (ROUND dp syms vs ch) (ROUND dp' syms vs ch).
    Proof.
      induction syms as [|[f [args ty]] syms IH]; intros vs ch; cbn [pi_round];
        [apply Rr_refl|].
      apply Rr_bind; [apply Rr_refl|]. intro ls. cbv beta.
      apply Rr_bind; [apply add_to_mono|]. intro vc. cbv beta. apply IH.
    Qed.

    Lemma rounds_mono syms : forall N N' vs, N <= N' ->
      Rr P (ROUNDS dp syms N vs) (ROUNDS dp' syms N' vs).
    Proof.
      intro N. induction N as [|N IH]; intros N' vs HN.
      - cbn [pi_rounds]. hnf. left. reflexivity.
      - destruct N' as [|N']; [lia|]. cbn [pi_rounds].
        apply Rr_bind; [apply round_mono|].
        intros [vs2 [|]]; cbn [fst snd]; [apply IH; lia | apply Rr_refl].
    Qed.

    Lemma values_mono fuel fuel' IP IT js : fuel <= fuel' ->
      Rr P (VALUES fuel IP IT dp js) (VALUES fuel' IP IT dp' js).
    Proof.
      intro Hf. unfold pi_values. cbv zeta.
      apply Rr_bind; [apply add_java_mono|]. intro vs1. cbv beta.
      apply Rr_bind; [apply add_gens_mono|]. intro vs2. cbv beta.
      apply rounds_mono. exact Hf.
    Qed.

    Lemma keep_mono t T : Rr P (KEEP t dp T) (KEEP t dp' T).
    Proof.
      unfold pi_keep.
      destruct (eqs_check_mono P HPe HPn dp dp' HB java_tys obj_test V_eq_dec Ty_eq_dec
                  En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec)
                  (pi_ygen_eq_dec Att2_eq_dec) Gen_eq_dec Sk_eq_dec false T)
        as [E|(e & l & r & why & E & F)].
      - rewrite E. apply Rr_refl.
      - rewrite E. hnf. left. exact F.
    Qed.

    Lemma elems_mono t D IP IT pl cs :
      Rr P (ELEMS t dp D IP IT pl cs) (ELEMS t dp' D IP IT pl cs).
    Proof.
      induction cs as [|[a ch] cs IH]; cbn [pi_elems]; [apply Rr_refl|].
      apply Rr_bind; [apply Rr_refl|]. intro T. cbv beta.
      apply Rr_bind; [apply keep_mono|]. intro kp. cbv beta.
      apply Rr_bind; [exact IH|]. intro. apply Rr_refl.
    Qed.

    Lemma part_of_mono IP IT vs tp : Rr P (PARTOF IP IT dp vs tp) (PARTOF IP IT dp' vs tp).
    Proof.
      unfold pi_part_of. cbv zeta.
      apply Rr_bind; [apply Rr_refl|]. intro ncs. cbv beta.
      apply Rr_bind; [apply elems_mono|]. intro. apply Rr_refl.
    Qed.

    Lemma nulls_mono t fk bt want : Rr P (NULLS t fk dp bt want) (NULLS t fk dp' bt want).
    Proof.
      induction want as [|[g v] want IH]; cbn [pi_nulls_agree]; [apply Rr_refl|].
      dnask; cbv beta iota; [|apply Rr_refl].
      match goal with
      | |- context [ask dp [] ?l ?r] =>
          destruct (agree_cases P HPe HPn _ _ HB [] l r) as [E|(why & E & F)];
          rewrite E;
          [destruct (ask dp [] l r); [exact IH | apply Rr_refl | apply Rr_refl]
          | hnf; left; exact F]
      end.
    Qed.

    Lemma index_mono t fk a want es : forall n,
      Rr P (INDEX t fk dp a want es n) (INDEX t fk dp' a want es n).
    Proof.
      induction es as [|e es IH]; intro n; cbn [pi_index]; [apply Rr_refl|].
      dnask; cbv beta iota.
      - apply Rr_bind; [apply nulls_mono|].
        intros [|]; cbv beta iota; [apply Rr_refl | apply IH].
      - apply IH.
    Qed.

    Lemma fk_one_mono parts Pt j alpha p :
      Rr P (FKONE dp parts Pt j alpha p) (FKONE dp' parts Pt j alpha p).
    Proof.
      unfold pi_fk_one. cbv zeta.
      dnask; cbv beta iota; [|apply Rr_refl].
      apply Rr_bind; [apply Rr_refl|]. intro a0. cbv beta.
      apply Rr_bind; [apply Rr_refl|]. intro want. cbv beta.
      apply Rr_bind; [apply index_mono|]. intro. apply Rr_refl.
    Qed.

    Lemma fk_table_mono M parts : Rr P (FKTABLE dp M parts) (FKTABLE dp' M parts).
    Proof.
      unfold pi_fk_table. apply Rr_bind; [|intro; apply Rr_refl].
      apply Rr_map. intros Pt _. cbv beta.
      apply Rr_map. intros ja _. cbv beta.
      apply Rr_bind; [|intro; apply Rr_refl].
      apply Rr_map. intros p _. apply fk_one_mono.
    Qed.
  End Dp.

  Section Q.
    Variables q q' : question_fn V Ty En1 Sym Fk1 Att1 (delta_row En1)
                       (talg_gen Empty_set Att2) Obj.
    Variable HQ : agreeQ P q q'.

    Lemma fix_ask_mono t g ty ts : Rr P (FIXASK t q g ty ts) (FIXASK t q' g ty ts).
    Proof.
      induction ts as [|[s so] ts IH]; cbn [pi_fix_ask]; [apply Rr_refl|].
      match goal with |- context [if ?b then _ else _] => destruct b end; [|exact IH].
      match goal with
      | |- context [q [] ?l ?r] =>
          destruct (agree_cases P HPe HPn _ _ HQ [] l r) as [E|(why & E & F)];
          rewrite E;
          [destruct (q [] l r); [apply Rr_refl | exact IH | apply Rr_refl]
          | hnf; left; exact F]
      end.
    Qed.

    Lemma search_mono t D g ty n : forall l,
      Rr P (SEARCH t q D g ty n l) (SEARCH t q' D g ty n l).
    Proof.
      induction n as [|n IH]; intro l; cbn [pi_fix_search]; [apply Rr_refl|].
      cbv zeta. apply Rr_bind; [apply fix_ask_mono|].
      intros [s|]; cbv beta iota; [apply Rr_refl | apply IH].
    Qed.

    Lemma plan_mono t size D : Rr P (PLAN t q size D) (PLAN t q' size D).
    Proof.
      unfold pi_plan. apply Rr_map. intros p _. cbv beta.
      apply Rr_bind; [apply search_mono|]. intro. apply Rr_refl.
    Qed.
  End Q.

  Lemma prep_mono dY n m size M t :
    DecMono P dY -> n <= m -> Rr P (PREP dY n size M t) (PREP dY m size M t).
  Proof.
    intros HD Hnm. unfold pi_prep. cbv zeta. unfold repr_tables.
    match goal with |- context [in_dec ?a ?b ?c] => destruct (in_dec a b c) end;
      cbv beta iota; [|apply Rr_refl].
    match goal with
    | |- context [saturate_inst ?e1 ?e2 ?e3 dY n ?I] =>
        assert (HS : Rs P (fun x => x) (saturate_inst e1 e2 e3 dY n I)
                                       (saturate_inst e1 e2 e3 dY m I))
          by (apply saturate_inst_mono; assumption);
        destruct (saturate_inst e1 e2 e3 dY n I) as [YT|w]; hnf in HS
    end.
    - rewrite HS. cbv beta iota.
      dnask; cbv beta iota; [|apply Rr_refl].
      dnask; cbv beta iota; [|apply Rr_refl].
      apply Rr_bind; [|intro; apply Rr_refl].
      apply plan_mono. apply dq_mono. apply DecMono_agreeB; assumption.
    - destruct HS as [HS|HS].
      + hnf. left. exact HS.
      + rewrite HS. cbv beta iota. apply Rr_refl.
  Qed.

  Lemma oft_mono dI dY n m size M IP IT :
    DecMono P dI -> DecMono P dY -> n <= m ->
    Rr P (OFT dI dY n size M IP IT) (OFT dI dY m size M IP IT).
  Proof.
    intros HDI HDY Hnm. unfold pi_of_tables. cbv zeta.
    apply Rr_bind.
    { apply Rr_map. intros t _. cbv beta.
      apply Rr_bind; [apply prep_mono; assumption | intro; apply Rr_refl]. }
    intro pres. cbv beta. apply Rr_bind; [apply Rr_refl|]. intro js. cbv beta.
    assert (HB : agreeB P (dI n (pi_dec_collage IP js)) (dI m (pi_dec_collage IP js)))
      by (apply DecMono_agreeB; assumption).
    apply Rr_bind.
    { match goal with |- context [if ?b then _ else _] => destruct b end.
      - apply Rr_bind; [apply values_mono; assumption | intro; apply Rr_refl].
      - apply Rr_refl. }
    intro ovs. cbv beta.
    apply Rr_bind.
    { apply Rr_map. intros tp _. apply part_of_mono. exact HB. }
    intro parts. cbv beta.
    apply Rr_bind; [apply fk_table_mono; exact HB|]. intro fks. cbv beta.
    apply Rr_bind; [apply Rr_refl|]. intro. apply Rr_refl.
  Qed.

  Lemma inst_mono dI dY n m size M IP :
    DecMono P dI -> DecMono P dY -> n <= m ->
    Rr P (INST dI dY n size M IP) (INST dI dY m size M IP).
  Proof.
    intros HDI HDY Hnm. unfold pi_inst.
    match goal with
    | |- context [saturate_inst ?e1 ?e2 ?e3 dI n ?I] =>
        assert (HS : Rs P (fun x => x) (saturate_inst e1 e2 e3 dI n I)
                                       (saturate_inst e1 e2 e3 dI m I))
          by (apply saturate_inst_mono; assumption);
        destruct (saturate_inst e1 e2 e3 dI n I) as [IT|w]; hnf in HS
    end.
    - rewrite HS. cbv beta iota. apply oft_mono; assumption.
    - destruct HS as [HS|HS].
      + hnf. left. exact HS.
      + rewrite HS. cbv beta iota. apply Rr_refl.
  Qed.
End PiMono.

(* ------------------------------------------------------------------ *)
(* The two statements about more fuel.                                 *)
(* ------------------------------------------------------------------ *)

Lemma pi_more_fuel_same_answer_proof : pi_more_fuel_same_answer.
Proof.
  unfold pi_more_fuel_same_answer.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY n m size M IP o
    HdI HdY Hnm.
  match goal with |- ?A = _ -> ?B = _ => assert (R : Rr answer_decided A B) end.
  { apply inst_mono;
      first [reflexivity | apply keeps_DecMono; assumption | assumption]. }
  intro H. rewrite H in R. exact R.
Qed.

Lemma pi_says_so_when_out_of_steps_proof : pi_says_so_when_out_of_steps.
Proof.
  unfold pi_says_so_when_out_of_steps.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY n m size M IP w
    HdI HdY Hnm.
  match goal with |- ?A = _ -> _ -> ?B = _ => assert (R : Rr answer_settled A B) end.
  { apply inst_mono;
      first [reflexivity | apply says_DecMono; assumption | assumption]. }
  intros H Hw. rewrite H in R. hnf in R. rewrite pi_fz_settled in R.
  destruct R as [R|R]; [rewrite Hw in R; discriminate R | exact R].
Qed.
