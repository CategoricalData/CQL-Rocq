(* Step ecl_s_read of eval_comp_law (see Proofs/eval_comp_law_iface.v).
   The rows of the read-back tables T2 at e' are the numbers of o1's rows
   at e'; numbering is total and one to one on o1's rows.
   Plan. (1) ens_shape: in a finished ev_ens, every row of an entry has the
   entry's entity, and two entries with the same entity are equal (both are
   the result of the same deterministic step). (2) list lemmas on ecl_index
   and ecl_number. (3) unfold ecl_read: T2's rows are ecl_numbered o1. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Proofs.eval_comp_law_iface Proofs.eval_comp_law_loop
  Proofs.eval_types Proofs.base_saturate.
Module E := Spec.eval_inst.
Set Warnings "-register-all".

Section ReadList.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).

Local Abbreviation row := (E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation RD := (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
Local Abbreviation IDX := (ecl_index V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

Lemma ecl_read_s_index_spec (r : row) (l : list row) :
  forall i j, IDX r l i = Some j -> i <= j /\ nth_error l (j - i) = Some r.
Proof.
  induction l as [|s l IH]; intros i j H; cbn in H; [discriminate|].
  destruct (RD r s) as [E|N].
  - injection H as <-. split; [apply Nat.le_refl|].
    rewrite Nat.sub_diag. cbn. rewrite E. reflexivity.
  - destruct (IH _ _ H) as [Hle Hn]. split; [lia|].
    replace (j - i) with (S (j - S i)) by lia. cbn. exact Hn.
Qed.

Lemma ecl_read_s_index_total (r : row) (l : list row) :
  In r l -> forall i, exists j, IDX r l i = Some j.
Proof.
  induction l as [|s l IH]; intros Hin i; [destruct Hin|]. cbn.
  destruct (RD r s) as [E|N]; [eexists; reflexivity|].
  apply IH. destruct Hin as [<-|Hin]; [exfalso; apply N; reflexivity | exact Hin].
Qed.

Lemma ecl_read_s_index_inj (r s : row) (l : list row) j :
  IDX r l 0 = Some j -> IDX s l 0 = Some j -> r = s.
Proof.
  intros H1 H2.
  destruct (ecl_read_s_index_spec _ _ _ _ H1) as [_ N1].
  destruct (ecl_read_s_index_spec _ _ _ _ H2) as [_ N2].
  rewrite N1 in N2. injection N2 as ->. reflexivity.
Qed.

Lemma ecl_read_s_number_iff (all : list row) (l : list row) :
  forall i j r,
  In (j, r) (ecl_number V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec all l i) <->
  exists k, nth_error l k = Some r /\ j = i + k /\ IDX r all 0 = Some j.
Proof.
  induction l as [|s l IH]; intros i j r.
  - cbn. split; [intros []|]. intros [k [Hk _]]. destruct k; discriminate.
  - cbn [ecl_number].
    destruct (IDX s all 0) as [j0|] eqn:Ei.
    + destruct (Nat.eqb i j0) eqn:Eq.
      * apply Nat.eqb_eq in Eq. subst j0. cbn. split.
        -- intros [H|H].
           ++ injection H as <- <-. exists 0. refine (conj _ (conj _ _)); [reflexivity|lia|first [exact Ei | (rewrite Nat.add_0_r; exact Ei)]].
           ++ apply IH in H as [k [Hk [Hj Hid]]]. exists (S k). cbn.
              repeat split; [exact Hk|lia|exact Hid].
        -- intros [k [Hk [Hj Hid]]]. destruct k as [|k].
           ++ cbn in Hk. injection Hk as <-. left. rewrite Hj. f_equal; lia.
           ++ right. apply IH. exists k. cbn in Hk. repeat split; [exact Hk|lia|exact Hid].
      * apply Nat.eqb_neq in Eq. split.
        -- intros H. apply IH in H as [k [Hk [Hj Hid]]]. exists (S k). cbn.
           repeat split; [exact Hk|lia|exact Hid].
        -- intros [k [Hk [Hj Hid]]]. destruct k as [|k].
           ++ cbn in Hk. injection Hk as <-. exfalso. apply Eq.
              rewrite Ei in Hid. injection Hid as Hid. lia.
           ++ apply IH. exists k. cbn in Hk. repeat split; [exact Hk|lia|exact Hid].
    + split.
      * intros H. apply IH in H as [k [Hk [Hj Hid]]]. exists (S k). cbn.
        repeat split; [exact Hk|lia|exact Hid].
      * intros [k [Hk [Hj Hid]]]. destruct k as [|k].
        -- cbn in Hk. injection Hk as <-. rewrite Ei in Hid. discriminate.
        -- apply IH. exists k. cbn in Hk. repeat split; [exact Hk|lia|exact Hid].
Qed.

End ReadList.

Section EnsShape.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y}).
Context (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).

(* One entry of ev_ens: the entry's key is the entity it was run for. *)
Lemma ecl_read_s_one (Q : rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (e : En2) p :
  (fun e0 => E.ev_bind (E.ev_of_option (q_block_of En2_eq_dec Q e0) (E.es_no_block e0)) (fun b =>
        E.ev_bind (E.ev_block V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec T q e0 b) (fun pr => E.ev_ok (e0, pr)))) e = E.ev_ok p ->
  fst p = e /\ forall r, In r (snd (snd p)) -> E.er_en r = e.
Proof.
  intro Hf. cbn beta in Hf.
  apply Proofs.eval_types.ev_bind_inv in Hf as [b [Hb Hf]]. cbn beta in Hf.
  apply Proofs.eval_types.ev_bind_inv in Hf as [pr [Hpr Hf]]. cbn beta in Hf.
  injection Hf as <-. split; [reflexivity|].
  intros r Hrl. cbn in Hrl.
  unfold E.ev_block in Hpr.
  destruct (E.ev_first_type_var V Ty Sym En1 Fk1 Att1 Obj b) as [[x ty]|] eqn:Hft;
    [discriminate Hpr|].
  apply Proofs.eval_types.ev_bind_inv in Hpr as [rs [Hloop Hpr]]. cbn beta in Hpr.
  injection Hpr as <-. cbn in Hrl.
  refine (Proofs.eval_types.ev_loop_en V_eq_dec En1_eq_dec T q b e _ _ _ _ Hloop _ r Hrl).
  intros t [<-|[]]. reflexivity.
Qed.

Lemma ecl_read_s_ens_shape (Q : rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    ens :
  E.ev_ens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
    En2_eq_dec Q T q = E.ev_ok ens ->
  (forall p, In p ens -> forall r, In r (snd (snd p)) -> E.er_en r = fst p)
  /\ (forall p p', In p ens -> In p' ens -> fst p = fst p' -> p = p').
Proof.
  intro H. unfold E.ev_ens in H. split.
  - intros p Hp r Hr.
    destruct (Proofs.eval_types.ev_map_in _ _ _ H p Hp) as [e [_ Hf]].
    destruct (ecl_read_s_one Q e p Hf) as [H1 H2]. rewrite H1. exact (H2 r Hr).
  - intros p p' Hp Hp' Hk.
    destruct (Proofs.eval_types.ev_map_in _ _ _ H p Hp) as [e [_ Hf]].
    destruct (Proofs.eval_types.ev_map_in _ _ _ H p' Hp') as [e' [_ Hf']].
    destruct (ecl_read_s_one Q e p Hf) as [H1 _].
    destruct (ecl_read_s_one Q e' p' Hf') as [H1' _].
    assert (Eee : e = e') by (rewrite <- H1, <- H1'; exact Hk). rewrite <- Eee in Hf'.
    pose proof (eq_trans (eq_sym Hf) Hf') as E0. injection E0 as E0. exact E0.
Qed.

End EnsShape.

Theorem ecl_s_read_proof : Proofs.eval_comp_law_iface.ecl_s_read.
Proof.
  unfold Proofs.eval_comp_law_iface.ecl_s_read.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls.
  intros V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec.
  intros java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q.
  intros Q1 Q2 Q o o1 T2 A2 o12.
  intros Hq1 Hnm Hok1 Hok2 Hqc He1 He2 He3 Hsks Hsch Hinst Hans Ho Ho1 Hread Ho12.
  (* the ens of o1 *)
  unfold Spec.eval_inst.eval_inst in Ho1.
  apply Proofs.eval_types.ev_bind_inv in Ho1 as [ens [Hens Ho1]]. cbn beta zeta in Ho1.
  apply Proofs.eval_types.ev_bind_inv in Ho1 as [fks [_ Ho1]]. cbn beta zeta in Ho1.
  apply Proofs.eval_types.ev_bind_inv in Ho1 as [atts [_ Ho1]]. cbn beta zeta in Ho1.
  injection Ho1 as Ho1.
  assert (Hevo : evo_ens o1 = ens) by (rewrite <- Ho1; reflexivity).
  destruct (ecl_read_s_ens_shape V_eq_dec En1_eq_dec En2_eq_dec T q Q1 ens Hens)
    as [S1 S2].
  (* the tables *)
  unfold ecl_read, ecl_tables in Hread.
  destruct (ecl_fks V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) as [fks'|e0]
    eqn:Ef; [|discriminate Hread].
  injection Hread as HT2 _.
  assert (HR2 : sat_rows T2 = map (fun p => (fst p, (E.er_en (snd p), (t_gen (snd p) : term V Ty Sym Fk2 Att2 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj)))) (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1))
    by (rewrite <- HT2; reflexivity).
  set (all := ecl_rows o1).
  assert (Hall : all = concat (map (fun p => snd (snd p)) ens))
    by (unfold all, ecl_rows; rewrite Hevo; reflexivity).
  assert (Hview : forall e', vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec o1) e'
      = match key_lookup En2_eq_dec e' ens with Some p => snd p | None => [] end).
  { intro e'. unfold ecl_out_view. cbn. rewrite Hevo. reflexivity. }
  (* membership in a view *)
  assert (Hv : forall e' r, In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec o1) e') ->
      In r all /\ E.er_en r = e').
  { intros e' r Hr. rewrite Hview in Hr.
    destruct (key_lookup En2_eq_dec e' ens) as [p0|] eqn:Ek; [|destruct Hr].
    apply Proofs.base_saturate.key_lookup_in in Ek.
    split.
    - rewrite Hall. apply in_concat. exists (snd p0). split.
      + apply in_map_iff. exists (e', p0). split; [reflexivity|exact Ek].
      + exact Hr.
    - exact (S1 _ Ek r Hr). }
  assert (Hnum : forall j r, In (j, r) (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)
      <-> In r all /\ ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
            Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 r = Some j).
  { intros j r. unfold ecl_numbered, ecl_row_id.
    fold all.
    rewrite (ecl_read_s_number_iff V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec all all 0 j r).
    split.
    - intros [k [Hk [Hj Hid]]]. split; [exact (nth_error_In _ _ Hk)|exact Hid].
    - intros [Hin Hid]. exists j.
      destruct (ecl_read_s_index_spec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec r all 0 j Hid)
        as [_ Hn].
      rewrite Nat.sub_0_r in Hn. refine (conj _ (conj _ _)); [exact Hn|reflexivity|exact Hid]. }
  assert (Hv2 : forall e' r, In r all -> E.er_en r = e' ->
      In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec o1) e')).
  { intros e' r Hr Hen. rewrite Hall in Hr. apply in_concat in Hr as [l [Hl Hrl]].
    apply in_map_iff in Hl as [p [<- Hp]].
    assert (Ep : fst p = e') by (rewrite <- Hen; symmetry; exact (S1 p Hp r Hrl)).
    destruct (Proofs.base_saturate.key_lookup_has _ _ En2_eq_dec e' ens (snd p))
      as [p0 Hk]; [rewrite <- Ep; destruct p; exact Hp|].
    assert (Hp0 := Proofs.base_saturate.key_lookup_in _ _ En2_eq_dec _ _ _ Hk).
    assert (Epp : p = (e', p0)).
    { apply S2; [exact Hp|exact Hp0|]. cbn. exact Ep. }
    subst p. cbn in Hrl.
    rewrite Hview, Hk. exact Hrl. }
  assert (Hsat : forall e' j, In j (sat_en En2_eq_dec T2 e') <->
      exists r, In (j, r) (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)
      /\ E.er_en r = e').
  { intros e' j. unfold sat_en, rows_of. rewrite HR2.
    rewrite in_map_iff. split.
    - intros [[j' x] [Ej Hin]]. cbn in Ej. subst j'.
      apply in_map_iff in Hin as [[jj [en tm]] [Ex Hin]]. cbn in Ex.
      injection Ex as <- <-.
      apply filter_In in Hin as [Hin Hf].
      apply in_map_iff in Hin as [[j3 r] [Er Hin]].
      cbn in Er. injection Er as <- <- <-. cbn in Hf.
      destruct (En2_eq_dec (E.er_en r) e') as [Een|]; [|discriminate Hf].
      exists r. split; assumption.
    - intros [r [Hin Hen]].
      exists (j, t_gen r). split; [reflexivity|].
      apply in_map_iff. exists (j, (E.er_en r, t_gen r)). split; [reflexivity|].
      apply filter_In. split.
      + apply in_map_iff. exists (j, r). split; [reflexivity|exact Hin].
      + cbn. destruct (En2_eq_dec (E.er_en r) e') as [|N]; [reflexivity|exfalso; apply N; exact Hen]. }
  refine (conj _ (conj _ (conj _ _))).
  - intros e' j. rewrite Hsat. split.
    + intros [r [Hin Hen]]. apply Hnum in Hin as [Hr Hid].
      exists r. split; [exact (Hv2 _ _ Hr Hen)|exact Hid].
    + intros [r [Hr Hid]]. destruct (Hv _ _ Hr) as [Hin Hen].
      exists r. split; [apply Hnum; split; assumption|exact Hen].
  - intros e' r Hr. exact (proj1 (Hv _ _ Hr)).
  - intros r Hr.
    destruct (ecl_read_s_index_total V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec r all Hr 0) as [j Hj].
    exists j. exact Hj.
  - intros r s Hr Hs Eid.
    destruct (ecl_read_s_index_total V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec r all Hr 0) as [j Hj].
    refine (ecl_read_s_index_inj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec r s all j Hj _).
    rewrite <- Hj. symmetry. exact Eid.
Qed.

Print Assumptions ecl_s_read_proof.
