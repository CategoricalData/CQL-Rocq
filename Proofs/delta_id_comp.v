(* Proofs for piece delta-id-comp. Statements: Spec/delta_id_comp.v.
   delta_id_iso_proof and delta_comp_iso_proof are both proved
   (Qed; Print Assumptions: closed under the global context). *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_map_id Spec.base_map_comp Spec.delta_inst
  Spec.delta_id_comp Proofs.delta_inst_valid Proofs.base_map_id Proofs.base_saturate_correct.
From CqlCoq Require Proofs.base_term_type Proofs.base_map_comp Proofs.base_talg
  Proofs.base_term Spec.base_transform_shape Spec.base_mapping_eqs Spec.base_term_type.
Set Warnings "-register-all".

(* A map of a list of total successes is a success of the mapped list. *)
Section Helpers.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Local Abbreviation DR := (delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  Lemma dl_map_in_pointwise {X Y : Type} (f : X -> DR Y) (g : X -> Y) (l : list X) :
    (forall x, In x l -> f x = dl_ok (g x)) ->
    dl_map f l = dl_ok (map g l).
  Proof.
    induction l as [|x l IH]; intro H; cbn.
    - reflexivity.
    - rewrite (H x (or_introl eq_refl)).
      rewrite (IH (fun y Hy => H y (or_intror Hy))).
      reflexivity.
  Qed.
End Helpers.

(* The identity: entity membership and the rows of one entity. *)
Section IdRows.
  Context {V Ty Sym En Fk Att Gen Sk Obj : Type}.
  Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
  Context (v : V) (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj).
  Context (J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj).

  Lemma mem_in_true {X : Type} (dec : forall x y : X, {x = y} + {x <> y})
      (x : X) (l : list X) :
    In x l -> @Spec.base_term_type.mem_dec X dec x l = true.
  Proof.
    induction l as [|y l IH]; intro H; [contradiction|].
    cbn [Spec.base_term_type.mem_dec].
    destruct (dec x y) as [->|Hn]; [reflexivity|].
    destruct H as [E|H]; [exfalso; apply Hn; symmetry; exact E|].
    apply IH; exact H.
  Qed.

  Lemma map_id_en_in (e : En) :
    In e (Spec.base_schema.sch_ens S) ->
    Spec.base_mapping.map_en_img En_eq_dec (map_id v S) e = Some e.
  Proof.
    intro He. rewrite (map_id_en_img_proof V Ty En Sym Fk Att Obj En_eq_dec v S e).
    rewrite (mem_in_true En_eq_dec e (Spec.base_schema.sch_ens S) He). reflexivity.
  Qed.

  Lemma delta_en_id (e : En) :
    In e (Spec.base_schema.sch_ens S) ->
    Spec.delta_inst.delta_en V Ty Sym En Fk Att En Fk Att Gen Sk Obj
      En_eq_dec En_eq_dec (map_id v S) J e
    = dl_ok (map (fun x => (e, x)) (Spec.base_saturate.sat_en En_eq_dec J e)).
  Proof.
    intro He. unfold Spec.delta_inst.delta_en.
    rewrite (map_id_en_in e He). reflexivity.
  Qed.

End IdRows.

(* Delta along the identity: the output's rows, in order. *)
Section IdDelta.
  Context {V Ty Sym En Fk Att Gen Sk Obj : Type}.
  Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
          (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
          (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
          (En_eq_dec : forall x y : En, {x = y} + {x <> y})
          (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
          (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
          (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
          (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
          (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).
  Context (v : V) (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj).
  Context (J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj).
  Context (A : Spec.base_talg.talg V Ty Sym Sk Att Obj).
  Context (o : Spec.delta_inst.delta_out V Ty Sym En Fk Att Sk Att Obj).

  Lemma delta_inst_rows_id :
    Spec.delta_inst.delta_inst V Ty Sym En Fk Att En Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec
      En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (map_id v S) J A = Spec.delta_inst.dl_ok o ->
    Spec.delta_inst.dlo_rows o
    = concat (map (fun e => map (fun x => ((e, x), e))
                              (Spec.base_saturate.sat_en En_eq_dec J e))
                  (Spec.base_schema.sch_ens S)).
  Proof.
    intro H. unfold Spec.delta_inst.delta_inst, Spec.delta_inst.delta_rows in H.
    unfold dl_bind in H.
    rewrite (dl_map_in_pointwise _ (fun e => map (fun x => ((e, x), e))
              (Spec.base_saturate.sat_en En_eq_dec J e))) in H.
    - cbn [Spec.base_mapping.map_src Spec.base_map_id.map_id] in H.
      repeat match type of H with
        | context [ match dl_map ?f ?l with _ => _ end ] =>
            destruct (dl_map f l) as [?x|?w] eqn:?; cbn in H
        end.
      all: try discriminate.
      injection H as <-. reflexivity.
    - intros e He. unfold dl_bind.
      rewrite (delta_en_id En_eq_dec v S J e He). cbn. rewrite map_map. reflexivity.
  Qed.

  (* The type algebra of Delta along the identity is J's (A). *)
  Lemma delta_inst_talg_id :
    Spec.delta_inst.delta_inst V Ty Sym En Fk Att En Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec
      En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (map_id v S) J A = Spec.delta_inst.dl_ok o ->
    Spec.delta_inst.dlo_talg o = A.
  Proof.
    intro H. unfold Spec.delta_inst.delta_inst, Spec.delta_inst.delta_rows in H.
    unfold dl_bind in H.
    rewrite (dl_map_in_pointwise _ (fun e => map (fun x => ((e, x), e))
              (Spec.base_saturate.sat_en En_eq_dec J e))) in H.
    - cbn [Spec.base_mapping.map_src Spec.base_map_id.map_id] in H.
      repeat match type of H with
        | context [ match dl_map ?f ?l with _ => _ end ] =>
            destruct (dl_map f l) as [?x|?w] eqn:?; cbn in H
        end.
      all: try discriminate.
      injection H as <-. reflexivity.
    - intros e He. unfold dl_bind.
      rewrite (delta_en_id En_eq_dec v S J e He). cbn. rewrite map_map. reflexivity.
  Qed.

End IdDelta.

(* ------------------------------------------------------------------ *)
(* Dedup of rows (dic_first_rows) and the identity law.               *)
(* ------------------------------------------------------------------ *)

Lemma dic_filter_comm {X : Type} (P Q : X -> bool) (l : list X) :
  filter P (filter Q l) = filter Q (filter P l).
Proof.
  induction l as [|a l IH]; [reflexivity|].
  cbn [filter]. destruct (Q a) eqn:EQ; destruct (P a) eqn:EP; cbn [filter];
    rewrite ?EQ, ?EP; try rewrite IH; reflexivity.
Qed.

Lemma dic_filter_id_in {X : Type} (P : X -> bool) (l : list X) :
  (forall x, In x l -> P x = true) -> filter P l = l.
Proof.
  induction l as [|a l IH]; intro H; [reflexivity|].
  cbn [filter]. rewrite (H a (or_introl eq_refl)).
  rewrite (IH (fun y Hy => H y (or_intror Hy))). reflexivity.
Qed.

Lemma dic_filter_nil_in {X : Type} (P : X -> bool) (l : list X) :
  (forall x, In x l -> P x = false) -> filter P l = [].
Proof.
  induction l as [|a l IH]; intro H; [reflexivity|].
  cbn [filter]. rewrite (H a (or_introl eq_refl)).
  apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Section FirstRows.
  Context {En : Type} (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
  Local Abbreviation row := (Spec.delta_inst.delta_row En).

  Lemma dic_row_eqb_iff (r s : row) :
    dic_row_eqb En_eq_dec r s = true <-> r = s.
  Proof.
    unfold dic_row_eqb. destruct (dic_row_eq_dec En_eq_dec r s) as [E|N].
    - split; intro; [exact E|reflexivity].
    - split; intro H; [discriminate|contradiction].
  Qed.

  Lemma dic_fr_in (l : list (row * En)) q :
    In q (dic_first_rows En_eq_dec l) -> In q l.
  Proof.
    induction l as [|p l IH]; cbn [dic_first_rows]; intro H; [contradiction|].
    destruct H as [<-|H]; [left; reflexivity|].
    right. apply filter_In in H as [H _]. apply IH, H.
  Qed.

  Lemma dic_fr_filter_comm (P : row * En -> bool) (l : list (row * En)) :
    (forall p q, In p l -> In q l -> fst p = fst q -> P p = P q) ->
    filter P (dic_first_rows En_eq_dec l)
    = dic_first_rows En_eq_dec (filter P l).
  Proof.
    induction l as [|p l IH]; intro H; [reflexivity|].
    assert (IH' := IH (fun p0 q0 H0 H1 => H p0 q0 (or_intror H0) (or_intror H1))).
    cbn [dic_first_rows filter].
    destruct (P p) eqn:EP.
    - cbn [dic_first_rows filter]. f_equal.
      rewrite dic_filter_comm, IH'. reflexivity.
    - rewrite dic_filter_comm.
      rewrite (dic_filter_id_in
        (fun q => negb (dic_row_eqb En_eq_dec (fst q) (fst p)))
        (filter P (dic_first_rows En_eq_dec l))).
      + exact IH'.
      + intros q Hq. apply filter_In in Hq as [Hq HPq].
        apply dic_fr_in in Hq.
        apply Bool.negb_true_iff.
        destruct (dic_row_eqb En_eq_dec (fst q) (fst p)) eqn:Eb; [|reflexivity].
        apply dic_row_eqb_iff in Eb.
        exfalso. pose proof (H q p (or_intror Hq) (or_introl eq_refl) Eb) as E.
        rewrite HPq in E. rewrite EP in E. discriminate.
  Qed.

  Lemma dic_fr_app_dup (B L : list (row * En)) :
    NoDup (map fst B) ->
    (forall q, In q L -> In (fst q) (map fst B)) ->
    dic_first_rows En_eq_dec (B ++ L) = B.
  Proof.
    revert L. induction B as [|p B IH]; intros L Hnd HL.
    - destruct L as [|q L]; [reflexivity|].
      exfalso. exact (HL q (or_introl eq_refl)).
    - cbn [map] in Hnd. inversion Hnd as [|? ? Hni Hnd']; subst.
      cbn [app dic_first_rows]. f_equal.
      rewrite (dic_fr_filter_comm
        (fun q => negb (dic_row_eqb En_eq_dec (fst q) (fst p))) (B ++ L)).
      + rewrite filter_app.
        rewrite (dic_filter_id_in
          (fun q => negb (dic_row_eqb En_eq_dec (fst q) (fst p))) B).
        * apply IH.
          -- exact Hnd'.
          -- intros q Hq. apply filter_In in Hq as [Hq Hn].
             pose proof (HL q Hq) as Hin. cbn in Hin.
             destruct Hin as [E|Hin]; [|exact Hin].
             exfalso. apply Bool.negb_true_iff in Hn.
             assert (dic_row_eqb En_eq_dec (fst q) (fst p) = true) as Hc.
             { apply dic_row_eqb_iff. symmetry. exact E. }
             rewrite Hc in Hn. discriminate.
        * intros b Hb. apply Bool.negb_true_iff.
          destruct (dic_row_eqb En_eq_dec (fst b) (fst p)) eqn:Eb; [|reflexivity].
          apply dic_row_eqb_iff in Eb. exfalso. apply Hni.
          rewrite <- Eb. apply in_map. exact Hb.
      + intros p0 q0 _ _ E. cbn. rewrite E. reflexivity.
  Qed.
End FirstRows.

Lemma dic_nodup_map_inj {X Y : Type} (f : X -> Y) (l : list X) :
  (forall x y, f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intro Hi. induction l as [|a l IH]; intro H; cbn; [constructor|].
  inversion H; subst. constructor.
  - intro Hin. apply in_map_iff in Hin as [y [Hy Hl]].
    apply Hi in Hy. subst. contradiction.
  - apply IH. assumption.
Qed.

Lemma dic_filter_concat {X : Type} (P : X -> bool) (L : list (list X)) :
  filter P (concat L) = concat (map (filter P) L).
Proof.
  induction L as [|a L IH]; [reflexivity|].
  cbn [concat map]. rewrite filter_app, IH. reflexivity.
Qed.

Section IdBlocks.
  Context {En : Type} (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
  Context (F : En -> list nat).
  Local Abbreviation blk := (fun e : En =>
    map (fun x => (((e, x) : Spec.delta_inst.delta_row En), e)) (F e)).
  Local Abbreviation PE := (fun (e : En) (p : Spec.delta_inst.delta_row En * En) =>
    if En_eq_dec (snd p) e then true else false).

  Lemma dic_blocks_rows (ens : list En) (e : En) :
    In e ens -> NoDup (F e) ->
    map fst (filter (PE e)
      (dic_first_rows En_eq_dec (concat (map blk ens))))
    = map (fun x => (e, x)) (F e).
  Proof.
    intros He Hnd.
    rewrite dic_fr_filter_comm.
    - rewrite dic_filter_concat, map_map.
      (* each block filtered *)
      assert (Hh : forall e', filter (PE e) (blk e')
                = if En_eq_dec e' e then blk e else []).
      { intro e'. destruct (En_eq_dec e' e) as [->|N].
        - apply dic_filter_id_in. intros p Hp.
          apply in_map_iff in Hp as [x [<- _]]. cbn.
          destruct (En_eq_dec e e); [reflexivity|contradiction].
        - apply dic_filter_nil_in. intros p Hp.
          apply in_map_iff in Hp as [x [<- _]]. cbn.
          destruct (En_eq_dec e' e); [contradiction|reflexivity]. }
      assert (Hc : forall ens', In e ens' ->
        exists L, concat (map (fun e' => filter (PE e) (blk e')) ens')
                  = blk e ++ L /\ forall q, In q L -> In q (blk e)).
      { induction ens' as [|e' ens' IH]; intro Hin; [contradiction|].
        cbn [map concat]. rewrite (Hh e').
        destruct (En_eq_dec e' e) as [E|N].
        - subst e'. eexists. split; [reflexivity|].
          intros q Hq. apply in_concat in Hq as [l [Hl Hq]].
          apply in_map_iff in Hl as [e'' [<- _]].
          rewrite (Hh e'') in Hq.
          destruct (En_eq_dec e'' e); [exact Hq|contradiction].
        - destruct Hin as [E|Hin]; [subst; contradiction|].
          destruct (IH Hin) as [L [HL1 HL2]].
          exists L. split; [cbn; exact HL1|exact HL2]. }
      destruct (Hc ens He) as [L [HL1 HL2]].
      rewrite HL1.
      rewrite (dic_fr_app_dup En_eq_dec (blk e) L).
      + rewrite map_map. reflexivity.
      + rewrite map_map. cbn. apply dic_nodup_map_inj.
        * intros x y E. congruence.
        * exact Hnd.
      + intros q Hq. apply HL2 in Hq. exact (in_map fst _ _ Hq).
    - intros p q Hp Hq E.
      assert (Hs : forall r, In r (concat (map blk ens)) -> snd r = fst (fst r)).
      { intros r Hr. apply in_concat in Hr as [l [Hl Hr]].
        apply in_map_iff in Hl as [e' [<- _]].
        apply in_map_iff in Hr as [x [<- _]]. reflexivity. }
      rewrite (Hs p Hp), (Hs q Hq), E. reflexivity.
  Qed.
End IdBlocks.

(* Saturated tables have no repeated row in one entity. *)
Lemma dic_nodup_fst_filter {B : Type} (P : nat * B -> bool) (l : list (nat * B)) :
  NoDup (map fst l) -> NoDup (map fst (filter P l)).
Proof.
  induction l as [|a l IH]; intro H; cbn; [constructor|].
  inversion H; subst. destruct (P a) eqn:EP; cbn.
  - constructor.
    + intro Hin. apply H2. apply in_map_iff in Hin as [y [Hy Hl]].
      apply filter_In in Hl as [Hl _]. apply in_map_iff. exists y. auto.
    + apply IH. assumption.
  - apply IH. assumption.
Qed.

Lemma dic_sat_en_nodup {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
           (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) (e : En) :
  Spec.base_saturate.saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel I
    = Spec.base_saturate.run_ok J ->
  NoDup (Spec.base_saturate.sat_en En_eq_dec J e).
Proof.
  intro HJ.
  destruct (sat_x En_eq_dec Fk_eq_dec Gen_eq_dec (Spec.base_instance.inst_sch I)
              (fun _ _ => True) (fun _ _ _ _ h _ => h) d fuel
              (Spec.base_collage.inst_collage I) J) as (HN & _ & _).
  - intros; constructor.
  - exact HJ.
  - unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of.
    rewrite map_map. cbn.
    pose proof (dic_nodup_fst_filter
      (fun r : nat * (En * Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) =>
         if En_eq_dec (fst (snd r)) e then true else false)
      (Spec.base_saturate.sat_rows J) HN) as H.
    exact H.
Qed.

Lemma dic_assoc_key {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) :
  Spec.base_term_type.assoc_lookup dec k l = Spec.base_saturate.key_lookup dec k l.
Proof.
  induction l as [|[k' v] l IH]; cbn; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

Lemma dic_tables_path_one {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (k : Fk) (x y : nat) :
  Spec.delta_inst_valid.tables_path Fk_eq_dec J [k] x = Some y ->
  Spec.base_saturate.sat_fk Fk_eq_dec J k x = Some y.
Proof.
  cbn. destruct (Spec.base_saturate.sat_fk Fk_eq_dec J k x) as [z|]; [|discriminate].
  intro H. exact H.
Qed.

Lemma delta_id_iso_proof : delta_id_iso.
Proof.
  unfold delta_id_iso.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel v I J A o
    HJ HA H.
  pose proof (delta_inst_rows_id V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec v
    (Spec.base_instance.inst_sch I) J A o H) as Hrows.
  pose proof (delta_inst_talg_id V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec v
    (Spec.base_instance.inst_sch I) J A o H) as Htalg.
  refine (conj _ Htalg).
  assert (Hin : forall e r, In e (Spec.base_schema.sch_ens (Spec.base_instance.inst_sch I)) ->
    In r (Spec.base_saturate.sat_en En_eq_dec J e) ->
    In ((e, r), e) (Spec.delta_inst.dlo_rows o)).
  { intros e r He Hr. rewrite Hrows. apply in_concat.
    eexists. split.
    - apply in_map_iff. exists e. split; [reflexivity|exact He].
    - apply in_map_iff. exists r. split; [reflexivity|exact Hr]. }
  refine (conj _ (conj _ (conj _ _))).
  - intros e He. cbn [dv_rows dic_tables_view dic_out_view].
    unfold dic_rows. rewrite Hrows.
    symmetry. exact (dic_blocks_rows En_eq_dec
      (fun e => Spec.base_saturate.sat_en En_eq_dec J e)
      (Spec.base_schema.sch_ens (Spec.base_instance.inst_sch I)) e He
      (dic_sat_en_nodup En_eq_dec Fk_eq_dec Gen_eq_dec d fuel I J e HJ)).
  - intros e r s _ _ _ E. congruence.
  - intros k e e' r Hk He Hr.
    cbn [dv_rows dic_tables_view] in Hr.
    cbn [dv_fk dic_tables_view dic_out_view].
    assert (Hff : In (k, e') (Spec.base_saturate.fks_from En_eq_dec Fk_eq_dec
        (Spec.base_mapping.map_src (Spec.base_map_id.map_id v
           (Spec.base_instance.inst_sch I))) e)).
    { unfold Spec.base_saturate.fks_from. cbn [Spec.base_mapping.map_src Spec.base_map_id.map_id].
      apply in_map_iff. exists (k, (e, e')). split; [reflexivity|].
      apply filter_In. split.
      - exact (key_first _ _ Fk_eq_dec _ _ _ Hk).
      - cbn. destruct (En_eq_dec e e); [reflexivity|contradiction]. }
    destruct (delta_inst_fks_proof V Ty Sym En Fk Att En Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec
      En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_map_id.map_id v (Spec.base_instance.inst_sch I)) J A o
      (e, r) e e' k H (Hin e r He Hr) Hff)
      as (q & p & y & fl & Himg & Hpath & Hfl & Hky).
    rewrite (map_id_fk_img_proof V Ty En Sym Fk Att Obj Fk_eq_dec v
      (Spec.base_instance.inst_sch I) k) in Himg.
    rewrite (dic_assoc_key Fk_eq_dec) in Himg.
    rewrite Hk in Himg. cbn in Himg. injection Himg as <- <-.
    exists y. split.
    + exact (dic_tables_path_one Fk_eq_dec J k r y Hpath).
    + unfold dic_row_eq_dec. rewrite Hfl. exact Hky.
  - intros a e ty r Ha He Hr.
    cbn [dv_rows dic_tables_view] in Hr.
    cbn [dv_att dic_tables_view dic_out_view].
    assert (Hff : In (a, ty) (Spec.base_talg.atts_from En_eq_dec Att_eq_dec
        (Spec.base_mapping.map_src (Spec.base_map_id.map_id v
           (Spec.base_instance.inst_sch I))) e)).
    { unfold Spec.base_talg.atts_from. cbn [Spec.base_mapping.map_src Spec.base_map_id.map_id].
      apply in_map_iff. exists (a, (e, ty)). split; [reflexivity|].
      apply filter_In. split.
      - exact (key_first _ _ Att_eq_dec _ _ _ Ha).
      - cbn. destruct (En_eq_dec e e); [reflexivity|contradiction]. }
    unfold saturate_inst in HJ.
    destruct (delta_inst_atts_proof V Ty Sym En Fk Att En Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec
      En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_map_id.map_id v (Spec.base_instance.inst_sch I)) d fuel
      (Spec.base_instance.inst_sch I) (Spec.base_collage.inst_collage I)
      J A o (e, r) e a ty HJ HA H (Hin e r He Hr) Hff)
      as (img & w & al & Himg & Hev & Hal & Hkw).
    rewrite (map_id_att_img_proof V Ty En Sym Fk Att Obj Att_eq_dec v
      (Spec.base_instance.inst_sch I) a) in Himg.
    rewrite (dic_assoc_key Att_eq_dec) in Himg.
    rewrite Ha in Himg. cbn in Himg. injection Himg as <-.
    cbn in Hev.
    destruct (Spec.base_talg.talg_att_value Att_eq_dec Sk_eq_dec A r a)
      as [u|] eqn:Hu; [|discriminate].
    cbn in Hev. injection Hev as <-.
    exists u, u. split; [reflexivity|]. split.
    + unfold dic_row_eq_dec. rewrite Hal. exact Hkw.
    + reflexivity.
Qed.



(* ================================================================== *)
(* Composite law: general facts.                                       *)
(* ================================================================== *)

Lemma dic_dl_map_ext {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X Y : Type}
    (f : X -> delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Y) (g : X -> Y) :
  (forall x y, f x = dl_ok y -> y = g x) ->
  forall l res, dl_map f l = dl_ok res -> res = map g l.
Proof.
  intros Hf. induction l as [|x l IH]; intros res H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (f x) as [y|w] eqn:Hx; [|discriminate].
    destruct (dl_map f l) as [r|w] eqn:Hm; [|discriminate].
    injection H as <-. rewrite (Hf _ _ Hx), (IH r eq_refl). reflexivity.
Qed.

Section GenDelta.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
          (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
          (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
          (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
          (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
          (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
          (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
          (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
          (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
          (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
          (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
          (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).
  Context (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
          (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
          (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
          (o : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj).

  Definition dic_F (e : En1) : list nat :=
    match Spec.base_mapping.map_en_img En1_eq_dec M e with
    | Some e2 => Spec.base_saturate.sat_en En2_eq_dec J e2
    | None => []
    end.

  Lemma dic_delta_rows_talg :
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A = Spec.delta_inst.dl_ok o ->
    Spec.delta_inst.dlo_rows o
    = concat (map (fun e => map (fun x => (((e, x) : Spec.delta_inst.delta_row En1), e)) (dic_F e))
                  (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)))
    /\ Spec.delta_inst.dlo_talg o = A.
  Proof.
    intro H. unfold Spec.delta_inst.delta_inst, dl_bind in H.
    unfold Spec.delta_inst.delta_rows, dl_bind in H.
    destruct (dl_map _ (Spec.base_schema.sch_ens _)) as [ls|w] eqn:Hl; [|discriminate].
    cbn in H.
    destruct (dl_map _ (concat ls)) as [data|w] eqn:Hd; [|discriminate].
    cbn in H.
    destruct (dl_map _ (Spec.base_talg.talg_eqs A)) as [e1|w] eqn:He; [|discriminate].
    cbn in H.
    destruct (dl_map _ (Spec.base_talg.talg_sks A)) as [e2|w] eqn:Hs; [|discriminate].
    cbn in H. injection H as <-. cbn. split; [|reflexivity].
    f_equal. eapply dic_dl_map_ext; [|exact Hl].
    intros e y Hy. unfold Spec.delta_inst.delta_en in Hy. unfold dic_F.
    destruct (Spec.base_mapping.map_en_img En1_eq_dec M e); cbn in Hy; [|discriminate].
    injection Hy as <-. rewrite map_map. reflexivity.
  Qed.
End GenDelta.

Lemma dic_same_map_key {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l1 l2 : list (K * X)) :
  Spec.base_transform_shape.same_map l1 l2 ->
  forall k, Spec.base_saturate.key_lookup dec k l1 = Spec.base_saturate.key_lookup dec k l2.
Proof.
  intros Hs k. rewrite <- (dic_assoc_key dec l1), <- (dic_assoc_key dec l2).
  destruct (Spec.base_term_type.assoc_lookup dec k l1) as [v|] eqn:E1.
  - symmetry. apply (Proofs.base_term_type.maps_to_lookup dec).
    apply Hs. exact (Proofs.base_term_type.lk_some dec l1 k v E1).
  - destruct (Spec.base_term_type.assoc_lookup dec k l2) as [v|] eqn:E2; [|reflexivity].
    rewrite (Proofs.base_term_type.maps_to_lookup dec l1 k v
      (proj2 (Hs k v) (Proofs.base_term_type.lk_some dec l2 k v E2))) in E1.
    discriminate.
Qed.

Lemma dic_compose_equals {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M1 : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (M2 : Spec.base_mapping.mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj) M :
  Spec.base_map_comp.map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec M1 M2 = Spec.base_map_comp.cr_ok M ->
  Spec.base_map_comp.sch_equals (Spec.base_mapping.map_dst M1) (Spec.base_mapping.map_src M2).
Proof.
  intro H.
  exact (proj1 (proj1 (Proofs.base_map_comp.bt_map_compose_ok_iff _ _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M1 M2)
    (ex_intro _ M H))).
Qed.

(* Numbering of the read-back rows. *)
Section Numbering.
  Context {En : Type} (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
  Local Abbreviation row := (Spec.delta_inst.delta_row En).

  Lemma dic_nodup_map_filter {X Y : Type} (h : X -> Y) (P : X -> bool) (l : list X) :
    NoDup (map h l) -> NoDup (map h (filter P l)).
  Proof.
    induction l as [|a l IH]; intro H; cbn; [constructor|].
    inversion H; subst. destruct (P a) eqn:EP; cbn.
    - constructor.
      + intro Hin. apply H2. apply in_map_iff in Hin as [y [Hy Hl]].
        apply filter_In in Hl as [Hl _]. apply in_map_iff. exists y. auto.
      + apply IH. assumption.
    - apply IH. assumption.
  Qed.

  Lemma dic_fr_nodup (l : list (row * En)) :
    NoDup (map fst (dic_first_rows En_eq_dec l)).
  Proof.
    induction l as [|p l IH]; cbn [dic_first_rows map]; [constructor|].
    constructor.
    - intro Hin. apply in_map_iff in Hin as [q [Hq Hl]].
      apply filter_In in Hl as [_ Hn]. apply Bool.negb_true_iff in Hn.
      assert (dic_row_eqb En_eq_dec (fst q) (fst p) = true) as Hc
        by (apply dic_row_eqb_iff; exact Hq).
      rewrite Hc in Hn. discriminate.
    - apply dic_nodup_map_filter. exact IH.
  Qed.

  Lemma dic_eqb_refl (r : row) : dic_row_eqb En_eq_dec r r = true.
  Proof. apply dic_row_eqb_iff. reflexivity. Qed.

  Lemma dic_eqb_neq (r s : row) : r <> s -> dic_row_eqb En_eq_dec r s = false.
  Proof.
    intro N. destruct (dic_row_eqb En_eq_dec r s) eqn:E; [|reflexivity].
    apply dic_row_eqb_iff in E. contradiction.
  Qed.

  Lemma dic_index_nth (L : list (row * En)) : forall n r i,
    dic_index En_eq_dec r L n = Some i ->
    exists j, i = n + j /\ dic_nth_row L j = Some r.
  Proof.
    induction L as [|p L IH]; intros n r i H; cbn in H; [discriminate|].
    destruct (dic_row_eqb En_eq_dec r (fst p)) eqn:E.
    - injection H as <-. apply dic_row_eqb_iff in E. subst r.
      exists 0. split; [lia|reflexivity].
    - destruct (IH (S n) r i H) as [j [-> Hj]].
      exists (S j). split; [lia|exact Hj].
  Qed.

  Lemma dic_index_in (L : list (row * En)) : forall n r,
    In r (map fst L) -> exists i, dic_index En_eq_dec r L n = Some i.
  Proof.
    induction L as [|p L IH]; intros n r H; [destruct H|].
    cbn. destruct (dic_row_eqb En_eq_dec r (fst p)) eqn:E; [eexists; reflexivity|].
    destruct H as [H|H].
    - subst r. rewrite dic_eqb_refl in E. discriminate.
    - exact (IH (S n) r H).
  Qed.

  Lemma dic_nth_index (L : list (row * En)) : NoDup (map fst L) -> forall j n r,
    dic_nth_row L j = Some r -> dic_index En_eq_dec r L n = Some (n + j).
  Proof.
    induction L as [|p L IH]; intros Hnd j n r H; [destruct j; discriminate|].
    inversion Hnd as [|? ? Hni Hnd']; subst.
    destruct j as [|j]; cbn in H |- *.
    - injection H as <-. rewrite dic_eqb_refl. f_equal. lia.
    - assert (Hr : In r (map fst L)).
      { clear -H. revert j H. induction L as [|q L IH]; intros j H;
          [destruct j; discriminate|].
        destruct j as [|j]; cbn in H.
        - injection H as <-. left. reflexivity.
        - right. exact (IH j H). }
      rewrite dic_eqb_neq by (intro E; subst; contradiction).
      rewrite (IH Hnd' j (S n) r H). f_equal. lia.
  Qed.

  Lemma dic_numbered_in {X : Type} (L : list X) : forall n i p,
    In (i, p) (dic_numbered L n) -> exists j, i = n + j /\ nth_error L j = Some p.
  Proof.
    induction L as [|a L IH]; intros n i p H; [destruct H|].
    destruct H as [H|H].
    - injection H as <- <-. exists 0. split; [lia|reflexivity].
    - destruct (IH (S n) i p H) as [j [-> Hj]]. exists (S j). split; [lia|exact Hj].
  Qed.

  Lemma dic_numbered_ge {X : Type} (L : list X) : forall n i p,
    In (i, p) (dic_numbered L n) -> n <= i.
  Proof.
    intros n i p H. destruct (dic_numbered_in L n i p H) as [j [-> _]]. lia.
  Qed.

  Lemma dic_numbered_nodup {X : Type} (L : list X) : forall n,
    NoDup (map fst (dic_numbered L n)).
  Proof.
    induction L as [|a L IH]; intro n; cbn; constructor.
    - intro Hin. apply in_map_iff in Hin as [[i p] [Hi Hl]]. cbn in Hi. subst i.
      apply dic_numbered_ge in Hl. lia.
    - apply IH.
  Qed.

  Lemma dic_nth_error_row (L : list (row * En)) : forall j p,
    nth_error L j = Some p -> dic_nth_row L j = Some (fst p).
  Proof.
    induction L as [|q L IH]; intros j p H; [destruct j; discriminate|].
    destruct j as [|j]; cbn in H |- *; [injection H as <-; reflexivity|exact (IH j p H)].
  Qed.

  Lemma dic_nth_row_in (L : list (row * En)) : forall j r,
    dic_nth_row L j = Some r -> exists en, In (r, en) L.
  Proof.
    induction L as [|q L IH]; intros j r H; [destruct j; discriminate|].
    destruct j as [|j]; cbn in H.
    - injection H as <-. exists (snd q). left. destruct q; reflexivity.
    - destruct (IH j r H) as [en Hen]. exists en. right. exact Hen.
  Qed.

  (* The numbers of the rows passing a test, in order, are the indices of
     those rows. *)
  Lemma dic_numbered_filter (Q : row * En -> bool) (L : list (row * En)) : forall n,
    NoDup (map fst L) ->
    map fst (filter (fun ip => Q (snd ip)) (dic_numbered L n))
    = map (fun p => match dic_index En_eq_dec (fst p) L n with Some i => i | None => 0 end)
          (filter Q L).
  Proof.
    induction L as [|a L IH]; intros n Hnd; [reflexivity|].
    inversion Hnd as [|? ? Hni Hnd']; subst.
    assert (Hm : map (fun p => match dic_index En_eq_dec (fst p) (a :: L) n with
                               Some i => i | None => 0 end) (filter Q L)
               = map (fun p => match dic_index En_eq_dec (fst p) L (S n) with
                               Some i => i | None => 0 end) (filter Q L)).
    { apply map_ext_in. intros p Hp. cbn [dic_index].
      apply filter_In in Hp as [Hp _].
      rewrite dic_eqb_neq; [reflexivity|].
      intro E. apply Hni. rewrite <- E. apply in_map. exact Hp. }
    cbn [dic_numbered filter snd]. destruct (Q a) eqn:EQ; cbn [map].
    - rewrite Hm. f_equal; [|apply IH; exact Hnd'].
      cbn [dic_index]. rewrite dic_eqb_refl. reflexivity.
    - rewrite Hm. apply IH. exact Hnd'.
  Qed.
End Numbering.

Lemma dic_filter_map {X Y : Type} (P : Y -> bool) (h : X -> Y) (l : list X) :
  filter P (map h l) = map h (filter (fun x => P (h x)) l).
Proof.
  induction l as [|a l IH]; [reflexivity|]. cbn. destruct (P (h a)); cbn; rewrite IH; reflexivity.
Qed.

Lemma dic_key_in {K Z : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * Z)) k :
  In k (map fst l) -> exists z, Spec.base_saturate.key_lookup dec k l = Some z.
Proof.
  induction l as [|[k0 z0] l IH]; cbn; intro H; [destruct H|].
  destruct (dec k k0) as [->|N]; [eexists; reflexivity|].
  destruct H as [H|H]; [exfalso; exact (N (eq_sym H))|exact (IH H)].
Qed.

(* What a successful read-back gives. *)
Section ReadBack.
  Context {V Ty Sym En Fk Att Sk AttY Obj : Type}.
  Context (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
          (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
          (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
          (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
          (AttY_eq_dec : forall x y : AttY, {x = y} + {x <> y}).
  Local Abbreviation row := (Spec.delta_inst.delta_row En).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Sk AttY).
  Context (o : Spec.delta_inst.delta_out V Ty Sym En Fk Att Sk AttY Obj)
          (J2 : Spec.base_saturate.sat_tables V Ty En Sym Fk Att row ygen Obj)
          (A2 : Spec.base_talg.talg V Ty Sym ygen Att Obj).
  Context (Hread : dic_read En_eq_dec Att_eq_dec o = inl (J2, A2)).
  Local Abbreviation L := (dic_rows En_eq_dec o).
  Local Abbreviation NL := (dic_numbered L 0).

  Lemma dic_L_nodup : NoDup (map fst L).
  Proof. apply dic_fr_nodup. Qed.

  Lemma dic_read_parts : exists fks gs,
    dic_fks_of En_eq_dec o NL = inl fks
    /\ dic_att_gens En_eq_dec Att_eq_dec o NL = inl gs
    /\ J2 = Spec.base_saturate.mk_sat_tables (dic_sat_rows En_eq_dec o) fks
              (dic_sat_nfs En_eq_dec o)
    /\ Spec.base_talg.talg_sks A2
       = map (fun p => (inl (fst p), snd p))
             (Spec.base_talg.talg_sks (Spec.delta_inst.dlo_talg o)) ++ map fst gs.
  Proof.
    unfold dic_read in Hread.
    destruct (dic_fks_of En_eq_dec o NL) as [fks|e] eqn:Hf; [|discriminate].
    unfold dic_talg in Hread.
    destruct (dic_att_gens En_eq_dec Att_eq_dec o NL) as [gs|e] eqn:Hg; [|discriminate].
    injection Hread as <- <-. exists fks, gs. repeat split; reflexivity.
  Qed.

  Lemma dic_J2_sat_en (e : En) :
    Spec.base_saturate.sat_en En_eq_dec J2 e
    = map fst (filter (fun ip => (fun p : row * En => if En_eq_dec (snd p) e then true else false)
                                   (snd ip)) NL).
  Proof.
    destruct dic_read_parts as (fks & gs & _ & _ & -> & _).
    unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of, dic_sat_rows. cbn.
    rewrite dic_filter_map, !map_map. reflexivity.
  Qed.

  Lemma dic_J2_repr i p :
    In (i, p) NL -> Spec.base_saturate.sat_repr J2 i = Some (t_gen (fst p)).
  Proof.
    intro H. destruct dic_read_parts as (fks & gs & _ & _ & -> & _).
    unfold Spec.base_saturate.sat_repr. cbn. unfold dic_sat_rows.
    rewrite (kl_nodup Nat.eq_dec _ i (snd p, t_gen (fst p))).
    - reflexivity.
    - rewrite map_map. cbn. apply dic_numbered_nodup.
    - apply in_map_iff. exists (i, p). split; [reflexivity|exact H].
  Qed.

  Lemma dic_nfs_index (l : list (row * En)) : forall n r,
    Spec.base_saturate.nfs_lookup Fk_eq_dec (Spec.delta_inst.delta_row_eq_dec En_eq_dec)
      (t_gen r)
      (map (fun p => (@t_gen V Ty Sym Fk Att row ygen Obj (fst (snd p)), fst p)) (dic_numbered l n))
    = dic_index En_eq_dec r l n.
  Proof.
    induction l as [|q l IH]; intros n r; [reflexivity|].
    cbn [dic_numbered map Spec.base_saturate.nfs_lookup dic_index fst snd].
    rewrite IH. reflexivity.
  Qed.

  Lemma dic_J2_nf i r :
    dic_nth_row L i = Some r ->
    Spec.base_talg.talg_nf Fk_eq_dec (Spec.delta_inst.delta_row_eq_dec En_eq_dec) J2
      (t_gen r) = Some i.
  Proof.
    intro H. destruct dic_read_parts as (fks & gs & _ & _ & -> & _).
    cbn. unfold Spec.base_saturate.sat_gen, Spec.base_saturate.sat_row_of. cbn.
    unfold dic_sat_nfs. rewrite dic_nfs_index.
    exact (dic_nth_index En_eq_dec L dic_L_nodup i 0 r H).
  Qed.
  Lemma dic_fks_of_in ids : forall fks,
    dic_fks_of En_eq_dec o ids = inl fks -> forall i l', In (i, l') fks ->
    exists r en l, In (i, (r, en)) ids
      /\ Spec.base_saturate.key_lookup (dic_row_eq_dec En_eq_dec) r (Spec.delta_inst.dlo_fks o) = Some l
      /\ Spec.base_map_comp.mc_traverse (dic_fk_entry En_eq_dec o) l = inl l'.
  Proof.
    induction ids as [|[i0 [r0 en0]] ids IH]; intros fks H i l' Hin.
    - cbn in H. injection H as <-. destruct Hin.
    - cbn in H.
      destruct (Spec.base_saturate.key_lookup (dic_row_eq_dec En_eq_dec) r0 (Spec.delta_inst.dlo_fks o)) as [l0|] eqn:E.
      + destruct (Spec.base_map_comp.mc_traverse (dic_fk_entry En_eq_dec o) l0) as [l1|e] eqn:Et; [|discriminate].
        destruct (dic_fks_of En_eq_dec o ids) as [rest|e] eqn:Er; [|discriminate].
        injection H as <-. destruct Hin as [Hin|Hin].
        * injection Hin as <- <-. exists r0, en0, l0. split; [left; reflexivity|split; assumption].
        * destruct (IH rest eq_refl i l' Hin) as (r & en & l & H1 & H2 & H3).
          exists r, en, l. split; [right; exact H1|split; assumption].
      + destruct (IH fks H i l' Hin) as (r & en & l & H1 & H2 & H3).
        exists r, en, l. split; [right; exact H1|split; assumption].
  Qed.

  Lemma dic_traverse_fk (l : list (Fk * row)) : forall l' k j,
    Spec.base_map_comp.mc_traverse (dic_fk_entry En_eq_dec o) l = inl l' ->
    Spec.base_saturate.key_lookup Fk_eq_dec k l' = Some j ->
    exists r', Spec.base_saturate.key_lookup Fk_eq_dec k l = Some r'
      /\ dic_row_id En_eq_dec o r' = Some j.
  Proof.
    induction l as [|[k0 r0] l IH]; intros l' k j H Hk.
    - cbn in H. injection H as <-. discriminate.
    - cbn in H. unfold dic_fk_entry in H at 1. cbn [fst snd] in H.
      destruct (dic_row_id En_eq_dec o r0) as [j0|] eqn:Ej; [|discriminate].
      destruct (Spec.base_map_comp.mc_traverse (dic_fk_entry En_eq_dec o) l) as [ys|e] eqn:Ey; [|discriminate].
      injection H as <-. cbn in Hk |- *.
      destruct (Fk_eq_dec k k0) as [->|N].
      + injection Hk as <-. exists r0. split; [reflexivity|exact Ej].
      + exact (IH ys k j eq_refl Hk).
  Qed.

  Lemma dic_J2_fk k i j :
    Spec.base_saturate.sat_fk Fk_eq_dec J2 k i = Some j ->
    exists r en l r', In (i, (r, en)) NL
      /\ Spec.base_saturate.key_lookup (dic_row_eq_dec En_eq_dec) r (Spec.delta_inst.dlo_fks o) = Some l
      /\ Spec.base_saturate.key_lookup Fk_eq_dec k l = Some r'
      /\ dic_row_id En_eq_dec o r' = Some j.
  Proof.
    intro H. destruct dic_read_parts as (fks & gs & Hf & _ & -> & _).
    unfold Spec.base_saturate.sat_fk in H. cbn in H.
    destruct (Spec.base_saturate.key_lookup Nat.eq_dec i fks) as [l'|] eqn:E; [|discriminate].
    apply key_lookup_In in E.
    destruct (dic_fks_of_in NL fks Hf i l' E) as (r & en & l & H1 & H2 & H3).
    destruct (dic_traverse_fk l l' k j H3 H) as (r' & H4 & H5).
    exists r, en, l, r'. repeat split; assumption.
  Qed.

  Lemma dic_traverse_in {X Y Z : Type} (f : X -> Y + Z) (l : list X) : forall l',
    Spec.base_map_comp.mc_traverse f l = inl l' -> forall y, In y l' -> exists x, In x l /\ f x = inl y.
  Proof.
    induction l as [|x l IH]; intros l' H y Hy.
    - cbn in H. injection H as <-. destruct Hy.
    - cbn in H. destruct (f x) as [y0|e] eqn:Ex; [|discriminate].
      destruct (Spec.base_map_comp.mc_traverse f l) as [ys|e] eqn:Ey; [|discriminate].
      injection H as <-. destruct Hy as [<-|Hy].
      + exists x. split; [left; reflexivity|exact Ex].
      + destruct (IH ys eq_refl y Hy) as (x' & H1 & H2). exists x'. split; [right; exact H1|exact H2].
  Qed.

  Lemma dic_att_gens_in ids : forall gs,
    dic_att_gens En_eq_dec Att_eq_dec o ids = inl gs -> forall g, In g gs ->
    exists i r en l p, In (i, (r, en)) ids
      /\ Spec.base_saturate.key_lookup (dic_row_eq_dec En_eq_dec) r (Spec.delta_inst.dlo_atts o) = Some l
      /\ In p l /\ dic_att_gen Att_eq_dec o i p = inl g.
  Proof.
    induction ids as [|[i0 [r0 en0]] ids IH]; intros gs H g Hin.
    - cbn in H. injection H as <-. destruct Hin.
    - cbn in H.
      destruct (Spec.base_saturate.key_lookup (dic_row_eq_dec En_eq_dec) r0 (Spec.delta_inst.dlo_atts o)) as [l0|] eqn:E.
      + destruct (Spec.base_map_comp.mc_traverse (dic_att_gen Att_eq_dec o i0) l0) as [g1|e] eqn:Et; [|discriminate].
        destruct (dic_att_gens En_eq_dec Att_eq_dec o ids) as [rest|e] eqn:Er; [|discriminate].
        injection H as <-. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
        * destruct (dic_traverse_in _ _ g1 Et g Hin) as (p & Hp & Hg).
          exists i0, r0, en0, l0, p. split; [left; reflexivity|repeat split; assumption].
        * destruct (IH rest eq_refl g Hin) as (i & r & en & l & p & H1 & H2 & H3 & H4).
          exists i, r, en, l, p. split; [right; exact H1|repeat split; assumption].
      + destruct (IH gs H g Hin) as (i & r & en & l & p & H1 & H2 & H3 & H4).
        exists i, r, en, l, p. split; [right; exact H1|repeat split; assumption].
  Qed.

  Lemma dic_NL_row i r en : In (i, (r, en)) NL -> dic_nth_row L i = Some r.
  Proof.
    intro H. destruct (dic_numbered_in L 0 i _ H) as (j & -> & Hj).
    exact (dic_nth_error_row L j _ Hj).
  Qed.

  (* The att generators of A2 at a row: where they come from. *)
  Lemma dic_A2_att (Y_eq_dec : forall x y : ygen, {x = y} + {x <> y}) y a w :
    Spec.base_talg.talg_att_value Att_eq_dec Y_eq_dec A2 y a = Some w ->
    exists r en l v, In (y, (r, en)) NL
      /\ Spec.base_saturate.key_lookup (dic_row_eq_dec En_eq_dec) r (Spec.delta_inst.dlo_atts o) = Some l
      /\ In (a, v) l.
  Proof.
    intro H. unfold Spec.base_talg.talg_att_value in H.
    destruct (Spec.base_talg.talg_gen_mem Att_eq_dec Y_eq_dec (inr (y, a)) (Spec.base_talg.talg_sks A2)) eqn:Em; [|discriminate].
    apply Proofs.base_talg.talg_gen_mem_iff in Em. destruct Em as (ty & Hin).
    destruct dic_read_parts as (fks & gs & _ & Hg & _ & HA). rewrite HA in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    - apply in_map_iff in Hin. destruct Hin as (q & Hq & _). discriminate.
    - apply in_map_iff in Hin. destruct Hin as (g & Hg1 & Hgin).
      destruct (dic_att_gens_in NL gs Hg g Hgin) as (i & r & en & l & [a' v] & H1 & H2 & H3 & H4).
      unfold dic_att_gen in H4. cbn [fst snd] in H4.
      destruct (Spec.base_saturate.key_lookup Att_eq_dec a' _) as [[? ty']|]; [|discriminate].
      injection H4 as <-. cbn in Hg1. injection Hg1 as <- <- <-.
      exists r, en, l, v. repeat split; assumption.
  Qed.

  Lemma dic_A2_HRT (Y_eq_dec : forall x y : ygen, {x = y} + {x <> y}) y a w :
    Spec.base_talg.talg_att_value Att_eq_dec Y_eq_dec A2 y a = Some w ->
    exists r, Spec.base_saturate.sat_repr J2 y = Some r
      /\ Spec.base_talg.talg_nf Fk_eq_dec (Spec.delta_inst.delta_row_eq_dec En_eq_dec) J2 r = Some y.
  Proof.
    intro H. destruct (dic_A2_att Y_eq_dec y a w H) as (r & en & l & v & H1 & _ & _).
    exists (t_gen r). split.
    - exact (dic_J2_repr y (r, en) H1).
    - apply dic_J2_nf. exact (dic_NL_row y r en H1).
  Qed.
  (* Evaluating in the read-back tables J2/A2 matches evaluating in o. *)
  Context (Y_eq_dec : forall x y : ygen, {x = y} + {x <> y}).
  Local Abbreviation STM := (Spec.base_schema.sch_term V Ty Sym Fk Att Obj).
  Local Abbreviation ZTM := (Spec.base_talg.talg_term V Ty Sym ygen Att Obj).
  Local Abbreviation YTM := (Spec.base_talg.talg_term V Ty Sym Sk AttY Obj).
  Local Abbreviation TEV := (Spec.delta_inst_valid.tables_eval Fk_eq_dec Att_eq_dec Y_eq_dec J2 A2).
  Local Abbreviation OEV := (Spec.delta_inst_valid.out_eval En_eq_dec Fk_eq_dec Att_eq_dec o).

  Definition dic_rel (val : nat + ZTM) (v : row + YTM) : Prop :=
    match val, v with
    | inl j, inl r => dic_nth_row L j = Some r
    | inr w, inr w' => dic_unfold En_eq_dec Att_eq_dec o w = Some w'
    | _, _ => False
    end.

  Definition dic_goT (i : nat) : list STM -> option (list ZTM) :=
    fix go ts := match ts with
      | [] => Some []
      | u :: us => match TEV u i with
                   | Some (inr v) => match go us with Some vs => Some (v :: vs) | None => None end
                   | _ => None end
      end.
  Definition dic_goO (r : row) : list STM -> option (list YTM) :=
    fix go ts := match ts with
      | [] => Some []
      | u :: us => match OEV u r with
                   | Some (inr v) => match go us with Some vs => Some (v :: vs) | None => None end
                   | _ => None end
      end.
  Definition dic_goU : list ZTM -> option (list YTM) :=
    fix go ts := match ts with
      | [] => Some []
      | u :: us => match dic_unfold En_eq_dec Att_eq_dec o u with
                   | None => None
                   | Some u' => match go us with None => None | Some us' => Some (u' :: us') end
                   end
      end.

  Lemma dic_TEV_sym f args i : TEV (t_sym f args) i =
    match dic_goT i args with Some vs => Some (inr (t_sym f vs)) | None => None end.
  Proof. reflexivity. Qed.
  Lemma dic_OEV_sym f args r : OEV (t_sym f args) r =
    match dic_goO r args with Some vs => Some (inr (t_sym f vs)) | None => None end.
  Proof. reflexivity. Qed.
  Lemma dic_U_sym f args : dic_unfold En_eq_dec Att_eq_dec o (t_sym f args) =
    match dic_goU args with None => None | Some a => Some (t_sym f a) end.
  Proof. reflexivity. Qed.
  Lemma dic_goT_cons i u us : dic_goT i (u :: us) =
    match TEV u i with
    | Some (inr v) => match dic_goT i us with Some vs => Some (v :: vs) | None => None end
    | _ => None end.
  Proof. reflexivity. Qed.
  Lemma dic_goO_cons r u us : dic_goO r (u :: us) =
    match OEV u r with
    | Some (inr v) => match dic_goO r us with Some vs => Some (v :: vs) | None => None end
    | _ => None end.
  Proof. reflexivity. Qed.
  Lemma dic_goU_cons u us : dic_goU (u :: us) =
    match dic_unfold En_eq_dec Att_eq_dec o u with
    | None => None
    | Some u' => match dic_goU us with None => None | Some us' => Some (u' :: us') end
    end.
  Proof. reflexivity. Qed.

  Lemma dic_ev : forall (s : STM) i r val, dic_nth_row L i = Some r -> TEV s i = Some val ->
    exists v, OEV s r = Some v /\ dic_rel val v.
  Proof.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - intros x i r val Hr H. cbn in H. injection H as <-. exists (inl r). split; [reflexivity|exact Hr].
    - intros f args HF i r val Hr H. rewrite dic_TEV_sym in H.
      destruct (dic_goT i args) as [vs|] eqn:Ev; [|discriminate]. injection H as <-.
      assert (K : forall vs, dic_goT i args = Some vs ->
                exists vs', dic_goO r args = Some vs' /\ dic_goU vs = Some vs').
      { clear Ev. induction HF as [|u us Hu HF IH]; intros vs0 E.
        - cbn in E. injection E as <-. exists []. split; reflexivity.
        - rewrite dic_goT_cons in E. destruct (TEV u i) as [[j|v]|] eqn:Eu; try discriminate.
          destruct (dic_goT i us) as [vs1|] eqn:Eus; [|discriminate]. injection E as <-.
          destruct (Hu i r (inr v) Hr Eu) as ([r'|w'] & Ho & Hrel); [destruct Hrel|].
          cbn [dic_rel] in Hrel.
          destruct (IH vs1 eq_refl) as (vs' & H1 & H2).
          exists (w' :: vs'). rewrite dic_goO_cons, Ho, H1, dic_goU_cons, Hrel, H2.
          split; reflexivity. }
      destruct (K vs Ev) as (vs' & H1 & H2). exists (inr (t_sym f vs')).
      rewrite dic_OEV_sym, H1. split; [reflexivity|]. cbn [dic_rel]. rewrite dic_U_sym, H2. reflexivity.
    - intros a arg IH i r val Hr H. cbn [Spec.delta_inst_valid.tables_eval] in H.
      destruct (TEV arg i) as [[y|w0]|] eqn:Ea; try discriminate.
      destruct (Spec.base_talg.talg_att_value Att_eq_dec Y_eq_dec A2 y a) as [w|] eqn:Ew; [|discriminate].
      cbn in H. injection H as <-.
      destruct (IH i r (inl y) Hr Ea) as ([r'|w'] & Ho & Hrel); [|destruct Hrel]. cbn [dic_rel] in Hrel.
      destruct (dic_A2_att Y_eq_dec y a w Ew) as (r0 & en & l & v0 & H1 & H2 & H3).
      pose proof (dic_NL_row y r0 en H1) as H4. rewrite Hrel in H4. injection H4 as <-.
      destruct (dic_key_in Att_eq_dec l a) as [u Hu].
      { apply in_map_iff. exists (a, v0). split; [reflexivity|exact H3]. }
      exists (inr u). split.
      + cbn [Spec.delta_inst_valid.out_eval]. rewrite Ho. cbv beta iota. unfold dic_row_eq_dec in H2. rewrite H2. cbv beta iota.
        rewrite Hu. reflexivity.
      + cbn [dic_rel]. unfold Spec.base_talg.talg_att_value in Ew.
        destruct (Spec.base_talg.talg_gen_mem Att_eq_dec Y_eq_dec (inr (y, a)) (Spec.base_talg.talg_sks A2));
          [|discriminate]. injection Ew as <-. cbn [dic_unfold]. unfold dic_id_row.
        rewrite Hrel. cbv beta iota. rewrite H2. exact Hu.
    - intros k arg IH i r val Hr H. cbn [Spec.delta_inst_valid.tables_eval] in H.
      destruct (TEV arg i) as [[y|w0]|] eqn:Ea; try discriminate.
      destruct (Spec.base_saturate.sat_fk Fk_eq_dec J2 k y) as [j|] eqn:Ej; [|discriminate].
      cbn in H. injection H as <-.
      destruct (IH i r (inl y) Hr Ea) as ([r'|w'] & Ho & Hrel); [|destruct Hrel]. cbn [dic_rel] in Hrel.
      destruct (dic_J2_fk k y j Ej) as (r0 & en & l & r'' & H1 & H2 & H3 & H4).
      pose proof (dic_NL_row y r0 en H1) as H5. rewrite Hrel in H5. injection H5 as <-.
      exists (inl r''). split.
      + cbn [Spec.delta_inst_valid.out_eval]. rewrite Ho. cbv beta iota. unfold dic_row_eq_dec in H2. rewrite H2. cbv beta iota.
        rewrite H3. reflexivity.
      + cbn [dic_rel]. unfold dic_row_id in H4.
        destruct (dic_index_nth En_eq_dec L 0 r'' j H4) as (j' & -> & Hj). exact Hj.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o' ty i r val Hr H. cbn in H. injection H as <-. exists (inr (t_obj o' ty)).
      split; reflexivity.
  Qed.
End ReadBack.

Lemma dic_in_from {K E T : Type} (Kdec : forall x y : K, {x = y} + {x <> y})
    (E_eq_dec : forall x y : E, {x = y} + {x <> y}) (l : list (K * (E * T))) k e t :
  Spec.base_saturate.key_lookup Kdec k l = Some (e, t) ->
  In (k, t) (map (fun p => (fst p, snd (snd p)))
    (filter (fun p => if E_eq_dec (fst (snd p)) e then true else false)
       (Spec.base_saturate.first_keys Kdec l))).
Proof.
  intro H. apply in_map_iff. exists (k, (e, t)). split; [reflexivity|].
  apply filter_In. split; [exact (key_first _ _ Kdec l k _ H)|].
  cbn. destruct (E_eq_dec e e) as [_|N]; [reflexivity|contradiction N; reflexivity].
Qed.

Lemma dic_only_var {V Ty Sym Fk Att Obj : Type} (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (v : V) : forall t : Spec.base_schema.sch_term V Ty Sym Fk Att Obj,
  (forall x, In x (Spec.base_map_comp.mc_term_vars t) -> x = v) ->
  Spec.delta_inst_valid.only_var V_eq_dec v t = true.
Proof.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros x H. cbn. destruct (V_eq_dec x v) as [_|N]; [reflexivity|].
    exfalso. apply N, H. left; reflexivity.
  - intros f args HF H. cbn [Spec.delta_inst_valid.only_var]. apply forallb_forall.
    intros u Hu. rewrite Forall_forall in HF. apply (HF u Hu). intros x Hx. apply H.
    cbn [Spec.base_map_comp.mc_term_vars]. apply in_flat_map. exists u. split; assumption.
  - intros a arg IH H. cbn [Spec.delta_inst_valid.only_var]. apply IH. intros x Hx. apply H. exact Hx.
  - intros k arg IH H. cbn [Spec.delta_inst_valid.only_var]. apply IH. intros x Hx. apply H. exact Hx.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty _. reflexivity.
Qed.

(* delta_inst_atts with the saturation hypothesis replaced by what it is
   used for (HRT), so that it applies to read-back tables. *)
Lemma dic_atts_gen {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
    (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
    (r : Spec.delta_inst.delta_row En1) (en : En1) (att : Att1) (ty : Ty)
    (HRT : forall y a w, Spec.base_talg.talg_att_value Att2_eq_dec Sk_eq_dec A y a = Some w ->
      exists r, Spec.base_saturate.sat_repr J y = Some r
        /\ Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec J r = Some y) :
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
  = Spec.delta_inst.dl_ok out ->
  In (r, en) (Spec.delta_inst.dlo_rows out) ->
  In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec (Spec.base_mapping.map_src M) en) ->
  exists img v al,
    Spec.base_mapping.map_att_img Att1_eq_dec M att = Some img
    /\ Spec.delta_inst_valid.tables_eval Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A
         (Spec.base_mapping.ai_term img) (snd r) = Some (inr v)
    /\ Spec.base_saturate.key_lookup (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) r
         (Spec.delta_inst.dlo_atts out) = Some al
    /\ Spec.base_saturate.key_lookup Att1_eq_dec att al = Some v.
Proof.
  intros H Hin Hatt.
  destruct (delta_inst_inv _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out H) as [rows [data [Hr [HF [Erows [_ Eatts]]]]]].
  rewrite Erows in Hin.
  destruct (proj1 (Hr r en) Hin) as [_ [en2 [x [_ [_ Er]]]]].
  destruct (kl_combine (delta_row_eq_dec En1_eq_dec) _ fst
    (fun d => snd (fst d)) rows data HF (r, en) Hin)
    as [[r' en'] [d' [Hp' [E1 [Hd' Hl]]]]].
  cbn in E1. subst r'.
  destruct (proj1 (Hr _ _) Hp') as [_ [en3 [x3 [_ [_ Er']]]]].
  rewrite Er in Er'. injection Er' as E3 _. subst en'. cbn in Hd'. cbn in Hl.
  unfold delta_row_data in Hd'.
  destruct (dl_bind_ok _ _ _ Hd') as [fks [_ Hd2]].
  destruct (dl_bind_ok _ _ _ Hd2) as [atts [Ha Hd3]].
  cbn in Hd3. injection Hd3 as <-. cbn in Hl.
  destruct (dl_map_key3 Att1_eq_dec
    (fun k => delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec M J A k r)
    _ _ _ Ha (att, ty) Hatt) as [v [Hv Hkv]].
  cbn in Hv, Hkv.
  unfold delta_att in Hv.
  destruct (dl_bind_ok _ _ _ Hv) as [img [Ei Hv2]]. apply dl_of_option_ok in Ei.
  destruct (dl_bind_ok _ _ _ Hv2) as [ret [Ey Hv3]].
  destruct (dl_bind_ok _ _ _ Hv3) as [t [Et Hv4]].
  destruct (ATY_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec J A HRT (snd r) _ _ Ey) as [Te RT].
  pose proof (RT t Et) as Hv5. rewrite Hv4 in Hv5. injection Hv5 as ->.
  exists img, ret, (map fst atts).
  rewrite Eatts. repeat split; [exact Ei|exact Te|exact Hl|exact Hkv].
Qed.

Lemma dic_dl_map_in {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X Y : Type}
    (f : X -> delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Y) :
  forall l res, dl_map f l = dl_ok res -> forall x, In x l -> exists y, f x = dl_ok y.
Proof.
  induction l as [|x0 l IH]; intros res H x Hx; [destruct Hx|]. cbn in H.
  destruct (f x0) as [y|w] eqn:Hx0; [|discriminate].
  destruct (dl_map f l) as [r|w] eqn:Hm; [|discriminate].
  destruct Hx as [<-|Hx]; [exists y; exact Hx0|exact (IH r eq_refl x Hx)].
Qed.

Section GenDelta2.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
          (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
          (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
          (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
          (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
          (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
          (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
          (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
          (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
          (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
          (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
          (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).
  Context (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
          (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
          (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
          (o : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj).
  Context (H : Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A = Spec.delta_inst.dl_ok o).

  Lemma dic_en_img_some e :
    In e (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    exists e2, Spec.base_mapping.map_en_img En1_eq_dec M e = Some e2.
  Proof.
    intro He. pose proof H as H0.
    unfold Spec.delta_inst.delta_inst, dl_bind in H0.
    unfold Spec.delta_inst.delta_rows, dl_bind in H0.
    destruct (dl_map _ (Spec.base_schema.sch_ens _)) as [ls|w] eqn:Hl; [|discriminate].
    destruct (dic_dl_map_in _ _ _ Hl e He) as [y Hy].
    unfold Spec.delta_inst.delta_en in Hy.
    destruct (Spec.base_mapping.map_en_img En1_eq_dec M e) as [e2|]; cbn in Hy; [|discriminate].
    exists e2. reflexivity.
  Qed.

  Lemma dic_rows_shape r en :
    In (r, en) (Spec.delta_inst.dlo_rows o) -> fst r = en.
  Proof.
    intro Hin. rewrite (proj1 (dic_delta_rows_talg V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A o H)) in Hin.
    apply in_concat in Hin. destruct Hin as (bl & Hbl & Hin).
    apply in_map_iff in Hbl. destruct Hbl as (e & <- & _).
    apply in_map_iff in Hin. destruct Hin as (x & Hx & _). injection Hx as <- <-. reflexivity.
  Qed.
End GenDelta2.

Lemma dic_view_in {V Ty Sym En Fk Att Sk AttY Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (o : Spec.delta_inst.delta_out V Ty Sym En Fk Att Sk AttY Obj) e r :
  In r (dv_rows (dic_out_view En_eq_dec Fk_eq_dec Att_eq_dec o) e) ->
  In (r, e) (Spec.delta_inst.dlo_rows o).
Proof.
  cbn. intro Hin. apply in_map_iff in Hin. destruct Hin as ([r' e'] & Hr & Hin). cbn in Hr. subst r'.
  apply filter_In in Hin. destruct Hin as [Hin He]. cbn in He.
  destruct (En_eq_dec e' e) as [->|]; [|discriminate].
  exact (dic_fr_in En_eq_dec _ _ Hin).
Qed.

Lemma dic_tables_path_app {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) (p q : list Fk) :
  forall x, Spec.delta_inst_valid.tables_path Fk_eq_dec J (p ++ q) x
  = match Spec.delta_inst_valid.tables_path Fk_eq_dec J p x with
    | Some y => Spec.delta_inst_valid.tables_path Fk_eq_dec J q y
    | None => None
    end.
Proof.
  induction p as [|k p IH]; intro x; [reflexivity|]. cbn.
  destruct (Spec.base_saturate.sat_fk Fk_eq_dec J k x); [apply IH|reflexivity].
Qed.

Lemma dic_idx_spec {En : Type} (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (L : list (Spec.delta_inst.delta_row En * En)) r :
  In r (map fst L) -> exists i, dic_index En_eq_dec r L 0 = Some i /\ dic_nth_row L i = Some r.
Proof.
  intro Hin. destruct (dic_index_in En_eq_dec L 0 r Hin) as [i Hi].
  destruct (dic_index_nth En_eq_dec L 0 r i Hi) as (j & -> & Hj).
  exists j. split; [exact Hi|exact Hj].
Qed.


(* The composite law. *)
Section Comp.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj : Type}.
  Context (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
          (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
          (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
          (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
          (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
          (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
          (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
          (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
          (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
          (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
          (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
          (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
          (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
          (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
          (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}).
  Context (d : Spec.base_decide.decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                (Spec.base_collage.collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
          (fuel : nat)
          (I : Spec.base_instance.inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
          (J : Spec.base_saturate.sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
          (A : Spec.base_talg.talg V Ty Sym Sk Att3 Obj)
          (M1 : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
          (M2 : Spec.base_mapping.mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
          (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Obj)
          (o : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att3 Obj)
          (o2 : Spec.delta_inst.delta_out V Ty Sym En2 Fk2 Att2 Sk Att3 Obj)
          (J2 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2
                  (Spec.delta_inst.delta_row En2)
                  (Spec.base_talg.talg_gen Sk Att3) Obj)
          (A2 : Spec.base_talg.talg V Ty Sym (Spec.base_talg.talg_gen Sk Att3) Att2 Obj)
          (o12 : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1
                   (Spec.base_talg.talg_gen Sk Att3) Att2 Obj).
  Context (HJ : Spec.base_saturate.saturate_inst En3_eq_dec Fk3_eq_dec Gen_eq_dec d fuel I
                = Spec.base_saturate.run_ok J)
          (HA : Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En3_eq_dec Sym_eq_dec
                  Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  (Spec.base_instance.inst_sch I) (Spec.base_collage.inst_collage I) J
                = Spec.base_talg.ta_ok A)
          (Hc : Spec.base_map_comp.map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Obj_eq_dec M1 M2 = Spec.base_map_comp.cr_ok M)
          (Hens : dic_ens_into En1_eq_dec M1)
          (Hpaths : dic_paths_typed En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec M1)
          (Hone : Spec.base_map_comp.att_images_one_var M2)
          (H : Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
                 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                 En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
               = Spec.delta_inst.dl_ok o)
          (H2 : Spec.delta_inst.delta_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M2 J A
                = Spec.delta_inst.dl_ok o2)
          (Hr : dic_read En2_eq_dec Att2_eq_dec o2 = inl (J2, A2))
          (H12 : Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (Spec.delta_inst.delta_row En2) (Spec.base_talg.talg_gen Sk Att3) Obj
                   V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                   En2_eq_dec Fk2_eq_dec Att2_eq_dec
                   (Spec.delta_inst.delta_row_eq_dec En2_eq_dec)
                   (Spec.base_talg.talg_gen_eq_dec Att3_eq_dec Sk_eq_dec) Obj_eq_dec
                   M1 J2 A2
                 = Spec.delta_inst.dl_ok o12).

  Local Abbreviation L2 := (dic_rows En2_eq_dec o2).
  Local Abbreviation ens1 := (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M1)).
  Local Abbreviation ens2 := (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M2)).
  Local Abbreviation view1 := (dic_out_view En1_eq_dec Fk1_eq_dec Att1_eq_dec o).
  Local Abbreviation view12 := (dic_out_view En1_eq_dec Fk1_eq_dec Att1_eq_dec o12).
  Local Abbreviation view2 := (dic_out_view En2_eq_dec Fk2_eq_dec Att2_eq_dec o2).

  Definition dic_idx (r : Spec.delta_inst.delta_row En2) : nat :=
    match dic_row_id En2_eq_dec o2 r with Some i => i | None => 0 end.

  Definition dic_f (e : En1) (r : Spec.delta_inst.delta_row En1) : Spec.delta_inst.delta_row En1 :=
    match Spec.base_mapping.map_en_img En1_eq_dec M1 e with
    | Some a => (e, dic_idx (a, snd r))
    | None => r
    end.

  Local Ltac imgs :=
    destruct (Proofs.base_map_comp.bt_map_compose_images _ _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec M1 M2 M Hc)
      as (Hsrc & Hdst & Hen & _ & Hfk & _ & Hatt).

  Lemma dic_c_eq : Spec.base_map_comp.sch_equals (Spec.base_mapping.map_dst M1)
                     (Spec.base_mapping.map_src M2).
  Proof.
    exact (dic_compose_equals V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
             Att2_eq_dec Obj_eq_dec M1 M2 M Hc).
  Qed.

  Lemma dic_c_ens2 e a : In e ens1 ->
    Spec.base_mapping.map_en_img En1_eq_dec M1 e = Some a -> In a ens2.
  Proof.
    intros He Ha. destruct dic_c_eq as (Hel & _). apply Hel. exact (Hens e a He Ha).
  Qed.

  Lemma dic_c_fks k :
    Spec.base_saturate.key_lookup Fk2_eq_dec k
      (Spec.base_schema.sch_fks (Spec.base_mapping.map_dst M1))
    = Spec.base_saturate.key_lookup Fk2_eq_dec k
        (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M2)).
  Proof. destruct dic_c_eq as (_ & Hf & _). exact (dic_same_map_key Fk2_eq_dec _ _ Hf k). Qed.

  Lemma dic_c_img e : In e ens1 -> exists a b,
    Spec.base_mapping.map_en_img En1_eq_dec M1 e = Some a
    /\ Spec.base_mapping.map_en_img En2_eq_dec M2 a = Some b
    /\ Spec.base_mapping.map_en_img En1_eq_dec M e = Some b.
  Proof.
    intro He. imgs.
    assert (He' : In e (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)))
      by (rewrite Hsrc; exact He).
    destruct (dic_en_img_some V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A o H e He')
      as [b Hb].
    pose proof Hb as Hb0. rewrite Hen in Hb.
    destruct (Spec.base_mapping.map_en_img En1_eq_dec M1 e) as [a|] eqn:Ea; [|discriminate].
    exists a, b. repeat split; assumption.
  Qed.

  Lemma dic_nodup_J e3 : NoDup (Spec.base_saturate.sat_en En3_eq_dec J e3).
  Proof. exact (dic_sat_en_nodup En3_eq_dec Fk3_eq_dec Gen_eq_dec d fuel I J e3 HJ). Qed.

  Lemma dic_rows_o e : In e ens1 ->
    dv_rows view1 e = map (fun x => ((e, x) : Spec.delta_inst.delta_row En1))
                          (dic_F En1_eq_dec En3_eq_dec M J e).
  Proof.
    intro He. imgs.
    destruct (dic_delta_rows_talg V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A o H) as [Hrows _].
    assert (Hnd : NoDup (dic_F En1_eq_dec En3_eq_dec M J e)).
    { unfold dic_F. destruct (Spec.base_mapping.map_en_img En1_eq_dec M e);
        [apply dic_nodup_J|constructor]. }
    assert (He' : In e (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)))
      by (rewrite Hsrc; exact He).
    pose proof (dic_blocks_rows En1_eq_dec (dic_F En1_eq_dec En3_eq_dec M J) _ e He' Hnd) as B.
    cbn [dv_rows dic_out_view]. unfold dic_rows. rewrite Hrows. exact B.
  Qed.

  Lemma dic_rows_o2 a : In a ens2 ->
    dv_rows view2 a = map (fun x => ((a, x) : Spec.delta_inst.delta_row En2))
                          (dic_F En2_eq_dec En3_eq_dec M2 J a).
  Proof.
    intro Ha.
    destruct (dic_delta_rows_talg V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M2 J A o2 H2) as [Hrows _].
    assert (Hnd : NoDup (dic_F En2_eq_dec En3_eq_dec M2 J a)).
    { unfold dic_F. destruct (Spec.base_mapping.map_en_img En2_eq_dec M2 a);
        [apply dic_nodup_J|constructor]. }
    pose proof (dic_blocks_rows En2_eq_dec (dic_F En2_eq_dec En3_eq_dec M2 J) _ a Ha Hnd) as B.
    cbn [dv_rows dic_out_view]. unfold dic_rows. rewrite Hrows. exact B.
  Qed.

  Lemma dic_rows_o12 e : In e ens1 ->
    dv_rows view12 e = map (fun x => ((e, x) : Spec.delta_inst.delta_row En1))
                           (dic_F En1_eq_dec En2_eq_dec M1 J2 e).
  Proof.
    intro He.
    destruct (dic_delta_rows_talg V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En2_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att3_eq_dec Sk_eq_dec) Obj_eq_dec M1 J2 A2 o12 H12)
      as [Hrows _].
    assert (Hnd : NoDup (dic_F En1_eq_dec En2_eq_dec M1 J2 e)).
    { unfold dic_F. destruct (Spec.base_mapping.map_en_img En1_eq_dec M1 e) as [a|]; [|constructor].
      rewrite (dic_J2_sat_en En2_eq_dec Att2_eq_dec o2 J2 A2 Hr a).
      apply dic_nodup_fst_filter. apply dic_numbered_nodup. }
    pose proof (dic_blocks_rows En1_eq_dec (dic_F En1_eq_dec En2_eq_dec M1 J2) _ e He Hnd) as B.
    cbn [dv_rows dic_out_view]. unfold dic_rows. rewrite Hrows. exact B.
  Qed.

  Lemma dic_L2_rows a x : In a ens2 -> In x (dic_F En2_eq_dec En3_eq_dec M2 J a) ->
    In ((a, x) : Spec.delta_inst.delta_row En2) (map fst L2).
  Proof.
    intros Ha Hx.
    assert (Hin : In ((a, x) : Spec.delta_inst.delta_row En2) (dv_rows view2 a))
      by (rewrite (dic_rows_o2 a Ha); apply in_map; exact Hx).
    cbn [dv_rows dic_out_view] in Hin. apply in_map_iff in Hin. destruct Hin as (p & Hp & Hin).
    apply filter_In in Hin. apply in_map_iff. exists p. split; [exact Hp|exact (proj1 Hin)].
  Qed.

  Lemma dic_L2_entity i r : dic_nth_row L2 i = Some r ->
    In (r, fst r) (Spec.delta_inst.dlo_rows o2).
  Proof.
    intro Hi. destruct (dic_nth_row_in L2 i r Hi) as (en & Hin).
    pose proof (dic_fr_in En2_eq_dec _ _ Hin) as Hin'.
    pose proof (dic_rows_shape V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M2 J A o2 H2 r en Hin')
      as E.
    rewrite E. exact Hin'.
  Qed.

  Lemma dic_sat_en_o12 a : In a ens2 ->
    Spec.base_saturate.sat_en En2_eq_dec J2 a
    = map (fun x => dic_idx (a, x)) (dic_F En2_eq_dec En3_eq_dec M2 J a).
  Proof.
    intro Ha. rewrite (dic_J2_sat_en En2_eq_dec Att2_eq_dec o2 J2 A2 Hr a).
    rewrite (dic_numbered_filter En2_eq_dec
      (fun p : Spec.delta_inst.delta_row En2 * En2 => if En2_eq_dec (snd p) a then true else false)
      L2 0 (dic_L_nodup En2_eq_dec o2)).
    pose proof (dic_rows_o2 a Ha) as R. cbn [dv_rows dic_out_view] in R.
    transitivity (map dic_idx (map fst (filter
      (fun p : Spec.delta_inst.delta_row En2 * En2 => if En2_eq_dec (snd p) a then true else false)
      L2))).
    { rewrite map_map. apply map_ext. intro p. unfold dic_idx, dic_row_id. reflexivity. }
    rewrite R, map_map. reflexivity.
  Qed.

  Lemma dic_idx_row a x : In a ens2 -> In x (dic_F En2_eq_dec En3_eq_dec M2 J a) ->
    dic_nth_row L2 (dic_idx (a, x)) = Some (a, x).
  Proof.
    intros Ha Hx.
    destruct (dic_idx_spec En2_eq_dec L2 (a, x) (dic_L2_rows a x Ha Hx)) as (i & Hi & Hn).
    unfold dic_idx, dic_row_id. rewrite Hi. exact Hn.
  Qed.

  Lemma dic_row_o e r : In e ens1 -> In r (dv_rows view1 e) -> exists a b x,
    Spec.base_mapping.map_en_img En1_eq_dec M1 e = Some a
    /\ Spec.base_mapping.map_en_img En2_eq_dec M2 a = Some b
    /\ Spec.base_mapping.map_en_img En1_eq_dec M e = Some b
    /\ r = (e, x)
    /\ In x (dic_F En2_eq_dec En3_eq_dec M2 J a)
    /\ In a ens2
    /\ dic_f e r = (e, dic_idx (a, x))
    /\ In (dic_f e r) (dv_rows view12 e).
  Proof.
    intros He Hr0. destruct (dic_c_img e He) as (a & b & Ha & Hb & Hm).
    rewrite (dic_rows_o e He) in Hr0. apply in_map_iff in Hr0. destruct Hr0 as (x & Ex & Hx).
    subst r.
    assert (Hx' : In x (dic_F En2_eq_dec En3_eq_dec M2 J a)).
    { unfold dic_F in Hx |- *. rewrite Hm in Hx. rewrite Hb. exact Hx. }
    pose proof (dic_c_ens2 e a He Ha) as Ha2.
    assert (Hf : dic_f e (e, x) = (e, dic_idx (a, x))) by (unfold dic_f; rewrite Ha; reflexivity).
    exists a, b, x.
    split; [exact Ha|]. split; [exact Hb|]. split; [exact Hm|]. split; [reflexivity|].
    split; [exact Hx'|]. split; [exact Ha2|]. split; [exact Hf|].
    rewrite Hf, (dic_rows_o12 e He). apply in_map_iff. exists (dic_idx (a, x)).
    split; [reflexivity|]. unfold dic_F at 1. rewrite Ha.
    rewrite (dic_sat_en_o12 a Ha2). apply in_map_iff. exists x. split; [reflexivity|exact Hx'].
  Qed.

  Lemma dic_cl_rows e : In e ens1 -> map (dic_f e) (dv_rows view1 e) = dv_rows view12 e.
  Proof.
    intro He. destruct (dic_c_img e He) as (a & b & Ha & Hb & Hm).
    pose proof (dic_c_ens2 e a He Ha) as Ha2.
    rewrite (dic_rows_o e He), (dic_rows_o12 e He), map_map.
    unfold dic_F. rewrite Hm, Ha. rewrite (dic_sat_en_o12 a Ha2). unfold dic_F. rewrite Hb.
    rewrite map_map. apply map_ext. intro x. unfold dic_f. rewrite Ha. reflexivity.
  Qed.

  Lemma dic_cl_inj e r s : In e ens1 -> In r (dv_rows view1 e) -> In s (dv_rows view1 e) ->
    dic_f e r = dic_f e s -> r = s.
  Proof.
    intros He Hr0 Hs0 Heq.
    destruct (dic_row_o e r He Hr0) as (a & b & x & Ha & _ & _ & Er & Hx & Ha2 & Hf & _).
    destruct (dic_row_o e s He Hs0) as (a' & b' & x' & Ha' & _ & _ & Es & Hx' & _ & Hf' & _).
    rewrite Ha in Ha'. injection Ha' as Ea. subst a'.
    rewrite Hf, Hf' in Heq. injection Heq as Hi.
    pose proof (dic_idx_row a x Ha2 Hx) as N1. pose proof (dic_idx_row a x' Ha2 Hx') as N2.
    rewrite Hi in N1. rewrite N1 in N2. injection N2 as Ex. subst r s x'. reflexivity.
  Qed.

  Lemma dic_path (p1 : list Fk2) : forall a b i x y1 imgs,
    dic_path_end En2_eq_dec Fk2_eq_dec
      (Spec.base_schema.sch_fks (Spec.base_mapping.map_dst M1)) a p1 = Some b ->
    map (Spec.base_mapping.map_fk_img Fk2_eq_dec M2) p1 = map Some imgs ->
    dic_nth_row L2 i = Some (a, x) ->
    Spec.delta_inst_valid.tables_path Fk2_eq_dec J2 p1 i = Some y1 ->
    exists y, Spec.delta_inst_valid.tables_path Fk3_eq_dec J (concat (map snd imgs)) x = Some y
      /\ dic_nth_row L2 y1 = Some (b, y).
  Proof.
    induction p1 as [|k p1 IH]; intros a b i x y1 imgs Hpe Him Hi Ht.
    - cbn [dic_path_end] in Hpe. cbn [Spec.delta_inst_valid.tables_path] in Ht.
      injection Hpe as Eb. injection Ht as Ey. subst b y1.
      destruct imgs as [|? ?]; cbn [map] in Him; [|discriminate Him].
      exists x. split; [reflexivity|exact Hi].
    - cbn [dic_path_end] in Hpe. rewrite (dic_c_fks k) in Hpe.
      destruct (Spec.base_saturate.key_lookup Fk2_eq_dec k
                  (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M2))) as [[s t]|] eqn:Ek;
        [|discriminate Hpe].
      destruct (En2_eq_dec s a) as [Es|]; [subst s|discriminate Hpe].
      destruct imgs as [|img imgs]; cbn [map] in Him; [discriminate Him|].
      injection Him as Himg Him.
      cbn [Spec.delta_inst_valid.tables_path] in Ht.
      destruct (Spec.base_saturate.sat_fk Fk2_eq_dec J2 k i) as [j|] eqn:Ej; [|discriminate Ht].
      destruct (dic_J2_fk En2_eq_dec Fk2_eq_dec Att2_eq_dec o2 J2 A2 Hr k i j Ej)
        as (r & en & l & r' & Hnl & Hl & Hk & Hj).
      pose proof (dic_NL_row En2_eq_dec o2 i r en Hnl) as Hi'. rewrite Hi in Hi'.
      injection Hi' as Er. subst r.
      pose proof (dic_L2_entity i (a, x) Hi) as Hrow. cbn [fst] in Hrow.
      assert (Hfrom : In (k, t) (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec
                                   (Spec.base_mapping.map_src M2) a)).
      { unfold Spec.base_saturate.fks_from. exact (dic_in_from Fk2_eq_dec En2_eq_dec _ k a t Ek). }
      destruct (delta_inst_fks_proof _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  M2 J A o2 (a, x) a t k H2 Hrow Hfrom) as (q & p & y & fl & Hq & Hp & Hfl & Hky).
      unfold dic_row_eq_dec in Hl. rewrite Hfl in Hl. injection Hl as El. subst l.
      rewrite Hky in Hk. injection Hk as Er'. subst r'.
      unfold dic_row_id in Hj.
      destruct (dic_index_nth En2_eq_dec L2 0 (t, y) j Hj) as (j' & Ej' & Hj').
      cbn in Ej'. subst j'.
      rewrite Hq in Himg. injection Himg as Eimg. subst img.
      destruct (IH t b j y y1 imgs Hpe Him Hj' Ht) as (y' & Hy' & Hb).
      exists y'. split; [|exact Hb].
      cbn [map concat snd]. rewrite dic_tables_path_app. cbn [snd] in Hp. rewrite Hp. exact Hy'.
  Qed.

  Lemma dic_cl_fks k e e' r :
    Spec.base_saturate.key_lookup Fk1_eq_dec k
      (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M1)) = Some (e, e') ->
    In e ens1 -> In r (dv_rows view1 e) ->
    exists y, dv_fk view1 r k = Some y /\ dv_fk view12 (dic_f e r) k = Some (dic_f e' y).
  Proof.
    intros Hk He Hr0. imgs.
    destruct (dic_row_o e r He Hr0) as (a & b & x & Ha & Hb & Hm & Er & Hx & Ha2 & Hf & Hin12).
    subst r. rewrite Hf in Hin12 |- *.
    pose proof (dic_view_in En1_eq_dec Fk1_eq_dec Att1_eq_dec o e (e, x) Hr0) as Hro.
    pose proof (dic_view_in En1_eq_dec Fk1_eq_dec Att1_eq_dec o12 e _ Hin12) as Hro12.
    assert (Hfrom1 : In (k, e') (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                                   (Spec.base_mapping.map_src M1) e)).
    { unfold Spec.base_saturate.fks_from. exact (dic_in_from Fk1_eq_dec En1_eq_dec _ k e e' Hk). }
    assert (Hfrom : In (k, e') (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                                  (Spec.base_mapping.map_src M) e)) by (rewrite Hsrc; exact Hfrom1).
    destruct (delta_inst_fks_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                M J A o (e, x) e e' k H Hro Hfrom) as (q & p & y & fl & Hq & Hp & Hfl & Hky).
    destruct (delta_inst_fks_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En2_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att3_eq_dec Sk_eq_dec) Obj_eq_dec
                M1 J2 A2 o12 _ e e' k H12 Hro12 Hfrom1)
      as (q1 & p1 & y1 & fl1 & Hq1 & Hp1 & Hfl1 & Hky1).
    destruct (Hfk k q1 p1 Hq1) as (e3 & imgs0 & He3 & Himgs & HqM).
    rewrite Hq in HqM. injection HqM as Eq Ep. subst q p.
    destruct (Hpaths k e e' q1 p1 Hk Hq1) as (a' & b' & Ha' & Hb' & Hpe).
    rewrite Ha in Ha'. injection Ha' as Ea. subst a'.
    cbn [snd] in Hp. cbn [snd] in Hp1.
    pose proof (dic_idx_row a x Ha2 Hx) as Hix.
    destruct (dic_path p1 a b' (dic_idx (a, x)) x y1 imgs0 Hpe Himgs Hix Hp1) as (y' & Hy' & Hny).
    rewrite Hp in Hy'. injection Hy' as Ey. subst y'.
    exists (e', y). split.
    - cbn [dv_fk dic_out_view]. unfold dic_row_eq_dec. rewrite Hfl. exact Hky.
    - cbn [dv_fk dic_out_view]. unfold dic_row_eq_dec. rewrite Hfl1. rewrite Hky1.
      unfold dic_f. rewrite Hb'. unfold dic_idx, dic_row_id. cbn [snd].
      rewrite (dic_nth_index En2_eq_dec L2 (dic_L_nodup En2_eq_dec o2) y1 0 (b', y) Hny).
      reflexivity.
  Qed.

  Lemma dic_cl_atts a0 e ty r :
    Spec.base_saturate.key_lookup Att1_eq_dec a0
      (Spec.base_schema.sch_atts (Spec.base_mapping.map_src M1)) = Some (e, ty) ->
    In e ens1 -> In r (dv_rows view1 e) ->
    exists u w, dv_att view1 r a0 = Some u /\ dv_att view12 (dic_f e r) a0 = Some w
      /\ dic_unfold En2_eq_dec Att2_eq_dec o2 w = Some u.
  Proof.
    intros Hk He Hr0. imgs.
    destruct (dic_row_o e r He Hr0) as (a & b & x & Ha & Hb & Hm & Er & Hx & Ha2 & Hf & Hin12).
    subst r. rewrite Hf in Hin12 |- *.
    pose proof (dic_view_in En1_eq_dec Fk1_eq_dec Att1_eq_dec o e (e, x) Hr0) as Hro.
    pose proof (dic_view_in En1_eq_dec Fk1_eq_dec Att1_eq_dec o12 e _ Hin12) as Hro12.
    assert (Hfrom1 : In (a0, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                                    (Spec.base_mapping.map_src M1) e)).
    { unfold Spec.base_talg.atts_from. exact (dic_in_from Att1_eq_dec En1_eq_dec _ a0 e ty Hk). }
    assert (Hfrom : In (a0, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                                   (Spec.base_mapping.map_src M) e)) by (rewrite Hsrc; exact Hfrom1).
    pose proof HJ as HS. unfold Spec.base_saturate.saturate_inst in HS.
    destruct (delta_inst_atts_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                M d fuel _ _ J A o (e, x) e a0 ty HS HA H Hro Hfrom)
      as (img & u & al & Himg & Hev & Hal & Hu).
    destruct (dic_atts_gen V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En2_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att3_eq_dec Sk_eq_dec) Obj_eq_dec
                M1 J2 A2 o12 _ e a0 ty
                (fun y a1 w Hw => dic_A2_HRT En2_eq_dec Fk2_eq_dec Att2_eq_dec o2 J2 A2 Hr _ y a1 w Hw)
                H12 Hro12 Hfrom1)
      as (img1 & v12 & al1 & Himg1 & Hev1 & Hal1 & Hv12).
    cbn [snd] in Hev1.
    pose proof (dic_idx_row a x Ha2 Hx) as Hix.
    destruct (dic_ev En2_eq_dec Fk2_eq_dec Att2_eq_dec o2 J2 A2 Hr
                (Spec.base_talg.talg_gen_eq_dec Att3_eq_dec Sk_eq_dec) _ _ (a, x) _ Hix Hev1)
      as (v' & Hov & Hrel).
    destruct v' as [rr|w']; cbn [dic_rel] in Hrel; [contradiction|].
    assert (Honly : forall a1 im,
      Spec.base_mapping.map_att_img Att2_eq_dec M2 a1 = Some im ->
      Spec.delta_inst_valid.only_var V_eq_dec (Spec.base_mapping.ai_var im)
        (Spec.base_mapping.ai_term im) = true).
    { intros a1 im Him. apply dic_only_var. intros z Hz. apply (Hone a1 im z); [|exact Hz].
      unfold Spec.base_mapping.map_att_img in Him. rewrite dic_assoc_key in Him.
      exact (key_lookup_In Att2_eq_dec a1 _ im Him). }
    pose proof (dic_L2_entity _ (a, x) Hix) as Hrow2. cbn [fst] in Hrow2.
    destruct (delta_inst_terms_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                M2 d fuel _ _ J A o2 (a, x) a _ (inr w') HS HA H2 Honly Hrow2 Hov)
      as (t2 & Ht2 & Hev2).
    destruct (Hatt a0 img1 Himg1) as (e3 & t & _ & Htr & HimgM).
    rewrite Himg in HimgM. injection HimgM as Ei. subst img.
    cbn [Spec.base_mapping.ai_term] in Hev.
    unfold Spec.base_mapping_eqs.trans_sch in Ht2. rewrite Htr in Ht2.
    injection Ht2 as Et. subst t2.
    cbn [snd Spec.delta_inst_valid.val_strip] in Hev2. cbn [snd] in Hev. rewrite Hev in Hev2.
    injection Hev2 as Eu. subst u.
    exists w', v12. split; [|split].
    - cbn [dv_att dic_out_view]. unfold dic_row_eq_dec. rewrite Hal. exact Hu.
    - cbn [dv_att dic_out_view]. unfold dic_row_eq_dec. rewrite Hal1. exact Hv12.
    - exact Hrel.
  Qed.

  Lemma dic_comp :
    (exists f, dic_iso Fk1_eq_dec Att1_eq_dec (Spec.base_mapping.map_src M1) view1 view12 f
                 (dic_unfold En2_eq_dec Att2_eq_dec o2))
    /\ Spec.delta_inst.dlo_talg o = A.
  Proof.
    split.
    - exists dic_f. unfold dic_iso.
      split; [exact dic_cl_rows|]. split; [exact dic_cl_inj|].
      split; [exact dic_cl_fks|exact dic_cl_atts].
    - exact (proj2 (dic_delta_rows_talg V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A o H)).
  Qed.
End Comp.

Lemma delta_comp_iso_proof : delta_comp_iso.
Proof.
  unfold delta_comp_iso. intros. eapply dic_comp; eassumption.
Qed.

