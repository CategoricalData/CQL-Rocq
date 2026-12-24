(* sbc_step_done_nulls: when the chase ends done, J's nulls are the
   images under t of I's nulls, one-to-one. *)
From Stdlib Require Import List Permutation Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_query Spec.eval_query_redundancy
  Spec.base_transform_id_comp Spec.rel_colimit.
From CqlCoq Require Import Proofs.sigma_by_chase_iface.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* A. Lists.                                                           *)
(* ------------------------------------------------------------------ *)

Lemma sdn_fk_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (p : K * X) :
  In p (first_keys dec l) -> In p l.
Proof.
  induction l as [|[k v] l IH]; simpl; [tauto|].
  intros [H|H]; [auto|].
  apply filter_In in H as [H _]. right. apply IH; auto.
Qed.

Lemma sdn_fk_keys {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) :
  In k (map fst l) -> In k (map fst (first_keys dec l)).
Proof.
  induction l as [|[k' v] l IH]; simpl; [tauto|].
  intros [H|H]; [auto|].
  destruct (dec k k') as [E|E]; [left; auto|right].
  specialize (IH H). apply in_map_iff in IH as [q [Eq Hq]].
  apply in_map_iff. exists q. split; auto. apply filter_In. split; auto.
  subst k. destruct (dec (fst q) k'); congruence.
Qed.

Lemma sdn_filter_true {A : Type} (f : A -> bool) (l : list A) :
  (forall x, In x l -> f x = true) -> filter f l = l.
Proof.
  induction l as [|a l IH]; simpl; intros H; [auto|].
  rewrite (H a (or_introl eq_refl)). f_equal. apply IH. auto.
Qed.

Lemma sdn_nodup_filter {K X : Type} (f : K * X -> bool) (l : list (K * X)) :
  NoDup (map fst l) -> NoDup (map fst (filter f l)).
Proof.
  induction l as [|a l IH]; simpl; intros H; [constructor|].
  inversion H as [|? ? Hn Hd]; subst.
  destruct (f a); simpl; auto.
  constructor; auto.
  intros Hin. apply Hn. apply in_map_iff in Hin as [q [E Hq]].
  apply filter_In in Hq as [Hq _]. apply in_map_iff. eauto.
Qed.

Lemma sdn_fk_nodup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) :
  NoDup (map fst (first_keys dec l)).
Proof.
  induction l as [|[k v] l IH]; simpl; [constructor|].
  constructor.
  - intros Hin. apply in_map_iff in Hin as [q [E Hq]].
    apply filter_In in Hq as [_ Hq]. destruct (dec (fst q) k); congruence.
  - apply sdn_nodup_filter; auto.
Qed.

Lemma sdn_fk_of_nodup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) :
  NoDup (map fst l) -> first_keys dec l = l.
Proof.
  induction l as [|[k v] l IH]; simpl; intros H; [auto|].
  inversion H as [|? ? Hn Hd]; subst.
  rewrite (IH Hd). f_equal. apply sdn_filter_true.
  intros q Hq. destruct (dec (fst q) k) as [E|E]; auto.
  exfalso. apply Hn. subst k. apply in_map; auto.
Qed.

Lemma sdn_fk_idem {K X : Type} (dec dec' : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) :
  first_keys dec' (first_keys dec l) = first_keys dec l.
Proof. apply sdn_fk_of_nodup, sdn_fk_nodup. Qed.

Lemma sdn_filter_map {A B : Type} (f : B -> bool) (g : A -> B) (l : list A) :
  filter f (map g l) = map g (filter (fun x => f (g x)) l).
Proof.
  induction l as [|a l IH]; simpl; [auto|].
  destruct (f (g a)); simpl; rewrite IH; auto.
Qed.

Lemma sdn_fk_map_inj {K K' X : Type}
    (dec : forall x y : K, {x = y} + {x <> y})
    (dec' : forall x y : K', {x = y} + {x <> y})
    (f : K -> K') (Hf : forall a b, f a = f b -> a = b) (l : list (K * X)) :
  first_keys dec' (map (fun p => (f (fst p), snd p)) l)
  = map (fun p => (f (fst p), snd p)) (first_keys dec l).
Proof.
  induction l as [|[k v] l IH]; simpl; [auto|].
  f_equal. rewrite IH, sdn_filter_map. f_equal.
  apply filter_ext. intros [a b]; simpl.
  destruct (dec' (f a) (f k)) as [E|E]; destruct (dec a k) as [E'|E'];
    try reflexivity; exfalso.
  - apply E'; apply Hf; exact E.
  - apply E; subst; reflexivity.
Qed.

Lemma sdn_flat_map_nil {A B : Type} (f : A -> list B) (l : list A) :
  (forall x, In x l -> f x = []) -> flat_map f l = [].
Proof.
  induction l as [|a l IH]; simpl; intros H; [auto|].
  rewrite (H a (or_introl eq_refl)). simpl. apply IH. auto.
Qed.

Lemma sdn_dedup_by_in {A : Type} (eqb : A -> A -> bool) (l : list A) (x : A) :
  In x (dedup_by eqb l) -> In x l.
Proof.
  induction l as [|a l IH]; simpl; [tauto|].
  intros [H|H]; [auto|]. apply filter_In in H as [H _]. auto.
Qed.

Lemma sdn_al_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [discriminate|].
  destruct (dec k k') as [E|E]; [intros H; injection H as <-; subst; auto|].
  intros H; right; auto.
Qed.

Lemma sdn_al_map {K X Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (f : K -> Y) (l : list (K * X)) (k : K) :
  In k (map fst l) ->
  assoc_lookup dec k (map (fun p => (fst p, f (fst p))) l) = Some (f k).
Proof.
  induction l as [|[k' v'] l IH]; simpl; [tauto|].
  destruct (dec k k') as [E|E]; [subst; auto|].
  intros [H|H]; [congruence|auto].
Qed.

Lemma sdn_filter_nil {A : Type} (f : A -> bool) (l : list A) (x : A) :
  filter f l = [] -> In x l -> f x = false.
Proof.
  intros H Hx. destruct (f x) eqn:E; [|auto].
  assert (In x (filter f l)) by (apply filter_In; auto).
  rewrite H in H0. destruct H0.
Qed.

(* Destruct, one after another, the scrutinees of the matches in H,
   dropping the branches where H is an inl/inr clash. *)
Ltac sdn_dm H :=
  repeat (match type of H with
          | context [match ?x with _ => _ end] =>
              let E := fresh "E" in destruct x eqn:E
          end; try discriminate H).

(* ------------------------------------------------------------------ *)
(* B. The chase's queries have only entity-sorted FROM entries.        *)
(* ------------------------------------------------------------------ *)

Definition sdn_qgood {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) : Prop :=
  forall e b, In (e, b) (q_ens Q) ->
    forall p, In p (qb_from b) -> exists en, snd p = inl en.

Section QGood.
  Context {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}).

  Lemma sdn_qr_elim_good v en2 t
      (Q Q' : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) :
    qr_elim V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec v en2 t Q = inl Q' ->
    sdn_qgood Q -> sdn_qgood Q'.
  Proof.
    intros H HQ. unfold qr_elim in H. sdn_dm H.
    injection H as <-. unfold sdn_qgood; simpl.
    intros e b Hin p Hp. unfold qr_elim_ens in Hin.
    apply in_map_iff in Hin as [[e0 b0] [Eq Hq]]. simpl in Eq.
    destruct (En2_eq_dec e0 en2).
    - injection Eq as <- <-. unfold qr_elim_block in Hp; simpl in Hp.
      unfold qr_drop_key in Hp. apply filter_In in Hp as [Hp _].
      eapply HQ; eauto.
    - injection Eq as <- <-. eapply HQ; eauto.
  Qed.

  Lemma sdn_loop_sk_good fuel :
    forall (Q Q' : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    qr_loop_sk V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec fuel Q = inl Q' ->
    sdn_qgood Q -> sdn_qgood Q'.
  Proof.
    induction fuel as [|n IH]; intros Q Q' H HQ; simpl in H; sdn_dm H.
    - injection H as <-; auto.
    - eapply IH; [exact H|]. eapply sdn_qr_elim_good; eauto.
    - injection H as <-; auto.
  Qed.

  Lemma sdn_loop_gen_good fuel :
    forall (Q Q' : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    qr_loop_gen V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec fuel Q = inl Q' ->
    sdn_qgood Q -> sdn_qgood Q'.
  Proof.
    induction fuel as [|n IH]; intros Q Q' H HQ; cbn [qr_loop_gen] in H;
      sdn_dm H;
      first [ eapply sdn_loop_sk_good; eauto; fail
            | eapply IH; [exact H|]; eapply sdn_qr_elim_good; eauto ].
  Qed.

  Lemma sdn_make_query_good b fuel
      (Q Q' : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) :
    q_make_query V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Obj_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec b fuel Q = inl Q' ->
    sdn_qgood Q -> sdn_qgood Q'.
  Proof.
    unfold q_make_query, q_remove_redundant_vars. destruct b.
    - apply sdn_loop_gen_good.
    - intros H; injection H as <-; auto.
  Qed.
End QGood.

Definition sdn_all_en {V Ty En : Type} (l : list (V * sort Ty En)) : Prop :=
  forall p, In p l -> exists en, snd p = s_en en.

Lemma sdn_ed_query_good {V Ty En Sym Fk Att Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (S : schema V Ty En Sym Fk Att Obj) (x : ed V Ty En Sym Fk Att Obj) :
  sdn_all_en (ed_as x ++ ed_es x) ->
  sdn_qgood (ch_ed_query V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
               Obj_eq_dec S x).
Proof.
  intros Hal e b Hin p Hp. unfold ch_ed_query in Hin. cbn [q_ens In] in Hin.
  destruct Hin as [E|[E|[]]]; injection E as <- <-; cbn [qb_from] in Hp;
    apply in_map_iff in Hp as [q [<- Hq]]; cbn [snd].
  - unfold ch_front_ctx, dedup_keys in Hq. apply sdn_dedup_by_in in Hq.
    destruct (Hal q) as [en E]; [apply in_or_app; left; auto|].
    rewrite E. exists en; reflexivity.
  - unfold ch_back_ctx, dedup_keys in Hq. apply sdn_dedup_by_in in Hq.
    apply in_app_or in Hq as [Hq|Hq].
    + apply in_map_iff in Hq as [r [<- Hr]]. cbn [snd].
      destruct (assoc_lookup V_eq_dec (fst r) (ed_es x)) as [s|] eqn:El.
      * apply sdn_al_in in El.
        destruct (Hal (fst r, s)) as [en E]; [apply in_or_app; right; auto|].
        cbn [snd] in E. rewrite E. exists en; reflexivity.
      * destruct (Hal r) as [en E]; [apply in_or_app; left; auto|].
        rewrite E. exists en; reflexivity.
    + destruct (Hal q) as [en E]; [apply in_or_app; right; auto|].
      rewrite E. exists en; reflexivity.
Qed.

Lemma sdn_ftv_all_en {V Ty En Sym Fk Att Obj : Type} :
  forall (l : list (ed V Ty En Sym Fk Att Obj)) i,
  ch_first_type_var_from i l = None ->
  forall x, In x l -> sdn_all_en (ed_as x ++ ed_es x).
Proof.
  induction l as [|a l IH]; intros i H x Hx; [destruct Hx|].
  cbn [ch_first_type_var_from] in H.
  destruct (ch_type_var_of (ed_as a ++ ed_es a)) eqn:Et; [discriminate|].
  destruct Hx as [<-|Hx]; [|eapply IH; eauto].
  intros [v s] Hp. unfold ch_type_var_of in Et.
  destruct (filter _ _) eqn:Ef; [|discriminate].
  pose proof (sdn_filter_nil _ _ _ Ef Hp) as F. cbn [snd] in F |- *.
  destruct s as [ty|en]; [discriminate|eauto].
Qed.

Section Triggers.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat).

  Lemma sdn_ed_triggers_good (S : schema V Ty En Sym Fk Att Obj)
      (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) i x ts :
    sdn_all_en (ed_as x ++ ed_es x) ->
    ch_ed_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel S I i x = inl ts ->
    forall tr, In tr ts -> sdn_qgood (chtr_query tr).
  Proof.
    intros Hal H tr Htr. unfold ch_ed_triggers in H. sdn_dm H.
    all: injection H as <-.
    all: first [ destruct Htr | idtac ].
    apply in_map_iff in Htr as [e0 [<- _]]. cbn [chtr_query].
    match goal with
    | Hq : ch_get_q _ _ _ _ _ _ _ _ _ _ = inl _ |- _ =>
        unfold ch_get_q in Hq; eapply sdn_make_query_good; [exact Hq|]
    end.
    apply sdn_ed_query_good; auto.
  Qed.

  Lemma sdn_triggers_from_good (S : schema V Ty En Sym Fk Att Obj)
      (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) :
    forall l i ts,
    (forall x, In x l -> sdn_all_en (ed_as x ++ ed_es x)) ->
    ch_triggers_from V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel S I i l = inl ts ->
    forall tr, In tr ts -> sdn_qgood (chtr_query tr).
  Proof.
    induction l as [|x l IH]; intros i ts Hal H tr Htr.
    - cbn [ch_triggers_from] in H. injection H as <-. destruct Htr.
    - cbn [ch_triggers_from] in H. sdn_dm H. injection H as <-.
      apply in_app_or in Htr as [Htr|Htr].
      + eapply sdn_ed_triggers_good; eauto. apply Hal; left; auto.
      + eapply IH; eauto. intros y Hy; apply Hal; right; auto.
  Qed.

  Lemma sdn_triggers_good (C : constraints V Ty En Sym Fk Att Obj)
      (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) ts :
    ch_first_type_var C = None ->
    ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel C I = inl ts ->
    forall tr, In tr ts -> sdn_qgood (chtr_query tr).
  Proof.
    intros Hf H. unfold ch_triggers in H. eapply sdn_triggers_from_good; [|exact H].
    intros x Hx. eapply sdn_ftv_all_en; eauto.
  Qed.
End Triggers.

(* ------------------------------------------------------------------ *)
(* C. A round's pieces: no nulls in the fronts and backs; colimits.    *)
(* ------------------------------------------------------------------ *)

Lemma sdn_qb_sks_nil {V Ty En1 : Type} (l : list (V * (En1 + Ty))) :
  (forall p, In p l -> exists en, snd p = inl en) -> qb_sks_of l = [].
Proof.
  induction l as [|[v [en|ty]] l IH]; intros H; cbn; auto.
  - apply IH. intros p Hp. apply H. right; auto.
  - destruct (H (v, inr ty)) as [en E]; [left; auto|discriminate].
Qed.

Lemma sdn_fk_transform_nil {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) k AE :
  q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl AE -> sdn_qgood Q ->
  inst_sks (tf_src AE) = [] /\ inst_sks (tf_dst AE) = [].
Proof.
  unfold q_fk_transform. intros H HQ. sdn_dm H. injection H as <-.
  cbn [tf_src tf_dst]. unfold qb_frozen; cbn [inst_sks].
  split; apply sdn_qb_sks_nil; intros pp Hpp;
    match goal with
    | Hb : q_block_of _ _ _ = Some ?b, Hpp : In pp (qb_from ?b) |- _ =>
        unfold q_block_of in Hb; apply sdn_al_in in Hb; exact (HQ _ _ Hb pp Hpp)
    end.
Qed.

Section Parts.
  Context {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (T : sat_tables V Ty En Sym Fk Att G S Obj).

  Lemma sdn_trigger_parts_nil k (tr : ch_trigger V Ty En Sym Fk Att G S Obj)
      (p : ch_parts V Ty En Sym Fk Att Gen Sk Obj) :
    sdn_qgood (chtr_query tr) ->
    ch_trigger_parts V_eq_dec inj_g inj_s T k tr = inl p ->
    inst_sks (chp_front p) = [] /\ inst_sks (chp_back p) = [].
  Proof.
    intros HQ H. unfold ch_trigger_parts in H. sdn_dm H. injection H as <-.
    cbn [chp_front chp_back].
    match goal with
    | Ha : q_fk_transform _ _ _ _ = inl _ |- _ =>
        exact (sdn_fk_transform_nil _ _ _ _ _ Ha HQ)
    end.
  Qed.

  Lemma sdn_all_parts_nil :
    forall ts k ps,
    (forall tr, In tr ts -> sdn_qgood (chtr_query tr)) ->
    ch_all_parts V_eq_dec inj_g inj_s T k ts = inl ps ->
    forall p, In p ps -> inst_sks (chp_front p) = [] /\ inst_sks (chp_back p) = [].
  Proof.
    induction ts as [|tr ts IH]; intros k ps Hg H p Hp; cbn [ch_all_parts] in H.
    - injection H as <-. destruct Hp.
    - sdn_dm H. injection H as <-. destruct Hp as [<-|Hp].
      + eapply sdn_trigger_parts_nil; eauto. apply Hg; left; auto.
      + eapply IH; eauto. intros tr' Ht; apply Hg; right; auto.
  Qed.
End Parts.

Section Colim.
  Context {V Ty En Sym Fk Att Gen Sk Obj N E : Type}
    (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
    (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).

  Lemma sdn_colimit_ok o d fuel (sc : schema V Ty En Sym Fk Att Obj)
      (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E) oa :
    colimit N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec o d fuel sc D
      = cl_ok oa ->
    inst_sks (cl_out_pres oa)
      = flat_map (node_sks Sk_eq_dec) (first_keys N_eq_dec (dg_insts D)) /\
    exists T,
      talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        (colim_pair_eq_dec N_eq_dec Gen_eq_dec)
        (colim_pair_eq_dec N_eq_dec Sk_eq_dec) Obj_eq_dec
        (inst_sch (cl_out_pres oa)) (inst_collage (cl_out_pres oa)) T
      = ta_ok (cl_out_talg oa).
  Proof.
    unfold colimit. intros H. sdn_dm H. injection H as <-. cbn.
    match goal with
    | Hp : colim_pres _ _ _ _ _ _ = inl _ |- _ =>
        unfold colim_pres in Hp; sdn_dm Hp; injection Hp as <-
    end.
    cbn. split; [reflexivity|]. eauto.
  Qed.
End Colim.

Lemma sdn_talg_nulls {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    sc (C : collage V Ty En Sym Fk Att Gen Sk Obj) T A :
  talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = ta_ok A ->
  sbc_talg_nulls A = first_keys Sk_eq_dec (col_sks C).
Proof.
  unfold talg_of. intros H. sdn_dm H. injection H as <-.
  unfold sbc_talg_nulls; cbn [talg_sks]. unfold talg_gens.
  rewrite flat_map_app.
  rewrite (sdn_flat_map_nil _ (flat_map _ _)), app_nil_r.
  - induction (first_keys Sk_eq_dec (col_sks C)) as [|[s ty] l IH];
      cbn; [auto|]. rewrite IH; auto.
  - intros y Hy. apply in_flat_map in Hy as [en [_ Hy]].
    apply in_flat_map in Hy as [x0 [_ Hy]].
    apply in_map_iff in Hy as [q [<- _]]. reflexivity.
Qed.

Lemma sdn_coproduct_nil {V Ty En Sym Fk Att Obj : Type}
    (ps : list (nat * inst_pres V Ty En Sym Fk Att V V Obj))
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) :
  (forall p, In p ps -> inst_sks (snd p) = []) ->
  flat_map (node_sks V_eq_dec)
    (first_keys Nat.eq_dec (dg_insts (ch_coproduct ps))) = [].
Proof.
  intros H. apply sdn_flat_map_nil. intros y Hy.
  apply sdn_fk_in in Hy. cbn [ch_coproduct dg_insts] in Hy.
  unfold node_sks. rewrite (H y Hy). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* D. One round.                                                       *)
(* ------------------------------------------------------------------ *)

Section Round.
  Context {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (G_eq_dec   : forall x y : G,   {x = y} + {x <> y})
    (S_eq_dec   : forall x y : S,   {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (Hinj : forall a b, inj_s a = inj_s b -> a = b).

  Lemma sdn_round o d_co d_po fuel (C : constraints V Ty En Sym Fk Att Obj)
      (I : ch_inst V Ty En Sym Fk Att G S Obj) ts J' u :
    (forall tr, In tr ts -> sdn_qgood (chtr_query tr)) ->
    ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec inj_g inj_s o d_co
      d_po fuel C I ts = inl (J', u) ->
    tf_src u = chi_pres I /\
    tf_sks u = map (fun p => (fst p, t_sk (chn_C, inj_s (fst p))))
                   (inst_sks (chi_pres I)) /\
    inst_sks (chi_pres J')
      = map (fun q => ((chn_C, inj_s (fst q)), snd q))
            (first_keys S_eq_dec (inst_sks (chi_pres I))) /\
    sbc_talg_nulls (chi_talg J') = inst_sks (chi_pres J').
  Proof.
    intros Hg H. unfold ch_round in H. cbv zeta in H. sdn_dm H.
    injection H as <- <-.
    cbn [chi_pres chi_talg tf_src tf_sks].
    match goal with
    | Hp : ch_all_parts _ _ _ _ _ _ = inl ?ps,
      Ha : colimit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (ch_coproduct (map (fun p => (chp_pos p, chp_front p)) ?ps))
           = cl_ok ?oa,
      He : colimit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (ch_coproduct (map (fun p => (chp_pos p, chp_back p)) ?ps))
           = cl_ok ?oe,
      Ho : colimit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = cl_ok ?op |- _ =>
        rename Hp into Hps, Ha into Hoa, He into Hoe, Ho into Hop;
        rename op into op'
    end.
    rename op' into op.
    assert (Hnil := sdn_all_parts_nil _ _ _ _ _ _ _
                      (fun tr Htr => Hg tr (sdn_dedup_by_in _ _ _ Htr)) Hps).
    apply sdn_colimit_ok in Hoa as [Hoa _].
    apply sdn_colimit_ok in Hoe as [Hoe _].
    rewrite sdn_coproduct_nil in Hoa
      by (intros p Hp; apply in_map_iff in Hp as [q [<- Hq]];
          exact (proj1 (Hnil q Hq))).
    rewrite sdn_coproduct_nil in Hoe
      by (intros p Hp; apply in_map_iff in Hp as [q [<- Hq]];
          exact (proj2 (Hnil q Hq))).
    apply sdn_colimit_ok in Hop as [Hop [Tpo Hta]].
    assert (Hsks : inst_sks (cl_out_pres op)
      = map (fun q => ((chn_C, inj_s (fst q)), snd q))
            (first_keys S_eq_dec (inst_sks (chi_pres I)))).
    { rewrite Hop. cbn [ch_pushout_diagram dg_insts].
      rewrite (sdn_fk_of_nodup ch_node_eq_dec)
        by (cbn; repeat constructor; cbn; intuition discriminate).
      cbn [flat_map]. unfold node_sks, ch_rename_pres. cbn [fst snd inst_sks].
      rewrite Hoa, Hoe. cbn [map first_keys app].
      rewrite app_nil_r.
      rewrite (sdn_fk_map_inj S_eq_dec _ inj_s Hinj). rewrite map_map.
      reflexivity. }
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Hsks|].
    transitivity (first_keys (colim_pair_eq_dec ch_node_eq_dec
                               (ch_sk_eq_dec Sk_eq_dec V_eq_dec))
                    (inst_sks (cl_out_pres op))).
    { exact (sdn_talg_nulls _ _ _ _ _ _ _ _ _ _ _ _ _ Hta). }
    rewrite Hsks.
    pose proof (sdn_fk_map_inj S_eq_dec
                  (colim_pair_eq_dec ch_node_eq_dec
                     (ch_sk_eq_dec Sk_eq_dec V_eq_dec))
                  (fun s => (chn_C, inj_s s))
                  (fun a b E => Hinj a b (f_equal snd E))
                  (first_keys S_eq_dec (inst_sks (chi_pres I)))) as X.
    cbv beta in X. rewrite X, sdn_fk_idem. symmetry. exact Hsks.
  Qed.
End Round.

(* ------------------------------------------------------------------ *)
(* E. Composition, the loop, the chase.                                *)
(* ------------------------------------------------------------------ *)

Section Compose.
  Context {V Ty En Sym Fk Att G1 S1 G2 S2 G3 S3 Obj : Type}
    (dG1 : forall x y : G1, {x = y} + {x <> y})
    (dS1 : forall x y : S1, {x = y} + {x <> y})
    (dG2 : forall x y : G2, {x = y} + {x <> y})
    (dS2 : forall x y : S2, {x = y} + {x <> y})
    (t : transform V Ty En Sym Fk Att G1 S1 G2 S2 Obj)
    (u : transform V Ty En Sym Fk Att G2 S2 G3 S3 Obj).

  Lemma sdn_tc_sks :
    forall ss l, tc_sks dS1 dG2 dS2 t u ss = inl l ->
    forall s, In s (map fst ss) ->
    exists v w, tf_sk_img dS1 t s = Some v /\
                tf_apply dG2 dS2 u v = inl w /\
                assoc_lookup dS1 s l = Some w.
  Proof.
    induction ss as [|[s0 ty] ss IH]; intros l H s Hs; [destruct Hs|].
    cbn [tc_sks] in H. sdn_dm H. injection H as <-.
    cbn [assoc_lookup]. destruct (dS1 s s0) as [<-|ne].
    - do 2 eexists. split; [eassumption|]. split; [eassumption|reflexivity].
    - destruct Hs as [Hs|Hs]; [cbn in Hs; congruence|]. eapply IH; eauto.
  Qed.

  Lemma sdn_compose t' :
    ch_compose dG1 dS1 dG2 dS2 t u = inl t' ->
    tf_src t' = tf_src t /\
    forall s, In s (map fst (inst_sks (tf_src t))) ->
    exists v w, tf_sk_img dS1 t s = Some v /\
                tf_apply dG2 dS2 u v = inl w /\
                tf_sk_img dS1 t' s = Some w.
  Proof.
    unfold ch_compose. intros H. sdn_dm H. injection H as <-.
    split; [reflexivity|]. intros s Hs.
    match goal with
    | Hc : tc_sks _ _ _ _ _ _ = inl _ |- _ =>
        exact (sdn_tc_sks _ _ Hc s Hs)
    end.
  Qed.
End Compose.

Lemma sdn_keys_map {K K' X : Type} (d : forall x y : K, {x = y} + {x <> y})
    (f : K -> K') (l : list (K * X)) (s : K) :
  In s (map fst l) ->
  In (f s) (map fst (map (fun q => (f (fst q), snd q)) (first_keys d l))).
Proof.
  intros H. apply (sdn_fk_keys d) in H. rewrite map_map.
  apply in_map_iff in H as [q [<- Hq]]. apply in_map_iff.
  exists q. split; [reflexivity|auto].
Qed.

Tactic Notation "sdn_d1" hyp(H) "as" simple_intropattern(pat) "eqn" ":" ident(E) :=
  match type of H with
  | context [match ?x with _ => _ end] => destruct x as pat eqn:E
  end.

Lemma sdn_match_some {A E : Type} (o : option A) (x w : A) (e : E) :
  o = Some x ->
  match o with Some y => inl y | None => inr e end = inl w -> w = x.
Proof. intros -> H. injection H as <-. reflexivity. Qed.

Section Chase.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat) (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj)
    (P0 : inst_pres V Ty En Sym Fk Att Gen Sk Obj).

  Definition sdn_inv (sg : Sk -> ch_s Sk V)
      (J : ch_inst V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj)
      (t : transform V Ty En Sym Fk Att Gen Sk (ch_g Gen V) (ch_s Sk V) Obj)
      : Prop :=
    (forall a b, sg a = sg b -> a = b) /\
    tf_src t = P0 /\
    (forall s, In s (map fst (inst_sks P0)) ->
       tf_sk_img Sk_eq_dec t s = Some (t_sk (sg s))) /\
    inst_sks (chi_pres J)
      = map (fun q => (sg (fst q), snd q)) (first_keys Sk_eq_dec (inst_sks P0)) /\
    sbc_talg_nulls (chi_talg J) = inst_sks (chi_pres J).

  Lemma sdn_s_up_inj (a b : ch_s Sk V) : ch_s_up a = ch_s_up b -> a = b.
  Proof.
    destruct a as [n x], b as [n' x']. unfold ch_s_up; cbn.
    intros E; injection E as -> ->; reflexivity.
  Qed.

  Lemma sdn_loop :
    forall n r J t sg r' J' t',
    ch_first_type_var C = None ->
    sdn_inv sg J t ->
    ch_loop V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n r J t
      = cho_done r' J' t' ->
    exists sg', sdn_inv sg' J' t'.
  Proof.
    induction n as [|n IH]; intros r J t sg r' J' t' Hf Hinv H;
      cbn [ch_loop] in H; cbv zeta in H.
    - sdn_d1 H as [[|tr ts]|w] eqn:Et; try discriminate H.
      injection H as _ <- <-. eauto.
    - sdn_d1 H as [[|tr ts]|w] eqn:Et; try discriminate H;
        [injection H as _ <- <-; eauto|].
      cbn iota in H.
      sdn_d1 H as [[J1 u]|w] eqn:Er; [|discriminate H].
      sdn_d1 H as [t1|e] eqn:Ec; [|discriminate H].
      destruct Hinv as (Hsg & Hsrc & Hti & HJ & Htal).
      apply sdn_round in Er as (Husrc & Husks & HJ1 & Htal1);
        [|exact sdn_s_up_inj|eapply sdn_triggers_good; eauto].
      apply sdn_compose in Ec as [Hsrc1 Hc].
      eapply (IH _ J1 t1 (fun s => (chn_C, ch_s_up (sg s)))); [exact Hf| |exact H].
      split; [|split; [|split; [|split]]].
      + intros a b E. apply (f_equal snd) in E. cbn [snd] in E.
        apply sdn_s_up_inj in E. auto.
      + rewrite Hsrc1; exact Hsrc.
      + intros s Hs.
        destruct (Hc s) as [v [w [Hv [Hw Ht1]]]]; [rewrite Hsrc; exact Hs|].
        rewrite (Hti s Hs) in Hv. injection Hv as <-.
        cbn [tf_apply] in Hw. unfold tf_sk_img in Hw. rewrite Husks in Hw.
        pose proof (sdn_al_map (ch_s_eq_dec Sk_eq_dec V_eq_dec)
                      (fun x : ch_s Sk V =>
                         @t_sk V Ty Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
                           (chn_C, ch_s_up x))
                      (inst_sks (chi_pres J)) (sg s)) as A.
        cbv beta in A.
        apply (sdn_match_some _ _ _ _ (A ltac:(rewrite HJ; apply sdn_keys_map; exact Hs)))
          in Hw.
        subst w. exact Ht1.
      + rewrite HJ1, HJ.
        rewrite (sdn_fk_map_inj Sk_eq_dec (ch_s_eq_dec Sk_eq_dec V_eq_dec)
                   sg Hsg), sdn_fk_idem, map_map.
        reflexivity.
      + exact Htal1.
  Qed.

  Lemma sdn_chase n (I0 : ch_inst V Ty En Sym Fk Att Gen Sk Obj) r J t :
    chi_pres I0 = P0 ->
    ch_chase V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n I0
      = cho_done r J t ->
    exists sg, sdn_inv sg J t.
  Proof.
    intros HP H. unfold ch_chase in H.
    destruct (ch_first_type_var C) as [[i v]|] eqn:Hf; [discriminate|].
    sdn_d1 H as [[|tr ts]|w] eqn:Et; try discriminate H.
    destruct n as [|n]; [discriminate H|].
    sdn_d1 H as [[J1 u]|w] eqn:Er; [|discriminate H].
    sdn_d1 H as [t1|e] eqn:Ec; [|discriminate H].
    apply sdn_round in Er as (Husrc & Husks & HJ1 & Htal1);
      [|intros a b E; injection E; auto|eapply sdn_triggers_good; eauto].
    apply sdn_compose in Ec as [Hsrc1 Hc].
    eapply (sdn_loop _ _ J1 t1 (fun s => (chn_C, chk_in s))); [exact Hf| |exact H].
    split; [|split; [|split; [|split]]].
    - intros a b E. injection E; auto.
    - rewrite Hsrc1; exact HP.
    - intros s Hs. rewrite <- HP in Hs.
      destruct (Hc s) as [v [w [Hv [Hw Ht1]]]]; [exact Hs|].
      unfold tf_sk_img, tf_id in Hv. cbn [tf_sks] in Hv.
      pose proof (sdn_al_map Sk_eq_dec (fun x => @t_sk V Ty Sym Fk Att Gen Sk Obj x)
                    (inst_sks (chi_pres I0)) s Hs) as A.
      cbv beta in A. pose proof (eq_trans (eq_sym Hv) A) as Ev.
      injection Ev as ->.
      cbn [tf_apply] in Hw. unfold tf_sk_img in Hw. rewrite Husks in Hw.
      pose proof (sdn_al_map Sk_eq_dec
                    (fun x : Sk =>
                       @t_sk V Ty Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
                         (chn_C, @chk_in Sk V x))
                    (inst_sks (chi_pres I0)) s Hs) as A2.
      cbv beta in A2. apply (sdn_match_some _ _ _ _ A2) in Hw.
      subst w. exact Ht1.
    - rewrite HJ1, HP. reflexivity.
    - exact Htal1.
  Qed.
End Chase.

(* ------------------------------------------------------------------ *)
(* F. The step.                                                        *)
(* ------------------------------------------------------------------ *)

(* Destruct the innermost scrutinee of a match in H. *)
Ltac sdn_scrut H :=
  match type of H with
  | context [match ?x with _ => _ end] =>
      lazymatch x with
      | match _ with _ => _ end => fail
      | _ => let E := fresh "E" in destruct x eqn:E
      end
  end.

Ltac sdn_run H :=
  repeat (cbv beta iota in H; sdn_scrut H; try discriminate H).

Theorem sbc_step_done_nulls_proof : sbc_step_done_nulls.
Proof.
  unfold sbc_step_done_nulls.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out Hh r J t Hd.
  unfold sbc_hyps in Hh. cbv zeta in Hh.
  destruct Hh as (_&_&_&_&_&_&_&_&_&_&_&Hs).
  unfold sbc_done_run in Hd. cbv zeta in Hd.
  destruct Hd as (C & eds0 & I0 & _ & _ & Hin & Hch).
  assert (Hout : inst_sks (sgt_out_pres out) = inst_sks I).
  { unfold sigma_tables, sigma_pres in Hs. sdn_run Hs.
    injection Hs as <-. reflexivity. }
  assert (HP : inst_sks (chi_pres I0) = inst_sks I).
  { unfold sbc_input in Hin. sdn_run Hin.
    injection Hin as <-. reflexivity. }
  pose proof (sdn_chase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (chi_pres I0) _ I0 _ _ _
                eq_refl Hch) as [sg (Hsg & Hsrc & Hti & HJ & Htal)].
  assert (Hsn : forall s, In s (map fst (inst_sks I)) ->
            sbc_ch_sn Sk_eq_dec t s = Some (sg s)).
  { intros s Hs1. unfold sbc_ch_sn.
    rewrite (Hti s ltac:(rewrite HP; exact Hs1)). reflexivity. }
  unfold sbc_vnulls. rewrite Hout. split.
  - intros s s' Hs1 Hs2 E.
    rewrite (Hsn s Hs1), (Hsn s' Hs2) in E. injection E as E. exact (Hsg _ _ E).
  - unfold sbc_chase_view. cbn [sv_nulls].
    rewrite Htal, HJ, HP.
    match goal with
    | |- Permutation ?a ?b => assert (a = b) as ->; [|apply Permutation_refl]
    end.
    rewrite map_map. apply map_ext_in. intros [s ty] Hin1. cbn [fst snd].
    rewrite Hsn; [reflexivity|].
    apply sdn_fk_in in Hin1. apply (in_map fst) in Hin1. exact Hin1.
Qed.

Print Assumptions sbc_step_done_nulls_proof.
