(* Piece sigma-talg-presents-repr: (tot), proved once for any
   presentation P whose tables T present it and whose type algebra is A,
   then used on both sides. No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate
  Spec.base_talg Spec.base_saturate_correct Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.map_trans_respects_tables
  Proofs.sigma_pw_trans_sort Proofs.base_talg.
From CqlCoq Require Proofs.sigma_types_iff_base.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Lemma str_assoc_first {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  assoc_lookup dec k l = Some v -> In (k, v) (first_keys dec l).
Proof.
  induction l as [|[k' v'] l IH]; simpl; [discriminate|].
  destruct (dec k k') as [E|N]; intro H.
  - injection H as <-. subst. left. reflexivity.
  - right. apply filter_In. split; [apply IH, H|]. simpl.
    destruct (dec k k') as [E|_]; [contradiction|reflexivity].
Qed.

Lemma str_first_keys_fun {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v1 v2 :
  In (k, v1) (first_keys dec l) -> In (k, v2) (first_keys dec l) -> v1 = v2.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [contradiction|].
  intros H1 H2.
  destruct H1 as [E1|H1]; destruct H2 as [E2|H2].
  - injection E1 as Ea Eb. injection E2 as Ec Ed. subst. reflexivity.
  - injection E1 as Ea Eb. subst. apply filter_In in H2. destruct H2 as [_ H2].
    simpl in H2. destruct (dec k k) as [_|n]; [discriminate|contradiction n; reflexivity].
  - injection E2 as Ea Eb. subst. apply filter_In in H1. destruct H1 as [_ H1].
    simpl in H1. destruct (dec k k) as [_|n]; [discriminate|contradiction n; reflexivity].
  - apply filter_In in H1. apply filter_In in H2. exact (IH (proj1 H1) (proj1 H2)).
Qed.

Lemma str_first_keys_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) p :
  In p (first_keys dec l) -> In p l.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [contradiction|].
  intros [E|H]; [left; exact E|]. right. apply IH. apply filter_In in H. apply H.
Qed.

Lemma str_assoc_unique {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v0 :
  In (k, v0) l -> (forall v, In (k, v) l -> v = v0) -> assoc_lookup dec k l = Some v0.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [contradiction|].
  intros Hin Hu. destruct (dec k k') as [E|N].
  - subst. f_equal. apply Hu. left. reflexivity.
  - destruct Hin as [E|Hin]; [injection E as E _; contradiction N; symmetry; exact E|].
    apply IH; [exact Hin|]. intros v Hv. apply Hu. right. exact Hv.
Qed.

Lemma str_F2_mono {A B : Type} (R R' : A -> B -> Prop) l1 l2 :
  (forall a b, In a l1 -> R a b -> R' a b) -> Forall2 R l1 l2 -> Forall2 R' l1 l2.
Proof.
  intros H H2. induction H2 as [|a b l1 l2 Hab H2 IH]; constructor.
  - apply H; [left; reflexivity|exact Hab].
  - apply IH. intros a' b' Ha'. apply H. right. exact Ha'.
Qed.

Section Lk.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).

  Lemma str_lk_sym_some : forall (C : col) f d r,
    assoc_lookup Symd f (sig_syms (col_sig C)) = Some (d, r) ->
    symlook (h_sym Ty Sym Fk Att Gen Sk Obj f) (kb_syms (col_to_kb C)) =
    Some (map inl d, inl r).
  Proof.
    intros C f d0 r0 Hf. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    unfold kb_sym_entries at 1.
    assert (Hm : forall L, symlook (h_sym Ty Sym Fk Att Gen Sk Obj f)
        (map (fun p : Sym * (list Ty * Ty) =>
           (h_sym Ty Sym Fk Att Gen Sk Obj (fst p),
            (map inl (fst (snd p)), inl (snd (snd p))))) L) =
        match assoc_lookup Symd f L with
        | Some (d, c) => Some (map inl d, inl c)
        | None => None
        end).
    { induction L as [|[g [d c]] L IH]; [reflexivity|]. cbn.
      destruct (Symd f g); [reflexivity | exact IH]. }
    rewrite Hm, Hf. reflexivity.
  Qed.

  Lemma str_ks_sk : forall (C : col) k,
    symlook (h_sk Ty Sym Fk Att Gen Sk Obj k) (kb_syms (col_to_kb C)) =
    match assoc_lookup Skd k (col_sks C) with
    | Some ty => Some ([], inl ty)
    | None => None
    end.
  Proof.
    intros C k. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    rewrite lk_sym_part_none by (intros; reflexivity).
    rewrite lk_fk_part_none by (intros; reflexivity).
    rewrite lk_att_part_none by (intros; reflexivity).
    rewrite lk_gen_none by (intros; reflexivity).
    unfold kb_sk_entries.
    induction (col_sks C) as [|[k' ty] L IH]; [reflexivity|]. cbn.
    destruct (Skd k k'); [reflexivity | exact IH].
  Qed.
End Lk.

Lemma str_F2_map {A B X : Type} (R : A -> X -> Prop) (f : B -> X) l d :
  Forall2 (fun a b => R a (f b)) l d -> Forall2 R l (map f d).
Proof. intro H. induction H; constructor; assumption. Qed.

Section Tot.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation esd := Spec.base_talg.empty_set_eq_dec.

  Lemma str_sat_en (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x e r :
    In (x, (e, r)) (sat_rows T) -> In x (sat_en End T e).
  Proof.
    intro H. unfold sat_en, rows_of. rewrite map_map. apply in_map_iff.
    exists (x, (e, r)). split; [reflexivity|]. apply filter_In.
    split; [exact H|]. cbn. destruct (End e e) as [_|n];
      [reflexivity|contradiction n; reflexivity].
  Qed.

  Lemma str_talg_sk_ty (sc : schema V Ty En Sym Fk Att Obj)
      (C : collage V Ty En Sym Fk Att Gen Sk Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (A : talg V Ty Sym Sk Att Obj) x a e tau ty' :
    talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd sc C T = ta_ok A ->
    In (a, (e, tau)) (first_keys Attd (sch_atts sc)) ->
    In (inr (x, a), ty') (talg_sks A) -> ty' = tau.
  Proof.
    intros HA Ha H. unfold talg_of in HA.
    repeat match type of HA with
           | context [match ?z with _ => _ end] => destruct z
           end; try discriminate.
    apply (f_equal (fun r => match r with ta_ok B => talg_sks B
                                        | ta_stop _ => talg_sks A end)) in HA.
    cbv beta iota in HA. cbn [talg_sks] in HA.
    rewrite <- HA in H. unfold talg_gens in H.
    apply in_app_iff in H. destruct H as [H|H].
    - apply in_map_iff in H. destruct H as [p [Ep _]]. discriminate Ep.
    - apply in_flat_map in H. destruct H as [en' [_ H]].
      apply in_flat_map in H. destruct H as [x' [_ H]].
      apply in_map_iff in H. destruct H as [p [Ep Hp]].
      unfold atts_from in Hp. apply in_map_iff in Hp. destruct Hp as [q [Eq Hq]].
      apply filter_In in Hq. destruct Hq as [Hq _].
      subst p. destruct q as [a' [e' ty'']]. cbn in Ep.
      injection Ep as E1 E2 E3. subst.
      pose proof (str_first_keys_fun _ _ _ _ _ Hq Ha) as E. injection E as _ E.
      exact E.
  Qed.

  Lemma str_tot_gen (S : schema V Ty En Sym Fk Att Obj)
      (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (HPS : inst_sch P = S)
      (C : collage V Ty En Sym Fk Att Gen Sk Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (A : talg V Ty Sym Sk Att Obj)
      (HA : talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd S C T = ta_ok A)
      (PT : sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T)
      (Hens : forall a e ty, In (a, (e, ty)) (sch_atts S) -> In e (sch_ens S))
      (v : V) (c : En) (g : Gen)
      (Hg : pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P c
              (@t_gen V Ty Sym Fk Att Gen Sk Obj g)) :
    forall (t : term V Ty Sym Fk Att Empty_set Empty_set Obj) s,
      vals_sort Vd Tyd Symd Fkd Attd esd esd Objd End (sch_col S) [(v, inr c)] t
        = Some s ->
      match s with
      | inl tau => exists w,
          trans_x Fkd Gend T (subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
                                (col_sch_lift (Gen := Gen) (Sk := Sk) t)) = ta_ok w
          /\ talg_sort Vd Tyd Symd Attd Skd Objd (sch_ts S) A w = Some (inl tau)
      | inr e => pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P e
          (subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
             (col_sch_lift (Gen := Gen) (Sk := Sk) t))
      end.
  Proof.
    subst S.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj Q) end.
    - (* var *)
      intros y s Hs. unfold vals_sort, sort_of in Hs.
      cbn [kb_sort ctx_lookup] in Hs.
      destruct (Vd y v) as [->|n]; [|discriminate].
      injection Hs as <-. cbn iota beta. cbn [col_sch_lift subst1].
      destruct (Vd v v) as [_|n]; [exact Hg|contradiction n; reflexivity].
    - (* sym *)
      intros f args IH s Hs. unfold vals_sort, sort_of in Hs.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [Hlk Hargs]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite lk_sym in Hlk by reflexivity.
      destruct (assoc_lookup Symd f _) as [[d r]|] eqn:Ef; [|discriminate].
      injection Hlk as E1 E2. subst ss s. cbn iota beta.
      cbn [col_sch_lift subst1].
      rewrite (Proofs.sigma_types_iff_base.trans_x_sym Fkd Gend).
      revert Hargs. generalize (term_objs (t_sym V Ty Sym Fk Att Empty_set Empty_set Obj f args)).
      intros L Hargs.
      match type of Hargs with Forall2 ?R _ _ =>
      match type of IH with Forall ?Q _ =>
      assert (Haux : forall l, Forall Q l -> forall d0, Forall2 R l (map inl d0) ->
        exists ws, Proofs.sigma_types_iff_base.trans_xs Fkd Gend T
          (map (subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g))
             (map (col_sch_lift (Gen := Gen) (Sk := Sk)) l)) = ta_ok ws
        /\ Forall2 (fun w x => talg_sort Vd Tyd Symd Attd Skd Objd
                     (sch_ts (inst_sch P)) A w = Some (inl x)) ws d0)
      end end.
      { clear Hargs Ef IH. intros l Hl. induction Hl as [|a l Ha Hl IHl];
          intros d0 H2; destruct d0 as [|x d0]; cbn [map] in H2;
          inversion H2; subst.
        - exists []. split; [reflexivity|constructor].
        - assert (Ha' : vals_sort Vd Tyd Symd Fkd Attd esd esd Objd End
                          (sch_col (inst_sch P)) [(v, inr c)] a = Some (inl x)).
          { unfold vals_sort, sort_of. eapply ks_wv_restrict;
              [eassumption|]. intros p Hp. right. exact Hp. }
          destruct (Ha _ Ha') as [u [Hu Hut]].
          match goal with H5 : Forall2 _ l (map inl d0) |- _ =>
            destruct (IHl d0 H5) as [ws [Hws Hwt]] end.
          exists (u :: ws). cbn [map Proofs.sigma_types_iff_base.trans_xs].
          rewrite Hu, Hws. split; [reflexivity|constructor; assumption]. }
      destruct (Haux args IH d Hargs) as [ws [Hws Hwt]].
      rewrite Hws. eexists; split; [reflexivity|].
      unfold talg_sort, vals_sort, sort_of. eapply ksort_sym_intro.
      + rewrite lk_nonobj_wv by (intros; reflexivity).
        apply str_lk_sym_some. exact Ef.
      + apply str_F2_map. eapply str_F2_mono; [|exact Hwt].
        intros w x Hin Hx. cbv beta. unfold talg_sort, vals_sort, sort_of in Hx.
        eapply ks_wv_mono; [|exact Hx].
        intros p Hp. cbn [term_objs]. apply in_flat_map. exists w. split; assumption.
    - (* att *)
      intros a u IHu s Hs. unfold vals_sort, sort_of in Hs.
      apply ksort_att_inv in Hs. destruct Hs as [s0 [Hlk Hu]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite lk_att in Hlk by reflexivity.
      destruct (assoc_lookup Attd a _) as [[e tau]|] eqn:Ea; [|discriminate].
      injection Hlk as E1 E2. subst s0 s.
      pose proof (IHu (inr e) Hu) as Het. cbn iota beta in Het. cbn iota beta.
      destruct PT as (_ & _ & P3 & _).
      destruct (P3 e _ Het) as (x & r & Hx & Hin & _).
      exists (t_sk _ _ _ _ _ _ _ _ (inr (x, a))). split.
      + cbn [col_sch_lift subst1 trans_x].
        match goal with |- context [talg_nf ?a1 ?a2 ?a3 ?z] =>
          replace (talg_nf a1 a2 a3 z) with (Some x) by (symmetry; exact Hx) end.
        reflexivity.
      + unfold talg_sort, vals_sort, sort_of. cbn [term_objs kb_sort].
        rewrite lk_nonobj_wv by (intros; reflexivity).
        rewrite str_ks_sk.
        assert (Hfk : In (a, (e, tau)) (first_keys Attd (sch_atts (inst_sch P))))
          by exact (str_assoc_first _ _ _ _ Ea).
        assert (Hain : In (a, (e, tau)) (sch_atts (inst_sch P)))
          by exact (Proofs.sigma_types_iff_base.assoc_lookup_in _ _ _ _ Ea).
        assert (Hk : assoc_lookup (talg_gen_eq_dec Attd Skd) (inr (x, a)) (talg_sks A)
                     = Some tau).
        { apply str_assoc_unique.
          - exact (talg_of_att_gens_proof V Ty En Sym Fk Att Gen Sk Obj Vd Tyd End
                     Symd Fkd Attd Gend Skd Objd (inst_sch P) C T A e x a tau HA
                     (Hens _ _ _ Hain) (str_sat_en T x e r Hin) Hfk).
          - intros ty' H'. exact (str_talg_sk_ty _ _ _ _ _ _ _ _ _ HA Hfk H'). }
        match goal with |- context [assoc_lookup ?dd (inr (x, a)) ?L] =>
          replace (assoc_lookup dd (inr (x, a)) L) with (Some tau)
            by (symmetry; exact Hk) end.
        reflexivity.
    - (* fk *)
      intros k u IHu s Hs. unfold vals_sort, sort_of in Hs.
      apply ksort_fk_inv in Hs. destruct Hs as [s0 [Hlk Hu]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite lk_fk in Hlk by reflexivity.
      destruct (assoc_lookup Fkd k _) as [[a b]|] eqn:Ek; [|discriminate].
      injection Hlk as E1 E2. subst s0 s.
      pose proof (IHu (inr a) Hu) as Het. cbn iota beta in Het. cbn iota beta.
      cbn [col_sch_lift subst1].
      unfold pres_en_term, sort_of, col_theory in *.
      eapply ksort_fk_intro; [|exact Het].
      rewrite ks_fk.
      assert (Ek' : assoc_lookup Fkd k (col_fks (inst_collage P)) = Some (a, b))
        by exact Ek.
      rewrite Ek'. reflexivity.
    - intros e. destruct e.
    - intros e. destruct e.
    - (* obj *)
      intros o0 ty s Hs. unfold vals_sort, sort_of in Hs.
      apply ksort_obj_inv in Hs. apply lk_obj_out in Hs. destruct Hs as [E _].
      injection E as E. subst s. cbn iota beta.
      exists (t_obj _ _ _ _ _ _ _ _ o0 ty). split; [reflexivity|].
      unfold talg_sort, vals_sort, sort_of. apply ksort_obj_intro.
      apply lk_obj_in. apply colobjs_wv. right. left. reflexivity.
  Qed.
End Tot.
