(* Piece sigma-talg-presents-repr: (back), proved once for any
   presentation P with one generator g, no labelled nulls in the collage
   C of talg_of, tables T presenting P and type algebra A. No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate
  Spec.base_talg Spec.base_saturate_correct Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.map_trans_respects_tables
  Proofs.sigma_pw_trans_sort Proofs.base_talg Proofs.sigma_talg_presents_repr_tot.
From CqlCoq Require Proofs.sigma_types_iff_base.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Lemma str_assoc_of_first {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  In (k, v) (first_keys dec l) -> assoc_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [contradiction|].
  intros [E|H].
  - injection E as E1 E2. subst. destruct (dec k k) as [_|n];
      [reflexivity|contradiction n; reflexivity].
  - apply filter_In in H. destruct H as [H Hb]. simpl in Hb.
    destruct (dec k k') as [_|N]; [discriminate|]. apply IH, H.
Qed.

Section Lk2.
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

  Lemma str_ent_head : forall (C : col) h ss e,
    symlook h (kb_syms (col_to_kb C)) = Some (ss, inr e) ->
    (exists g, h = h_gen Ty Sym Fk Att Gen Sk Obj g) \/
    (exists k, h = h_fk Ty Sym Fk Att Gen Sk Obj k).
  Proof.
    intros C h ss e H. apply lk_in in H.
    cbn [col_to_kb kb_syms] in H. unfold kb_syms_of in H.
    repeat rewrite in_app_iff in H.
    destruct H as [H|[H|[H|[H|[H|H]]]]];
      apply in_map_iff in H; destruct H as [p [Heq _]]; inversion Heq.
    - right. eexists. reflexivity.
    - left. eexists. reflexivity.
  Qed.

  Lemma str_lk_sym_full : forall (C : col) f,
    symlook (h_sym Ty Sym Fk Att Gen Sk Obj f) (kb_syms (col_to_kb C)) =
    match assoc_lookup Symd f (sig_syms (col_sig C)) with
    | Some (d, c) => Some (map inl d, inl c)
    | None => None
    end.
  Proof.
    intros C f. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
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
    rewrite Hm.
    destruct (assoc_lookup Symd f (sig_syms (col_sig C))) as [[d c]|];
      [reflexivity|].
    rewrite lk_fk_part_none by (intros; reflexivity).
    rewrite lk_att_part_none by (intros; reflexivity).
    rewrite lk_gen_none by (intros; reflexivity).
    rewrite lk_sk_none by (intros; reflexivity). reflexivity.
  Qed.
End Lk2.

Section Back.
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

  (* The abstraction of an entity term of P: g becomes the variable v. *)
  Fixpoint str_abs (v : V) (t : term V Ty Sym Fk Att Gen Sk Obj)
      : term V Ty Sym Fk Att Empty_set Empty_set Obj :=
    match t with
    | t_fk _ _ _ _ _ _ _ _ k u => t_fk _ _ _ _ _ _ _ _ k (str_abs v u)
    | _ => t_var _ _ _ _ _ _ _ _ v
    end.

  Lemma str_sat_en_row (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x e :
    In x (sat_en End T e) -> exists r, In (x, (e, r)) (sat_rows T).
  Proof.
    unfold sat_en, rows_of. rewrite map_map. intro H. apply in_map_iff in H.
    destruct H as [[x' [e' r]] [Ex H]]. apply filter_In in H.
    destruct H as [H Hb]. cbn in Ex, Hb. subst x'.
    destruct (End e' e) as [->|_]; [|discriminate]. exists r. exact H.
  Qed.

  Lemma str_talg_sk_inv (sc : schema V Ty En Sym Fk Att Obj)
      (C : collage V Ty En Sym Fk Att Gen Sk Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (A : talg V Ty Sym Sk Att Obj) kk ty :
    talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd sc C T = ta_ok A ->
    col_sks C = [] ->
    In (kk, ty) (talg_sks A) ->
    exists x a e, kk = inr (x, a) /\ In x (sat_en End T e) /\
      In (a, (e, ty)) (first_keys Attd (sch_atts sc)).
  Proof.
    intros HA Hs H. unfold talg_of in HA.
    repeat match type of HA with
           | context [match ?z with _ => _ end] => destruct z
           end; try discriminate.
    apply (f_equal (fun r => match r with ta_ok B => talg_sks B
                                        | ta_stop _ => talg_sks A end)) in HA.
    cbv beta iota in HA. cbn [talg_sks] in HA.
    rewrite <- HA in H. unfold talg_gens in H. rewrite Hs in H.
    cbn [first_keys map app] in H.
    apply in_flat_map in H. destruct H as [en' [_ H]].
    apply in_flat_map in H. destruct H as [x' [Hx H]].
    apply in_map_iff in H. destruct H as [p [Ep Hp]].
    unfold atts_from in Hp. apply in_map_iff in Hp. destruct Hp as [q [Eq Hq]].
    apply filter_In in Hq. destruct Hq as [Hq Hb].
    subst p. destruct q as [a' [e' ty'']]. cbn in Ep, Hb.
    injection Ep as E1 E2. subst.
    destruct (End e' en') as [->|_]; [|discriminate].
    exists x', a', en'. split; [reflexivity|]. split; assumption.
  Qed.

  Lemma str_abs_ok (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (v : V) (c : En)
      (g : Gen)
      (Hgens : col_gens (inst_collage P) = [(g, c)]) :
    forall r e,
      kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End
        (kb_syms (col_to_kb (inst_collage P))) [] r = Some (inr e) ->
      (forall L, kb_sort Vd Tyd Symd Fkd Attd esd esd Objd End
         (kb_syms (col_to_kb (with_vals (sch_col (inst_sch P)) L)))
         [(v, inr c)] (str_abs v r) = Some (inr e)) /\
      subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
        (col_sch_lift (Gen := Gen) (Sk := Sk) (str_abs v r)) = r /\
      term_objs (str_abs v r) = [].
  Proof.
    intro r. revert r.
    match goal with |- forall r, @?Q r =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - intros x e H. cbn in H. discriminate.
    - intros f args _ e H. apply ksort_sym_inv in H.
      destruct H as [ss [H _]]. apply str_ent_head in H.
      destruct H as [[g' E]|[k E]]; discriminate E.
    - intros a u _ e H. apply ksort_att_inv in H.
      destruct H as [s0 [H _]]. apply str_ent_head in H.
      destruct H as [[g' E]|[k E]]; discriminate E.
    - intros k u IH e H. apply ksort_fk_inv in H.
      destruct H as [s0 [Hlk Hu]]. rewrite ks_fk in Hlk.
      destruct (assoc_lookup Fkd k _) as [[a b]|] eqn:Ek; [|discriminate].
      injection Hlk as E1 E2. subst s0 e.
      destruct (IH a Hu) as (IH1 & IH2 & IH3).
      split; [|split].
      + intro L. cbn [str_abs]. eapply ksort_fk_intro; [|apply IH1].
        rewrite lk_nonobj_wv by (intros; reflexivity).
        rewrite lk_fk by reflexivity.
        assert (Ek' : assoc_lookup Fkd k (col_fks (sch_col (inst_sch P)))
                      = Some (a, b)) by exact Ek.
        rewrite Ek'. reflexivity.
      + cbn [str_abs col_sch_lift subst1]. rewrite IH2. reflexivity.
      + cbn [str_abs term_objs]. exact IH3.
    - intros g' e H. cbn [kb_sort] in H. rewrite ks_gen, Hgens in H. simpl in H.
      destruct (Gend g' g) as [->|n]; [|discriminate].
      injection H as <-. split; [|split].
      + intro L. cbn [str_abs kb_sort ctx_lookup].
        destruct (Vd v v) as [_|n]; [reflexivity|contradiction n; reflexivity].
      + cbn [str_abs col_sch_lift subst1].
        destruct (Vd v v) as [_|n]; [reflexivity|contradiction n; reflexivity].
      + reflexivity.
    - intros s e H. cbn [kb_sort] in H.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[[|s1 ss] r0]|] eqn:E;
        try discriminate.
      injection H as ->. apply str_ent_head in E.
      destruct E as [[g' E]|[k E]]; discriminate E.
    - intros o ty e H. apply ksort_obj_inv in H. apply lk_obj_out in H.
      destruct H as [E _]. discriminate E.
  Qed.

  Lemma str_back_gen (S : schema V Ty En Sym Fk Att Obj)
      (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (HPS : inst_sch P = S)
      (C : collage V Ty En Sym Fk Att Gen Sk Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (A : talg V Ty Sym Sk Att Obj)
      (HA : talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd S C T = ta_ok A)
      (Hsks : col_sks C = [])
      (PT : sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T)
      (v : V) (c : En) (g : Gen)
      (Hgens : col_gens (inst_collage P) = [(g, c)]) :
    forall (w : talg_term V Ty Sym Sk Att Obj) tau,
      talg_sort Vd Tyd Symd Attd Skd Objd (sch_ts S) A w = Some (inl tau) ->
      exists t : term V Ty Sym Fk Att Empty_set Empty_set Obj,
        term_objs t = term_objs w /\
        vals_sort Vd Tyd Symd Fkd Attd esd esd Objd End (sch_col S) [(v, inr c)] t
          = Some (inl tau) /\
        trans_x Fkd Gend T (subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g)
                              (col_sch_lift (Gen := Gen) (Sk := Sk) t)) = ta_ok w.
  Proof.
    subst S.
    match goal with |- forall w, @?Q w =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               (talg_gen Sk Att) Obj Q) end.
    - (* var *)
      intros y tau H. unfold talg_sort, vals_sort, sort_of in H.
      cbn [kb_sort ctx_lookup] in H. discriminate.
    - (* sym *)
      intros f args IH tau H. unfold talg_sort, vals_sort, sort_of in H.
      apply ksort_sym_inv in H. destruct H as [ss [Hlk Hargs]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite str_lk_sym_full in Hlk.
      destruct (assoc_lookup Symd f _) as [[d r]|] eqn:Ef; [|discriminate].
      injection Hlk as E1 E2. subst ss r.
      set (L := term_objs (t_sym V Ty Sym Empty_set Empty_set
        Empty_set (talg_gen Sk Att) Obj f args)) in Hargs. clearbody L.
      match type of Hargs with Forall2 ?R _ _ =>
      match type of IH with Forall ?Q _ =>
      assert (Haux : forall l, Forall Q l -> forall d0, Forall2 R l (map inl d0) ->
        exists ts : list (term V Ty Sym Fk Att Empty_set Empty_set Obj),
          Forall2 (fun t w => term_objs t = term_objs w) ts l /\
          Forall2 (fun t x => vals_sort Vd Tyd Symd Fkd Attd esd esd Objd End
             (sch_col (inst_sch P)) [(v, inr c)] t = Some (inl x)) ts d0 /\
          Proofs.sigma_types_iff_base.trans_xs Fkd Gend T
            (map (subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g))
               (map (col_sch_lift (Gen := Gen) (Sk := Sk)) ts)) = ta_ok l)
      end end.
      { clear Hargs Ef IH. intros l Hl. induction Hl as [|a l Ha Hl IHl];
          intros d0 H2; destruct d0 as [|x d0]; cbn [map] in H2;
          inversion H2; subst.
        - exists []. split; [constructor|]. split; [constructor|reflexivity].
        - assert (Ha' : talg_sort Vd Tyd Symd Attd Skd Objd (sch_ts (inst_sch P)) A a
                        = Some (inl x)).
          { unfold talg_sort, vals_sort, sort_of. eapply ks_wv_restrict;
              [eassumption|]. intros p Hp. right. exact Hp. }
          destruct (Ha _ Ha') as (u & Huo & Hus & Hut).
          match goal with H5 : Forall2 _ l (map inl d0) |- _ =>
            destruct (IHl d0 H5) as (ts & Ho & Hs & Ht) end.
          exists (u :: ts). split; [constructor; assumption|].
          split; [constructor; assumption|].
          cbn [map Proofs.sigma_types_iff_base.trans_xs]. rewrite Hut, Ht. reflexivity. }
      destruct (Haux args IH d Hargs) as (ts & Ho & Hs & Ht).
      exists (t_sym _ _ _ _ _ _ _ _ f ts).
      assert (Eo : term_objs (t_sym V Ty Sym Fk Att Empty_set Empty_set Obj f ts)
                 = term_objs (t_sym V Ty Sym Empty_set Empty_set Empty_set
                                (talg_gen Sk Att) Obj f args)).
      { cbn [term_objs]. clear -Ho. induction Ho; [reflexivity|].
        cbn [flat_map]. f_equal; assumption. }
      split; [exact Eo|]. split.
      + unfold vals_sort, sort_of. eapply ksort_sym_intro.
        * rewrite lk_nonobj_wv by (intros; reflexivity).
          apply str_lk_sym_some. exact Ef.
        * apply str_F2_map. eapply str_F2_mono; [|exact Hs].
          intros t x Hin Hx. cbv beta. unfold vals_sort, sort_of in Hx.
          eapply ks_wv_mono; [|exact Hx].
          intros p Hp. cbn [term_objs]. apply in_flat_map. exists t. split; assumption.
      + cbn [col_sch_lift subst1].
        rewrite (Proofs.sigma_types_iff_base.trans_x_sym Fkd Gend).
        rewrite Ht. reflexivity.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros e. destruct e.
    - (* sk *)
      intros kk tau H. unfold talg_sort, vals_sort, sort_of in H.
      cbn [term_objs kb_sort] in H.
      rewrite lk_nonobj_wv in H by (intros; reflexivity).
      rewrite str_ks_sk in H.
      destruct (assoc_lookup _ kk _) as [ty|] eqn:Ek; [|discriminate].
      injection H as ->.
      apply Proofs.sigma_types_iff_base.assoc_lookup_in in Ek.
      destruct (str_talg_sk_inv _ _ _ _ _ _ HA Hsks Ek)
        as (x & a & e & -> & Hx & Hfk).
      destruct (str_sat_en_row T x e Hx) as [r Hr].
      destruct PT as (_ & P2 & P3 & P4 & _).
      pose proof (P2 _ _ _ Hr) as Hre.
      destruct (str_abs_ok P v c g Hgens r e Hre) as (H1 & H2 & H3).
      destruct (P3 e r Hre) as (x' & r' & Hnf & Hr' & Hpv).
      pose proof (P4 _ _ _ _ _ _ Hr Hr' Hpv) as Exx. subst x'.
      exists (t_att _ _ _ _ _ _ _ _ a (str_abs v r)).
      split; [cbn [term_objs]; exact H3|]. split.
      + unfold vals_sort, sort_of. eapply ksort_att_intro; [|apply H1].
        rewrite lk_nonobj_wv by (intros; reflexivity).
        rewrite lk_att by reflexivity.
        assert (Ea : assoc_lookup Attd a (col_atts (sch_col (inst_sch P)))
                     = Some (e, tau)) by exact (str_assoc_of_first _ _ _ _ Hfk).
        rewrite Ea. reflexivity.
      + cbn [col_sch_lift subst1]. rewrite H2. cbn [trans_x].
        match goal with |- context [talg_nf ?a1 ?a2 ?a3 ?z] =>
          replace (talg_nf a1 a2 a3 z) with (Some x) by (symmetry; exact Hnf) end.
        reflexivity.
    - (* obj *)
      intros o0 ty tau H. unfold talg_sort, vals_sort, sort_of in H.
      apply ksort_obj_inv in H. apply lk_obj_out in H. destruct H as [E _].
      injection E as E. subst tau.
      exists (t_obj _ _ _ _ _ _ _ _ o0 ty). split; [reflexivity|]. split.
      + unfold vals_sort, sort_of. apply ksort_obj_intro.
        apply lk_obj_in. apply colobjs_wv. right. left. reflexivity.
      + reflexivity.
  Qed.
End Back.
