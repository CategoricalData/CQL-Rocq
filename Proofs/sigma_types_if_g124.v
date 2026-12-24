(* Proofs for piece sigma-types-iff, the "if" half: gaps G1, G2, G4 of
   Proofs/sigma_types_if.v.
     gap_tot_I_proof: Proofs.sigma_types_if.gap_tot_I   (G1)
     gap_back_I_proof: Proofs.sigma_types_if.gap_back_I  (G2)
     gap_back_J_proof: Proofs.sigma_types_if.gap_back_J  (G4)
   Method: two generic lemmas over any presentation P whose tables T
   present it (sat_presents) and whose type algebra is
   A = talg_of S C T, where C has the labelled nulls of P's collage:
     g_tot   a closed term of P's collage of type tau reads (trans_x) to
             a term of A of type tau; one of entity e is an entity term
             of P (pres_en_term);
     g_back  a closed term of A of type tau is the reading of a closed
             term of P's collage of type tau (a labelled null inl k from
             t_sk k, an attribute generator inr (x, a) from a applied to
             the representative of row x, a symbol from its arguments).
   I side: presents_of_saturate.  J side: presents_of_sigma, and
   sigma_tables_ok_iff gives AJ = talg_of (map_dst M) (sigma_collage J) TJ.
   Templates: str_tot_gen (Proofs/sigma_talg_presents_repr_tot.v) and
   str_back_gen (Proofs/sigma_talg_presents_repr_back.v).
   No Admitted, no axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate
  Spec.base_talg Spec.base_saturate_correct Spec.sigma_tables
  Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.map_trans_respects_tables
  Proofs.sigma_pw_trans_sort Proofs.base_talg
  Proofs.sigma_talg_presents_repr_tot Proofs.sigma_talg_presents_repr_back.
From CqlCoq Require Proofs.sigma_types_iff_base Proofs.sigma_types_commute_presents
  Proofs.sigma_tables Proofs.sigma_pres Proofs.sigma_types_if.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Section G124Lk.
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
  Local Abbreviation ksort :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma g_lk_att : forall (C : col) a,
    symlook (h_att Ty Sym Fk Att Gen Sk Obj a) (kb_syms (col_to_kb C)) =
    match assoc_lookup Attd a (col_atts C) with
    | Some (e, t) => Some ([inr e], inl t)
    | None => None
    end.
  Proof.
    intros C a. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    rewrite lk_sym_part_none by (intros; reflexivity).
    rewrite lk_fk_part_none by (intros; reflexivity).
    unfold kb_att_entries at 1.
    assert (Hm : forall L, symlook (h_att Ty Sym Fk Att Gen Sk Obj a)
        (map (fun p : Att * (En * Ty) =>
           (h_att Ty Sym Fk Att Gen Sk Obj (fst p),
            ([@inr Ty En (fst (snd p))], @inl Ty En (snd (snd p))))) L) =
        match assoc_lookup Attd a L with
        | Some (e, t) => Some ([inr e], inl t)
        | None => None
        end).
    { induction L as [|[g [e t]] L IH]; [reflexivity|]. cbn.
      destruct (Attd a g); [reflexivity | exact IH]. }
    rewrite Hm.
    destruct (assoc_lookup Attd a (col_atts C)) as [[e t]|]; [reflexivity|].
    rewrite lk_gen_none by (intros; reflexivity).
    rewrite lk_sk_none by (intros; reflexivity). reflexivity.
  Qed.

  (* Sorting over C itself implies sorting over C with any values added. *)
  Lemma g_ks_wv : forall (C : col) l c t s,
    ksort (kb_syms (col_to_kb C)) c t = Some s ->
    ksort (kb_syms (col_to_kb (with_vals C l))) c t = Some s.
  Proof.
    intros C l. apply ksort_mono. intros h e H.
    destruct h as [f|k|a|g|k|o ty].
    all: try (rewrite lk_nonobj_wv by (intros; reflexivity); exact H).
    apply lk_obj_out in H. destruct H as [-> Hin].
    apply lk_obj_in. apply colobjs_wv. left. exact Hin.
  Qed.
End G124Lk.

Section G124.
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

  (* Every generator of a type algebra built by talg_of: a labelled null
     of C (first occurrence) or an attribute generator of a row. *)
  Lemma g_sk_inv (sc : schema V Ty En Sym Fk Att Obj)
      (C : collage V Ty En Sym Fk Att Gen Sk Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (A : talg V Ty Sym Sk Att Obj) kk ty :
    talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd sc C T = ta_ok A ->
    In (kk, ty) (talg_sks A) ->
    (exists k, kk = inl k /\ In (k, ty) (first_keys Skd (col_sks C))) \/
    (exists x a e, kk = inr (x, a) /\ In x (sat_en End T e) /\
      In (a, (e, ty)) (first_keys Attd (sch_atts sc))).
  Proof.
    intros HA H. unfold talg_of in HA.
    repeat match type of HA with
           | context [match ?z with _ => _ end] => destruct z
           end; try discriminate.
    apply (f_equal (fun r => match r with ta_ok B => talg_sks B
                                        | ta_stop _ => talg_sks A end)) in HA.
    cbv beta iota in HA. cbn [talg_sks] in HA.
    rewrite <- HA in H. unfold talg_gens in H.
    apply in_app_iff in H. destruct H as [H|H].
    - apply in_map_iff in H. destruct H as [[k ty'] [Ep Hp]].
      cbn in Ep. injection Ep as E1 E2. subst kk ty'.
      left. exists k. split; [reflexivity|exact Hp].
    - right.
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

  Lemma g_lookup_inl (sc : schema V Ty En Sym Fk Att Obj)
      (C : collage V Ty En Sym Fk Att Gen Sk Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (A : talg V Ty Sym Sk Att Obj) k ty :
    talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd sc C T = ta_ok A ->
    assoc_lookup Skd k (col_sks C) = Some ty ->
    assoc_lookup (talg_gen_eq_dec Attd Skd) (inl k) (talg_sks A) = Some ty.
  Proof.
    intros HA Hk. pose proof (str_assoc_first _ _ _ _ Hk) as Hf.
    apply str_assoc_unique.
    - exact (talg_of_null_gens_proof V Ty En Sym Fk Att Gen Sk Obj Vd Tyd End
               Symd Fkd Attd Gend Skd Objd sc C T A k ty HA Hf).
    - intros ty' H'.
      destruct (g_sk_inv sc C T A _ _ HA H') as [(k' & E & Hin)|(x & a & e & E & _)].
      + injection E as <-. exact (str_first_keys_fun _ _ _ _ _ Hin Hf).
      + discriminate E.
  Qed.

  Local Abbreviation esd := Spec.base_talg.empty_set_eq_dec.

  Lemma g_tot (S : schema V Ty En Sym Fk Att Obj)
      (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (HPS : inst_sch P = S)
      (C : collage V Ty En Sym Fk Att Gen Sk Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (A : talg V Ty Sym Sk Att Obj)
      (HA : talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd S C T = ta_ok A)
      (HCs : col_sks C = col_sks (inst_collage P))
      (PT : sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T)
      (Hens : forall a e ty, In (a, (e, ty)) (sch_atts S) -> In e (sch_ens S)) :
    forall (t : term V Ty Sym Fk Att Gen Sk Obj) s,
      vals_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) [] t
        = Some s ->
      match s with
      | inl tau => exists w,
          trans_x Fkd Gend T t = ta_ok w
          /\ talg_sort Vd Tyd Symd Attd Skd Objd (sch_ts S) A w = Some (inl tau)
      | inr e => pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P e t
      end.
  Proof.
    subst S.
    match goal with |- forall t, @?Q t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj Q) end.
    - (* var *)
      intros y s Hs. unfold vals_sort, sort_of in Hs.
      cbn [kb_sort ctx_lookup] in Hs. discriminate.
    - (* sym *)
      intros f args IH s Hs. unfold vals_sort, sort_of in Hs.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [Hlk Hargs]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite str_lk_sym_full in Hlk.
      destruct (assoc_lookup Symd f _) as [[d r]|] eqn:Ef; [|discriminate].
      injection Hlk as E1 E2. subst ss s. cbn iota beta.
      rewrite (Proofs.sigma_types_iff_base.trans_x_sym Fkd Gend).
      revert Hargs. generalize (term_objs (@t_sym V Ty Sym Fk Att Gen Sk Obj f args)).
      intros L Hargs.
      match type of Hargs with Forall2 ?R _ _ =>
      match type of IH with Forall ?Q _ =>
      assert (Haux : forall l, Forall Q l -> forall d0, Forall2 R l (map inl d0) ->
        exists ws, Proofs.sigma_types_iff_base.trans_xs Fkd Gend T l = ta_ok ws
        /\ Forall2 (fun w x => talg_sort Vd Tyd Symd Attd Skd Objd
                     (sch_ts (inst_sch P)) A w = Some (inl x)) ws d0)
      end end.
      { clear Hargs Ef IH. intros l Hl. induction Hl as [|a l Ha Hl IHl];
          intros d0 H2; destruct d0 as [|x d0]; cbn [map] in H2;
          inversion H2; subst.
        - exists []. split; [reflexivity|constructor].
        - assert (Ha' : vals_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End
                          (inst_collage P) [] a = Some (inl x)).
          { unfold vals_sort, sort_of. eapply ks_wv_restrict;
              [eassumption|]. intros p Hp. right. exact Hp. }
          destruct (Ha _ Ha') as [u [Hu Hut]].
          match goal with H5 : Forall2 _ l (map inl d0) |- _ =>
            destruct (IHl d0 H5) as [ws [Hws Hwt]] end.
          exists (u :: ws). cbn [Proofs.sigma_types_iff_base.trans_xs].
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
      rewrite g_lk_att in Hlk.
      destruct (assoc_lookup Attd a _) as [[e tau]|] eqn:Ea; [|discriminate].
      injection Hlk as E1 E2. subst s0 s.
      pose proof (IHu (inr e) Hu) as Het. cbn iota beta in Het. cbn iota beta.
      destruct PT as (_ & _ & P3 & _).
      destruct (P3 e _ Het) as (x & r & Hx & Hin & _).
      exists (@t_sk _ _ _ _ _ _ _ _ (inr (x, a))). split.
      + cbn [trans_x].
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
                     (Hens _ _ _ Hain) (str_sat_en End T x e r Hin) Hfk).
          - intros ty' H'. exact (str_talg_sk_ty Vd Tyd Symd Fkd Attd Gend Skd Objd End
                                    _ _ _ _ _ _ _ _ _ HA Hfk H'). }
        match goal with |- context [assoc_lookup ?dd (inr (x, a)) ?L] =>
          replace (assoc_lookup dd (inr (x, a)) L) with (Some tau)
            by (symmetry; exact Hk) end.
        reflexivity.
    - (* fk *)
      intros k u IHu s Hs. unfold vals_sort, sort_of in Hs.
      apply ksort_fk_inv in Hs. destruct Hs as [s0 [Hlk Hu]].
      rewrite lk_nonobj_wv in Hlk by (intros; reflexivity).
      rewrite ks_fk in Hlk.
      destruct (assoc_lookup Fkd k _) as [[a b]|] eqn:Ek; [|discriminate].
      injection Hlk as E1 E2. subst s0 s.
      pose proof (IHu (inr a) Hu) as Het. cbn iota beta in Het. cbn iota beta.
      unfold pres_en_term, sort_of, col_theory in *.
      eapply ksort_fk_intro; [|exact Het].
      rewrite ks_fk. rewrite Ek. reflexivity.
    - (* gen *)
      intros g s Hs. unfold vals_sort, sort_of in Hs. cbn [kb_sort] in Hs.
      rewrite lk_nonobj_wv in Hs by (intros; reflexivity).
      rewrite ks_gen in Hs.
      destruct (assoc_lookup Gend g _) as [e|] eqn:Eg; [|discriminate].
      injection Hs as <-. cbn iota beta.
      unfold pres_en_term, sort_of, col_theory. cbn [kb_sort].
      rewrite ks_gen, Eg. reflexivity.
    - (* sk *)
      intros k s Hs. unfold vals_sort, sort_of in Hs. cbn [kb_sort] in Hs.
      rewrite lk_nonobj_wv in Hs by (intros; reflexivity).
      rewrite str_ks_sk in Hs.
      destruct (assoc_lookup Skd k _) as [ty|] eqn:Ek; [|discriminate].
      injection Hs as <-. cbn iota beta.
      rewrite <- HCs in Ek.
      pose proof (g_lookup_inl _ _ _ _ _ _ HA Ek) as Hk.
      exists (@t_sk _ _ _ _ _ _ _ _ (inl k)). split; [reflexivity|].
      unfold talg_sort, vals_sort, sort_of. cbn [term_objs kb_sort].
      rewrite lk_nonobj_wv by (intros; reflexivity).
      rewrite str_ks_sk.
      match goal with |- context [assoc_lookup ?dd (inl k) ?L] =>
        replace (assoc_lookup dd (inl k) L) with (Some ty)
          by (symmetry; exact Hk) end.
      reflexivity.
    - (* obj *)
      intros o0 ty s Hs. unfold vals_sort, sort_of in Hs.
      apply ksort_obj_inv in Hs. apply lk_obj_out in Hs. destruct Hs as [E _].
      injection E as E. subst s. cbn iota beta.
      exists (@t_obj _ _ _ _ _ _ _ _ o0 ty). split; [reflexivity|].
      unfold talg_sort, vals_sort, sort_of. apply ksort_obj_intro.
      apply lk_obj_in. apply colobjs_wv. right. left. reflexivity.
  Qed.

  Lemma g_back (S : schema V Ty En Sym Fk Att Obj)
      (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (HPS : inst_sch P = S)
      (C : collage V Ty En Sym Fk Att Gen Sk Obj)
      (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (A : talg V Ty Sym Sk Att Obj)
      (HA : talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd S C T = ta_ok A)
      (HCs : col_sks C = col_sks (inst_collage P))
      (PT : sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T) :
    forall (w : talg_term V Ty Sym Sk Att Obj) tau,
      talg_sort Vd Tyd Symd Attd Skd Objd (sch_ts S) A w = Some (inl tau) ->
      exists t : term V Ty Sym Fk Att Gen Sk Obj,
        vals_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (inst_collage P) [] t
          = Some (inl tau) /\
        trans_x Fkd Gend T t = ta_ok w.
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
      set (L := term_objs (@t_sym V Ty Sym Empty_set Empty_set
        Empty_set (talg_gen Sk Att) Obj f args)) in Hargs. clearbody L.
      match type of Hargs with Forall2 ?R _ _ =>
      match type of IH with Forall ?Q _ =>
      assert (Haux : forall l, Forall Q l -> forall d0, Forall2 R l (map inl d0) ->
        exists ts : list (term V Ty Sym Fk Att Gen Sk Obj),
          Forall2 (fun t x => vals_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End
             (inst_collage P) [] t = Some (inl x)) ts d0 /\
          Proofs.sigma_types_iff_base.trans_xs Fkd Gend T ts = ta_ok l)
      end end.
      { clear Hargs Ef IH. intros l Hl. induction Hl as [|a l Ha Hl IHl];
          intros d0 H2; destruct d0 as [|x d0]; cbn [map] in H2;
          inversion H2; subst.
        - exists []. split; [constructor|reflexivity].
        - assert (Ha' : talg_sort Vd Tyd Symd Attd Skd Objd (sch_ts (inst_sch P)) A a
                        = Some (inl x)).
          { unfold talg_sort, vals_sort, sort_of. eapply ks_wv_restrict;
              [eassumption|]. intros p Hp. right. exact Hp. }
          destruct (Ha _ Ha') as (u & Hus & Hut).
          match goal with H5 : Forall2 _ l (map inl d0) |- _ =>
            destruct (IHl d0 H5) as (ts & Hs & Ht) end.
          exists (u :: ts). split; [constructor; assumption|].
          cbn [Proofs.sigma_types_iff_base.trans_xs]. rewrite Hut, Ht. reflexivity. }
      destruct (Haux args IH d Hargs) as (ts & Hs & Ht).
      exists (@t_sym _ _ _ _ _ _ _ _ f ts). split.
      + unfold vals_sort, sort_of. eapply ksort_sym_intro.
        * rewrite lk_nonobj_wv by (intros; reflexivity).
          apply str_lk_sym_some. exact Ef.
        * apply str_F2_map. eapply str_F2_mono; [|exact Hs].
          intros t x Hin Hx. cbv beta. unfold vals_sort, sort_of in Hx.
          eapply ks_wv_mono; [|exact Hx].
          intros p Hp. cbn [term_objs]. apply in_flat_map. exists t. split; assumption.
      + rewrite (Proofs.sigma_types_iff_base.trans_x_sym Fkd Gend).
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
      destruct (g_sk_inv _ _ _ _ _ _ HA Ek)
        as [(k & -> & Hin)|(x & a & e & -> & Hx & Hfk)].
      + (* a labelled null of P *)
        rewrite HCs in Hin.
        exists (@t_sk _ _ _ _ _ _ _ _ k). split; [|reflexivity].
        unfold vals_sort, sort_of. cbn [term_objs kb_sort].
        rewrite lk_nonobj_wv by (intros; reflexivity).
        rewrite str_ks_sk. rewrite (str_assoc_of_first _ _ _ _ Hin). reflexivity.
      + (* an attribute generator of row x *)
        destruct (str_sat_en_row End T x e Hx) as [r Hr].
        destruct PT as (_ & P2 & P3 & P4 & _).
        pose proof (P2 _ _ _ Hr) as Hre.
        destruct (P3 e r Hre) as (x' & r' & Hnf & Hr' & Hpv).
        pose proof (P4 _ _ _ _ _ _ Hr Hr' Hpv) as Exx. subst x'.
        exists (@t_att _ _ _ _ _ _ _ _ a r). split.
        * unfold vals_sort, sort_of. eapply ksort_att_intro.
          -- rewrite lk_nonobj_wv by (intros; reflexivity).
             rewrite g_lk_att.
             assert (Ea : assoc_lookup Attd a (col_atts (inst_collage P))
                          = Some (e, tau)) by exact (str_assoc_of_first _ _ _ _ Hfk).
             rewrite Ea. reflexivity.
          -- apply g_ks_wv.
             unfold pres_en_term, sort_of, col_theory in Hre. exact Hre.
        * cbn [trans_x].
          match goal with |- context [talg_nf ?a1 ?a2 ?a3 ?z] =>
            replace (talg_nf a1 a2 a3 z) with (Some x) by (symmetry; exact Hnf) end.
          reflexivity.
    - (* obj *)
      intros o0 ty tau H. unfold talg_sort, vals_sort, sort_of in H.
      apply ksort_obj_inv in H. apply lk_obj_out in H. destruct H as [E _].
      injection E as E. subst tau.
      exists (@t_obj _ _ _ _ _ _ _ _ o0 ty). split; [|reflexivity].
      unfold vals_sort, sort_of. apply ksort_obj_intro.
      apply lk_obj_in. apply colobjs_wv. right. left. reflexivity.
  Qed.
End G124.

Lemma gap_tot_I_proof : Proofs.sigma_types_if.gap_tot_I.
Proof.
  unfold Proofs.sigma_types_if.gap_tot_I.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d
    A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var dv dI dJ M I fuelI fuelJ
    TI AI o Hset Hiwf HIS Hrun.
  unfold Proofs.sigma_types_if.gap_tot_I_at. cbv zeta.
  destruct Hrun as (Hsat & HA & _).
  destruct Hset as (Hwf1 & _ & _ & _ & _ & HdI & _).
  pose proof (Proofs.sigma_types_commute_presents.presents_of_saturate
                Vd Tyd Symd F1d A1d Gd Skd Od E1d dI fuelI _ TI HdI Hsat) as PT.
  assert (Hens : forall a e ty, In (a, (e, ty)) (sch_atts (inst_sch I)) ->
                   In e (sch_ens (inst_sch I))).
  { rewrite HIS. intros a e ty H. destruct Hwf1 as (_ & _ & _ & H4 & _).
    exact (proj2 (H4 _ _ _ H)). }
  intros t tau Ht.
  exact (g_tot Vd Tyd Symd F1d A1d Gd Skd Od E1d (inst_sch I) I eq_refl
           (inst_collage I) TI AI HA eq_refl PT Hens t (inl tau) Ht).
Qed.

Lemma gap_back_I_proof : Proofs.sigma_types_if.gap_back_I.
Proof.
  unfold Proofs.sigma_types_if.gap_back_I.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d
    A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var dv dI dJ M I fuelI fuelJ
    TI AI o Hset Hiwf HIS Hrun.
  unfold Proofs.sigma_types_if.gap_back_I_at. cbv zeta.
  destruct Hrun as (Hsat & HA & _).
  destruct Hset as (_ & _ & _ & _ & _ & HdI & _).
  pose proof (Proofs.sigma_types_commute_presents.presents_of_saturate
                Vd Tyd Symd F1d A1d Gd Skd Od E1d dI fuelI _ TI HdI Hsat) as PT.
  intros s tau Hs.
  exact (g_back Vd Tyd Symd F1d A1d Gd Skd Od E1d (inst_sch I) I eq_refl
           (inst_collage I) TI AI HA eq_refl PT s tau Hs).
Qed.

Lemma gap_back_J_proof : Proofs.sigma_types_if.gap_back_J.
Proof.
  unfold Proofs.sigma_types_if.gap_back_J.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd E1d F1d
    A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var dv dI dJ M I fuelI fuelJ
    TI AI o Hset Hiwf HIS Hrun.
  unfold Proofs.sigma_types_if.gap_back_J_at. cbv zeta.
  destruct Hrun as (_ & _ & Hsgt).
  destruct Hset as (_ & _ & _ & _ & _ & _ & HdJ).
  pose proof (Proofs.sigma_types_commute_presents.presents_of_sigma
                Vd Tyd Symd E1d F1d A1d E2d F2d A2d Gd Skd Od dv dJ fuelJ M _ o
                HdJ Hsgt) as PT.
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Symd E2d F2d A2d
              Gd Skd Od dv dJ fuelJ M _ o) Hsgt) as (Hsp & Hcol & _ & _ & HA).
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d M _ _) Hsp)
    as (HJ & _).
  assert (HCs : col_sks (sgt_out_col o) = col_sks (inst_collage (sgt_out_pres o))).
  { rewrite Hcol. reflexivity. }
  intros w tau Hw.
  exact (g_back Vd Tyd Symd F2d A2d Gd Skd Od E2d (map_dst M) (sgt_out_pres o) HJ
           (sgt_out_col o) (sgt_out_tables o) (sgt_out_talg o) HA HCs PT w tau Hw).
Qed.

Print Assumptions gap_tot_I_proof.
Print Assumptions gap_back_I_proof.
Print Assumptions gap_back_J_proof.
