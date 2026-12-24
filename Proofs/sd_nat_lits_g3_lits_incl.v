(* sd-natural: proof of Proofs.sd_nat_lits_g3_iface.
   sdnl_g3_step_lits_incl.  Route: in a sorted term the argument of an
   attribute or foreign key is entity-sorted, so it holds no external
   value (the symbol table gives every external value a type sort); so
   term_objs v is included in term_objs of its translation, and the type
   sorts of I's and J's collages agree. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_mapping Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_transform
  Spec.sigma_pres Spec.pi_inst Spec.base_decide_cong Spec.base_decide_free
  Spec.base_schema.
From CqlCoq Require Spec.sd_natural Spec.pi_universal Spec.base_schema_check
  Proofs.sigma_pres Proofs.base_term Proofs.sd_nat_lits_g3_iface
  Proofs.sigma_types_iff_base Proofs.map_trans_respects_tables.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Section Syms.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd : forall x y : V, {x = y} + {x <> y}}.
  Context {Tyd : forall x y : Ty, {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd : forall x y : Fk, {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd : forall x y : Sk, {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End : forall x y : En, {x = y} + {x <> y}}.

  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation entry := (hd * (list (Ty + En) * (Ty + En)))%type.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ksort :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Definition SymOK (syms : list entry) : Prop :=
    (forall f ss r, In (h_sym Ty Sym Fk Att Gen Sk Obj f, (ss, r)) syms ->
        exists ty, r = inl ty) /\
    (forall o ty ss r, In (h_obj Ty Sym Fk Att Gen Sk Obj o ty, (ss, r)) syms ->
        r = inl ty) /\
    (forall a ss r, In (h_att Ty Sym Fk Att Gen Sk Obj a, (ss, r)) syms ->
        exists en ty, ss = [inr en] /\ r = inl ty) /\
    (forall k ss r, In (h_fk Ty Sym Fk Att Gen Sk Obj k, (ss, r)) syms ->
        exists en, ss = [inr en]).

  Lemma symok_of_collage (C : collage V Ty En Sym Fk Att Gen Sk Obj) :
    SymOK (kb_syms_of C).
  Proof.
    unfold kb_syms_of, kb_obj_entries, kb_sym_entries, kb_fk_entries,
      kb_att_entries, kb_gen_entries, kb_sk_entries.
    repeat split.
    - intros f ss r H.
      rewrite !in_app_iff in H.
      destruct H as [H|[H|[H|[H|[H|H]]]]];
        rewrite in_map_iff in H; destruct H as [x [Hx _]]; try discriminate Hx.
      destruct x as [f' [dom cod]]. cbn in Hx. injection Hx as E1 E2 E3. subst.
      exists cod. reflexivity.
    - intros o ty ss r H.
      rewrite !in_app_iff in H.
      destruct H as [H|[H|[H|[H|[H|H]]]]];
        rewrite in_map_iff in H; destruct H as [x [Hx _]]; try discriminate Hx.
      injection Hx as E1 E2 E3. subst. reflexivity.
    - intros a ss r H.
      rewrite !in_app_iff in H.
      destruct H as [H|[H|[H|[H|[H|H]]]]];
        rewrite in_map_iff in H; destruct H as [x [Hx _]]; try discriminate Hx.
      destruct x as [a' [e t]]. cbn in Hx. injection Hx as E1 E2 E3. subst.
      exists e, t. split; reflexivity.
    - intros k ss r H.
      rewrite !in_app_iff in H.
      destruct H as [H|[H|[H|[H|[H|H]]]]];
        rewrite in_map_iff in H; destruct H as [x [Hx _]]; try discriminate Hx.
      destruct x as [k' [e e']]. cbn in Hx. injection Hx as E1 E2 E3. subst.
      exists e. reflexivity.
  Qed.

  Lemma lookup_att (a : Att) (l : list entry) e :
    symlook (h_att Ty Sym Fk Att Gen Sk Obj a) l = Some e ->
    exists a', In (h_att Ty Sym Fk Att Gen Sk Obj a', e) l.
  Proof.
    induction l as [|[h' e'] l IH]; cbn; [discriminate|].
    destruct h' as [s|f|a0|g|sk|o1 t]; cbn; try (intros H; destruct (IH H) as [a' Ha']; exists a'; right; exact Ha').
    destruct (Attd a a0); intros H.
    - injection H as <-. exists a0. left. reflexivity.
    - destruct (IH H) as [a' Ha']. exists a'. right. exact Ha'.
  Qed.

  Lemma lookup_fk (a : Fk) (l : list entry) e :
    symlook (h_fk Ty Sym Fk Att Gen Sk Obj a) l = Some e ->
    exists a', In (h_fk Ty Sym Fk Att Gen Sk Obj a', e) l.
  Proof.
    induction l as [|[h' e'] l IH]; cbn; [discriminate|].
    destruct h' as [s|f|a0|g|sk|o1 t]; cbn; try (intros H; destruct (IH H) as [a' Ha']; exists a'; right; exact Ha').
    destruct (Fkd a f); intros H.
    - injection H as <-. exists f. left. reflexivity.
    - destruct (IH H) as [a' Ha']. exists a'. right. exact Ha'.
  Qed.

  Lemma lookup_sym (a : Sym) (l : list entry) e :
    symlook (h_sym Ty Sym Fk Att Gen Sk Obj a) l = Some e ->
    exists a', In (h_sym Ty Sym Fk Att Gen Sk Obj a', e) l.
  Proof.
    induction l as [|[h' e'] l IH]; cbn; [discriminate|].
    destruct h' as [s|f|a0|g|sk|o1 t]; cbn; try (intros H; destruct (IH H) as [a' Ha']; exists a'; right; exact Ha').
    destruct (Symd a s); intros H.
    - injection H as <-. exists s. left. reflexivity.
    - destruct (IH H) as [a' Ha']. exists a'. right. exact Ha'.
  Qed.

  Lemma lookup_obj (o : Obj) (ty : Ty) (l : list entry) e :
    symlook (h_obj Ty Sym Fk Att Gen Sk Obj o ty) l = Some e ->
    exists o', In (h_obj Ty Sym Fk Att Gen Sk Obj o' ty, e) l.
  Proof.
    induction l as [|[h' e'] l IH]; cbn; [discriminate|].
    destruct h' as [s|f|a0|g|sk|o1 t]; cbn; try (intros H; destruct (IH H) as [a' Ha']; exists a'; right; exact Ha').
    destruct (Tyd ty t); [|intros H; destruct (IH H) as [a' Ha']; exists a'; right; exact Ha'].
    destruct (Objd o o1); intros H.
    - injection H as <-. subst. exists o1. left. reflexivity.
    - destruct (IH H) as [a' Ha']. exists a'. right. exact Ha'.
  Qed.

  Lemma srt_eqb_inr (en : En) (s : Ty + En) :
    srt_eqb Tyd End (inr en) s = true -> s = inr en.
  Proof.
    destruct s as [t|e]; cbn; [discriminate|].
    destruct (End en e) as [E|_]; [intros _; rewrite E; reflexivity|discriminate].
  Qed.

  Lemma ksort_att_inv (syms : list entry) (a : Att) (arg : tm) :
    SymOK syms -> ksort syms [] (t_att a arg) <> None ->
    exists en, ksort syms [] arg = Some (inr en).
  Proof.
    intros [_ [_ [Ha _]]] H. cbn [kb_sort] in H.
    destruct (symlook (h_att Ty Sym Fk Att Gen Sk Obj a) syms) as [[ss r]|] eqn:E;
      [|congruence].
    destruct (lookup_att _ _ _ E) as [a' Hin].
    destruct (Ha _ _ _ Hin) as [en [ty [-> ->]]].
    destruct (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End syms [] arg)
      as [s'|] eqn:E2; [|congruence].
    destruct (srt_eqb Tyd End (inr en) s') eqn:E3; [|congruence].
    apply srt_eqb_inr in E3. subst. exists en. reflexivity.
  Qed.

  Lemma ksort_fk_inv (syms : list entry) (a : Fk) (arg : tm) :
    SymOK syms -> ksort syms [] (t_fk a arg) <> None ->
    exists en, ksort syms [] arg = Some (inr en).
  Proof.
    intros [_ [_ [_ Ha]]] H. cbn [kb_sort] in H.
    destruct (symlook (h_fk Ty Sym Fk Att Gen Sk Obj a) syms) as [[ss r]|] eqn:E;
      [|congruence].
    destruct (lookup_fk _ _ _ E) as [a' Hin].
    destruct (Ha _ _ _ Hin) as [en ->].
    destruct (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End syms [] arg)
      as [s'|] eqn:E2; [|congruence].
    destruct (srt_eqb Tyd End (inr en) s') eqn:E3; [|congruence].
    apply srt_eqb_inr in E3. subst. exists en. reflexivity.
  Qed.

  (* An entity-sorted term holds no external value. *)
  Lemma ent_no_objs (syms : list entry) : SymOK syms ->
    forall t : tm, forall en, ksort syms [] t = Some (inr en) ->
      term_objs t = [].
  Proof.
    intros HS.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall en, ksort syms [] t = Some (inr en) -> term_objs t = [])
      _ _ _ _ _ _ _).
    - intros x en H. cbn in H. discriminate.
    - intros f args _ en H.
      destruct (Proofs.map_trans_respects_tables.ksort_sym_inv _ _ _ _ _ H)
        as [ss [Hl _]].
      destruct (lookup_sym _ _ _ Hl) as [f' Hin].
      destruct (proj1 HS _ _ _ Hin) as [ty E]. discriminate E.
    - intros a arg IH en H.
      cbn [kb_sort] in H.
      destruct (symlook (h_att Ty Sym Fk Att Gen Sk Obj a) syms) as [[ss r]|] eqn:E;
        [|discriminate].
      destruct (lookup_att _ _ _ E) as [a' Hin].
      destruct (proj1 (proj2 (proj2 HS)) _ _ _ Hin) as [en' [ty [-> ->]]].
      destruct (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End syms [] arg);
        [|discriminate].
      destruct (srt_eqb Tyd End (inr en') _); discriminate.
    - intros k arg IH en H.
      assert (H' : ksort syms [] (t_fk k arg) <> None) by (rewrite H; discriminate).
      destruct (ksort_fk_inv _ _ _ HS H') as [en' Hen].
      cbn [term_objs]. exact (IH _ Hen).
    - intros g en _. reflexivity.
    - intros s en _. reflexivity.
    - intros o ty en H. cbn [kb_sort] in H.
      destruct (symlook (h_obj Ty Sym Fk Att Gen Sk Obj o ty) syms) as [[ss r]|] eqn:E;
        [|discriminate].
      destruct ss; [|discriminate].
      destruct (lookup_obj _ _ _ _ E) as [o' Hin].
      pose proof (proj1 (proj2 HS) _ _ _ _ Hin) as ->. 
      injection H as H. discriminate H.
  Qed.

  Section Main.
    Context {Fk2 Att2 En1 En2 : Type}.
    Variable M : mapping V Ty Sym En1 Fk Att En2 Fk2 Att2 Obj.

    Local Abbreviation mt :=
      (map_trans_term (Gen := Gen) (Sk := Sk) Vd Fkd Attd M).

    Lemma apply_path_objs (path : list Fk2)
        (r : term V Ty Sym Fk2 Att2 Gen Sk Obj) :
      incl (term_objs r) (term_objs (apply_path path r)).
    Proof.
      revert r. induction path as [|k p IH]; intros r; [apply incl_refl|].
      cbn [apply_path fold_left]. exact (IH (t_fk k r)).
    Qed.

    Lemma trans_objs_incl (syms : list entry) : SymOK syms ->
      forall t : tm, ksort syms [] t <> None ->
      forall u, mt t = tr_ok u -> incl (term_objs t) (term_objs u).
    Proof.
      intros HS.
      refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
        (fun t => ksort syms [] t <> None ->
           forall u, mt t = tr_ok u -> incl (term_objs t) (term_objs u))
        _ _ _ _ _ _ _).
      - intros x _ u _. intros z Hz. destruct Hz.
      - intros f args IH Hs u H.
        rewrite Proofs.sigma_types_iff_base.map_trans_sym in H.
        destruct (Proofs.sigma_types_iff_base.mtrs Vd Fkd Attd M args) as [rs|e] eqn:Em; [|discriminate].
        injection H as <-.
        assert (Hs' : exists s, ksort syms [] (t_sym f args) = Some s).
        { destruct (ksort syms [] (t_sym f args)) as [s|]; [exists s; reflexivity|].
          exfalso. apply Hs. reflexivity. }
        destruct Hs' as [s Hs'].
        destruct (Proofs.map_trans_respects_tables.ksort_sym_inv _ _ _ _ _ Hs')
          as [ss [_ HF]].
        cbn [term_objs]. clear Hs Hs'.
        revert ss rs HF Em. induction IH as [|a l Ha _ IHl]; intros ss rs HF Em.
        + cbn in Em. injection Em as <-. apply incl_refl.
        + inversion HF as [|a' s0 l' ss' Hs0 HF']; subst.
          cbn [Proofs.sigma_types_iff_base.mtrs] in Em.
          destruct (mt a) as [ra|e] eqn:Ea; [|discriminate].
          destruct (Proofs.sigma_types_iff_base.mtrs Vd Fkd Attd M l) as [rl|e] eqn:El; [|discriminate].
          injection Em as <-. cbn [flat_map].
          apply incl_app.
          * apply incl_appl. apply Ha; [rewrite Hs0; discriminate | exact eq_refl].
          * apply incl_appr. exact (IHl _ _ HF' eq_refl).
      - intros a arg IH Hs u H.
        destruct (ksort_att_inv _ _ _ HS Hs) as [en Hen].
        cbn [term_objs]. rewrite (ent_no_objs _ HS _ _ Hen).
        intros z Hz. destruct Hz.
      - intros k arg IH Hs u H.
        destruct (ksort_fk_inv _ _ _ HS Hs) as [en Hen].
        cbn [map_trans_term] in H.
        destruct (mt arg) as [r|e] eqn:Er; [|discriminate].
        destruct (map_fk_img Fkd M k) as [[e1 path]|]; [|discriminate].
        injection H as <-.
        cbn [term_objs].
        eapply incl_tran; [apply IH; [rewrite Hen; discriminate | exact eq_refl]|].
        apply apply_path_objs.
      - intros g _ u H. cbn in H. injection H as <-. apply incl_refl.
      - intros g _ u H. cbn in H. injection H as <-. apply incl_refl.
      - intros o ty _ u H. cbn in H. injection H as <-. apply incl_refl.
    Qed.
  End Main.
End Syms.

Lemma sdnl_g3_step_lits_incl_proof :
  Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_lits_incl.
Proof.
  unfold Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_lits_incl.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd En1d
    Fk1d Att1d Gend Skd Objd java_tys obj_test fk_var M I J vs us Hm Hon Hsp
    Htr Hf.
  assert (Hsch : inst_sch J = map_dst M).
  { exact (proj1 (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof V Ty Sym
      En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Vd En1d Fk1d Att1d M I J) Hsp)). }
  assert (Hts : Spec.base_schema.sch_ts (map_src M)
                = Spec.base_schema.sch_ts (map_dst M)).
  { unfold Spec.sd_natural.sdn_mapping_ok in Hm.
    exact (proj1 (proj2 (proj2 Hm))). }
  assert (Hsorts : sig_sorts (col_sig (inst_collage I))
                   = sig_sorts (col_sig (inst_collage J))).
  { unfold inst_collage. cbn [col_sig]. rewrite Hon, Hsch.
    cbn [col_sig sch_collage]. rewrite Hts. reflexivity. }
  unfold Spec.pi_universal.pu_term_values. rewrite <- Hsorts.
  intros x Hx. apply filter_In in Hx as [Hin Hacc].
  apply filter_In. split; [|exact Hacc]. clear Hacc.
  revert Hin. revert Htr Hf.
  generalize vs us. clear vs us.
  intros vs us Htr.
  induction Htr as [|v u vs us Hvu Htr IH]; intros Hf Hin; [contradiction|].
  inversion Hf as [|v' vs' Hfv Hfs]; subst.
  cbn [flat_map] in Hin |- *. apply in_app_or in Hin as [Hin|Hin];
    apply in_or_app.
  - left.
    assert (HS : SymOK (kb_syms (Spec.pi_universal.pu_th_with java_tys obj_test
      Tyd I [] [v]))).
    { unfold Spec.pi_universal.pu_th_with, col_theory, col_to_kb.
      cbn [kb_syms]. apply symok_of_collage. }
    unfold Spec.pi_universal.pu_sort_with, Spec.base_decide_sound.sort_of
      in Hfv.
    exact (trans_objs_incl M _ HS v Hfv u Hvu x Hin).
  - right. exact (IH Hfs Hin).
Qed.

Print Assumptions sdnl_g3_step_lits_incl_proof.
