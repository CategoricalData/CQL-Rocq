(* Proofs for piece delta-pres-obs-eqs. Statements: Spec/delta_pres_obs_eqs.v
  : delta_pres_talg_eqs_proof, delta_pres_obs_eqs_proof,
   delta_pres_obs_eqs_prep_proof. Helper lemmas (prefix dpo_) above.
   Print Assumptions at the end: closed. *)

From Stdlib Require Import List PeanoNat Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_decide
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_typeside_check Spec.base_schema_check
  Spec.delta_inst Spec.pi_repr Spec.pi_inst Spec.pi_universal Spec.pi_types.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.base_saturate Proofs.base_talg Proofs.talg_gens_exact
  Proofs.talg_nf_sorts Proofs.sort_with_check_agree
  Proofs.map_trans_respects_tables.
From CqlCoq Require Import Spec.delta_pres_obs_eqs.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.


(* ------------------------------------------------------------------ *)
(* Small list facts.                                                    *)
(* ------------------------------------------------------------------ *)

Lemma dpo_mem_in {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) x l :
  In x l -> mem_dec dec x l = true.
Proof.
  induction l as [|y l IH]; simpl; [contradiction|].
  intros [E|H].
  - subst. destruct (dec x x) as [_|N]; [reflexivity|contradiction N; reflexivity].
  - destruct (dec x y); [reflexivity|exact (IH H)].
Qed.

Lemma dpo_sym_lookup {Ty Sym : Type} (dec : forall x y : Sym, {x = y} + {x <> y})
    (l : list (Sym * (list Ty * Ty))) f d :
  maps_to l f d -> Spec.base_sig.sym_lookup Ty Sym dec f l = Some d.
Proof.
  intro H. apply (proj2 (assoc_lookup_correct_proof _ _ dec l f d)) in H.
  rewrite <- H. clear H. induction l as [|[g e] l IH]; simpl; [reflexivity|].
  destruct (dec f g); [reflexivity|exact IH].
Qed.

Lemma dpo_dl_map_in {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) (bs : list B) (x : A) :
  dl_map f l = dl_ok bs -> In x l ->
  exists b, f x = dl_ok b /\ In b bs.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H Hx; [destruct Hx|].
  simpl in H. destruct (f a) as [b|w] eqn:Ef; [|discriminate].
  destruct (dl_map f l) as [bs'|w] eqn:Em; [|discriminate].
  injection H as <-. destruct Hx as [<-|Hx].
  - exists b. split; [exact Ef|left; reflexivity].
  - destruct (IH bs' eq_refl Hx) as (b' & E & Hb).
    exists b'. split; [exact E|right; exact Hb].
Qed.

Lemma dpo_in_sat_en {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) en x :
  In x (sat_en En_eq_dec T en) -> exists tx, In (x, (en, tx)) (sat_rows T).
Proof.
  unfold sat_en, rows_of. intro H.
  apply in_map_iff in H. destruct H as ([x' tx] & E & H). simpl in E. subst x'.
  apply in_map_iff in H. destruct H as ([y [en' ty]] & E & H).
  simpl in E. injection E as <- <-.
  apply filter_In in H. destruct H as [H Hb]. simpl in Hb.
  destruct (En_eq_dec en' en) as [<-|_]; [|discriminate].
  exists ty. exact H.
Qed.

(* ------------------------------------------------------------------ *)
(* (1) Sorts in D's theory.                                             *)
(* ------------------------------------------------------------------ *)

Section Embed.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation tgen := (talg_gen Empty_set Att2).
  Local Abbreviation ttm := (talg_term V Ty Sym Empty_set Att2 Obj).
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 (delta_row En1) tgen Obj).
  Local Abbreviation emb :=
    (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation lk :=
    (Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1 (delta_row En1) tgen Obj
       Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec)
       (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec).
  Local Abbreviation ks :=
    (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec
       En1_eq_dec).
  Local Abbreviation acc := (pu_obj_accepted java_tys obj_test Ty_eq_dec).

  Variable sg : base_sig Ty Sym.
  Variable sks : list (tgen * Ty).
  Local Abbreviation PD :=
    (@Build_term_decls Ty Empty_set Sym Empty_set Empty_set Empty_set tgen Cls
       sg java_tys [] [] [] [] sks).

  Fixpoint dgo (ts : list ttm)
      : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj (list tm1) :=
    match ts with
    | [] => dl_ok []
    | u :: us => dl_bind (emb u) (fun u' => dl_bind (dgo us) (fun us' => dl_ok (u' :: us')))
    end.

  Lemma dpo_emb_sym f args :
    emb (t_sym f args) = dl_bind (dgo args) (fun a => dl_ok (t_sym f a)).
  Proof. reflexivity. Qed.

  Lemma dpo_emb_acc (l : ttm) :
    forall ty, has_sort obj_test PD [] [] l (s_ty ty) ->
    exists a, emb l = dl_ok a
      /\ forall p, In p (term_objs a) -> acc (sig_sorts sg) p = true.
  Proof.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set tgen Obj
      (fun l => forall ty, has_sort obj_test PD [] [] l (s_ty ty) ->
         exists a, emb l = dl_ok a
           /\ forall p, In p (term_objs a) -> acc (sig_sorts sg) p = true)
      _ _ _ _ _ _ _ l).
    - intros x ty H. inversion H; subst; exfalso; eapply tns_maps_nil; eassumption.
    - intros f args IH ty H. inversion H; subst.
      match goal with H9 : Forall2 _ args _ |- _ => rename H9 into HF end.
      assert (G : forall dom0,
        Forall2 (fun u d => has_sort obj_test PD [] [] u (s_ty d)) args dom0 ->
        exists bs, dgo args = dl_ok bs
          /\ forall p, In p (flat_map term_objs bs) -> acc (sig_sorts sg) p = true).
      { clear HF H. induction IH as [|u us Pu Pus IHus]; intros dom0 HF0.
        - exists []. split; [reflexivity|intros p []].
        - inversion HF0 as [|? d ? ds Hu Hus]; subst.
          destruct (Pu d Hu) as (a & Ea & Oa).
          destruct (IHus ds Hus) as (bs & Eb & Ob).
          exists (a :: bs). split.
          + cbn [dgo]. rewrite Ea. cbn [dl_bind]. rewrite Eb. reflexivity.
          + intros p Hp. simpl in Hp. apply in_app_or in Hp.
            destruct Hp as [Hp|Hp]; [exact (Oa p Hp)|exact (Ob p Hp)]. }
      destruct (G dom HF) as (bs & Eb & Ob).
      exists (t_sym f bs). rewrite dpo_emb_sym, Eb. split; [reflexivity|].
      intros p Hp. exact (Ob p Hp).
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros s ty H. exists (t_sk s). split; [reflexivity|intros p []].
    - intros o ty0 ty H. inversion H; subst.
      exists (t_obj o ty). split; [reflexivity|].
      intros p [<-|[]].
      unfold pu_obj_accepted. cbn [fst snd].
      match goal with HD : sort_declared _ _ |- _ =>
        unfold sort_declared, sig_has_sort in HD; cbn [td_sig] in HD;
        rewrite (dpo_mem_in Ty_eq_dec _ _ HD) end.
      match goal with HM : maps_to _ ty ?c |- _ =>
        cbn [td_java_tys] in HM;
        rewrite (proj2 (assoc_lookup_correct_proof _ _ Ty_eq_dec _ _ _) HM) end.
      match goal with HO : obj_test _ o = obj_ok |- _ => rewrite HO end.
      reflexivity.
  Qed.

  Lemma dpo_srt_refl (s : Ty + En1) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En1_eq_dec s s = true.
  Proof.
    destruct s as [a|a]; simpl.
    - destruct (Ty_eq_dec a a) as [_|N]; [reflexivity|contradiction N; reflexivity].
    - destruct (En1_eq_dec a a) as [_|N]; [reflexivity|contradiction N; reflexivity].
  Qed.

  Variable syms : list (head Ty Sym Fk1 Att1 (delta_row En1) tgen Obj
                        * (list (Ty + En1) * (Ty + En1))).
  Variable Hsym : forall f dom cod, maps_to (sig_syms sg) f (dom, cod) ->
    lk (h_sym f) syms = Some (map inl dom, inl cod).
  Variable Hsk : forall g ty, maps_to sks g ty -> lk (h_sk g) syms = Some ([], inl ty).

  Lemma dpo_emb_sort (l : ttm) :
    forall ty a, has_sort obj_test PD [] [] l (s_ty ty) -> emb l = dl_ok a ->
    (forall p, In p (term_objs a) ->
       lk (h_obj (fst p) (snd p)) syms = Some ([], inl (snd p))) ->
    ks syms [] a = Some (inl ty).
  Proof.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set tgen Obj
      (fun l => forall ty a, has_sort obj_test PD [] [] l (s_ty ty) -> emb l = dl_ok a ->
         (forall p, In p (term_objs a) ->
            lk (h_obj (fst p) (snd p)) syms = Some ([], inl (snd p))) ->
         ks syms [] a = Some (inl ty))
      _ _ _ _ _ _ _ l).
    - intros x ty a H. inversion H; subst; exfalso; eapply tns_maps_nil; eassumption.
    - intros f args IH ty a H E Ho. inversion H; subst.
      match goal with H9 : Forall2 _ args _ |- _ => rename H9 into HF end.
      match goal with H8 : maps_to _ f _ |- _ => rename H8 into HM end.
      cbn [td_sig] in HM.
      rewrite dpo_emb_sym in E.
      destruct (dgo args) as [bs|w] eqn:Eb; cbn [dl_bind] in E; [|discriminate].
      injection E as <-.
      cbn [kb_sort]. rewrite (Hsym _ _ _ HM).
      assert (R : forall u, ks syms [] u = Some (inl ty) -> Some (@inl Ty En1 ty) = Some (inl ty))
        by (intros; reflexivity). clear R.
      cut ((fix args_ok (ts : list tm1) (ss : list (Ty + En1)) {struct ts} : bool :=
              match ts, ss with
              | [], [] => true
              | u :: ts', s :: ss' =>
                  match ks syms [] u with
                  | Some s' => Spec.base_decide_cong.srt_eqb Ty_eq_dec En1_eq_dec s s' && args_ok ts' ss'
                  | None => false
                  end
              | _, _ => false
              end) bs (map inl dom) = true).
      { intro Hc. cbn in Hc |- *. rewrite Hc. reflexivity. }
      clear HM H. revert dom bs HF Eb Ho.
      induction IH as [|u us Pu Pus IHus]; intros dom0 bs HF0 Eb Ho.
      + inversion HF0; subst. cbn [dgo] in Eb. injection Eb as <-. reflexivity.
      + inversion HF0 as [|? d ? ds Hu Hus]; subst.
        cbn [dgo] in Eb.
        destruct (emb u) as [u'|w] eqn:Eu in Eb; cbn [dl_bind] in Eb; [|discriminate].
        destruct (dgo us) as [us'|w] eqn:Eus in Eb; cbn [dl_bind] in Eb; [|discriminate].
        injection Eb as <-. cbn [map].
        rewrite (Pu d u' Hu Eu).
        2:{ intros p Hp. apply Ho. simpl. apply in_or_app. left. exact Hp. }
        rewrite dpo_srt_refl. cbn [andb].
        apply (IHus ds us' Hus Eus). intros p Hp. apply Ho. simpl. apply in_or_app. right. exact Hp.
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros s ty a H E Ho. inversion H; subst.
      cbn in E. injection E as <-.
      match goal with H8 : maps_to _ s _ |- _ => rename H8 into HM end.
      cbn [td_sks] in HM.
      cbn [kb_sort]. rewrite (Hsk _ _ HM). reflexivity.
    - intros o ty0 ty a H E Ho. inversion H; subst.
      cbn in E. injection E as <-.
      pose proof (Ho (o, ty) (or_introl eq_refl)) as Hq. cbn [fst snd] in Hq.
      cbn [kb_sort]. rewrite Hq. reflexivity.
  Qed.
End Embed.

Section Fin.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation tgen := (talg_gen Empty_set Att2).
  Local Abbreviation ttm := (talg_term V Ty Sym Empty_set Att2 Obj).
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 (delta_row En1) tgen Obj).
  Local Abbreviation emb :=
    (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation ipres :=
    (inst_pres V Ty En1 Sym Fk1 Att1 (delta_row En1) tgen Obj).

  Lemma dpo_decl_objs (D : ipres) (js : list (Obj * Ty)) p :
    In p js -> In (fst p, snd p) (col_objs (pi_dec_collage D js)).
  Proof.
    intro Hj. destruct js as [|j js']; [destruct Hj|].
    unfold col_objs. apply in_flat_map.
    exists (Build_col_eq [] (t_obj (fst p) (snd p)) (t_obj (fst p) (snd p))).
    split.
    - cbn [pi_dec_collage pi_declare col_eqs]. apply in_or_app. right.
      apply in_map_iff. exists p. split; [reflexivity|exact Hj].
    - cbn. left. reflexivity.
  Qed.

  Lemma dpo_fin (D : ipres) (sg : base_sig Ty Sym) (sks : list (tgen * Ty))
      (l r : ttm) ty a b :
    sg = ts_sig (sch_ts (inst_sch D)) -> sks = inst_sks D ->
    has_sort obj_test
      (@Build_term_decls Ty Empty_set Sym Empty_set Empty_set Empty_set tgen Cls
         sg java_tys [] [] [] [] sks) [] [] l (s_ty ty) ->
    has_sort obj_test
      (@Build_term_decls Ty Empty_set Sym Empty_set Empty_set Empty_set tgen Cls
         sg java_tys [] [] [] [] sks) [] [] r (s_ty ty) ->
    emb l = dl_ok a -> emb r = dl_ok b ->
    (a = b \/ In (Build_inst_eq a b) (inst_eqs D)) ->
    pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec)
      Obj_eq_dec En1_eq_dec D [] a b.
  Proof.
    intros Esg Esks Hl Hr Ea Eb Hab.
    unfold pu_eq_with, pu_th_with. cbn [app].
    set (js := pu_term_values java_tys obj_test Ty_eq_dec
                 (sig_sorts (col_sig (inst_collage D))) [a; b]).
    set (C := pi_dec_collage D js).
    assert (Csig : col_sig C = sg)
      by (subst sg; unfold C; destruct js; reflexivity).
    assert (Csks : col_sks C = inst_sks D)
      by (unfold C; destruct js; reflexivity).
    assert (Hsym : forall f dom cod, maps_to (sig_syms sg) f (dom, cod) ->
      Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1 (delta_row En1) tgen Obj
       Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec)
       (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec (h_sym f) (kb_syms_of C)
      = Some (map inl dom, inl cod)).
    { intros f dom cod HM. rewrite swc_lk_sym, Csig, (dpo_sym_lookup _ _ _ _ HM).
      reflexivity. }
    assert (Hsk : forall g ty0, maps_to sks g ty0 ->
      Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1 (delta_row En1) tgen Obj
       Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec)
       (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec (h_sk g) (kb_syms_of C)
      = Some ([], inl ty0)).
    { intros g ty0 HM. rewrite swc_lk_sk, Csks.
      subst sks.
      rewrite (proj2 (assoc_lookup_correct_proof _ _ (pi_ygen_eq_dec Att2_eq_dec) _ _ _) HM).
      reflexivity. }
    assert (Hob : forall u, In u [a; b] -> forall p, In p (term_objs u) ->
      pu_obj_accepted java_tys obj_test Ty_eq_dec (sig_sorts sg) p = true ->
      Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1 (delta_row En1) tgen Obj
       Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec)
       (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec (h_obj (fst p) (snd p)) (kb_syms_of C)
      = Some ([], inl (snd p))).
    { intros u Hu p Hp Hacc.
      assert (Hj : In p js).
      { unfold js, pu_term_values. apply filter_In. split.
        - apply in_flat_map. exists u. split; [exact Hu|exact Hp].
        - subst sg. exact Hacc. }
      pose proof (dpo_decl_objs D js p Hj) as Hc. fold C in Hc.
      exact (lk_obj_in C (fst p) (snd p) Hc). }
    pose proof (dpo_emb_acc (En2 := En2) (Fk2 := Fk2) (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) java_tys obj_test Ty_eq_dec sg sks l ty Hl) as (a' & Ea' & Aa).
    rewrite Ea in Ea'. injection Ea' as <-.
    pose proof (dpo_emb_acc (En2 := En2) (Fk2 := Fk2) (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) java_tys obj_test Ty_eq_dec sg sks r ty Hr) as (b' & Eb' & Ab).
    rewrite Eb in Eb'. injection Eb' as <-.
    assert (Sa : kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec
       En1_eq_dec (kb_syms_of C) [] a = Some (inl ty)).
    { apply (dpo_emb_sort (En2 := En2) (Fk2 := Fk2) java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec sg sks (kb_syms_of C) Hsym Hsk
        l ty a Hl Ea).
      intros p Hp. apply (Hob a (or_introl eq_refl) p Hp (Aa p Hp)). }
    assert (Sb : kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec
       En1_eq_dec (kb_syms_of C) [] b = Some (inl ty)).
    { apply (dpo_emb_sort (En2 := En2) (Fk2 := Fk2) java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec sg sks (kb_syms_of C) Hsym Hsk
        r ty b Hr Eb).
      intros p Hp. apply (Hob b (or_intror (or_introl eq_refl)) p Hp (Ab p Hp)). }
    fold C.
    destruct Hab as [<-|Hin].
    - apply pv_refl with (s := inl ty).
      + intros x s [].
      + exact Sa.
    - apply pv_ax with (s := inl ty).
      + cbn [col_theory col_to_kb kb_eqs]. apply in_map_iff.
        exists (Build_col_eq [] a b). split; [reflexivity|].
        assert (Hi : In (Build_col_eq [] a b) (col_eqs (inst_collage D))).
        { cbn [inst_collage col_eqs]. apply in_or_app. right.
          apply in_map_iff. exists (Build_inst_eq a b). split; [reflexivity|exact Hin]. }
        unfold C. destruct js; [exact Hi|].
        cbn [pi_declare col_eqs]. apply in_or_app. left. exact Hi.
      + intros x s [].
      + exact Sa.
      + exact Sb.
  Qed.
End Fin.

(* ------------------------------------------------------------------ *)
(* (2) Sorts of the translated sides.                                   *)
(* ------------------------------------------------------------------ *)

Section Sorts.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj).
  Variable fuel : nat.
  Variable sc : schema V Ty En Sym Fk Att Obj.
  Variable C : collage V Ty En Sym Fk Att Gen Sk Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.
  Variable HS : saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T.
  Variable HA : talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = ta_ok A.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation SD := (sch_decls java_tys sc).
  Local Abbreviation PD := (Spec.pi_types.pi_types_decls (sch_ts sc) java_tys A).

  Lemma dpo_in_sat_en_r en x tx :
    In (x, (en, tx)) (sat_rows T) -> In x (sat_en En_eq_dec T en).
  Proof.
    intro H. unfold sat_en, rows_of. apply in_map_iff.
    exists (x, tx). split; [reflexivity|].
    apply in_map_iff. exists (x, (en, tx)). split; [reflexivity|].
    apply filter_In. split; [exact H|]. simpl.
    destruct (En_eq_dec en en) as [_|N]; [reflexivity|contradiction N; reflexivity].
  Qed.

  Lemma dpo_att_gen a en ty x tx :
    maps_to (sch_atts sc) a (en, ty) -> In en (sch_ens sc) ->
    In (x, (en, tx)) (sat_rows T) ->
    maps_to (talg_sks A) (inr (x, a)) ty.
  Proof.
    intros Hm Hen Hrow.
    pose proof (dpo_in_sat_en_r en x tx Hrow) as Hx.
    pose proof (tns_maps_kl Att_eq_dec _ _ _ Hm) as Hk.
    pose proof (tns_kl_first Att_eq_dec _ _ _ Hk) as Hf.
    pose proof (talg_of_att_gens_proof V Ty En Sym Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec sc C T A en x a ty HA Hen Hx Hf) as Hin.
    destruct (proj2 (talg_of_gens_exact_proof V Ty En Sym Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec sc C T A HA)
      (inr (x, a)) (in_map fst _ _ Hin)) as (ty' & Hl & Hd).
    simpl in Hd. destruct Hd as (en' & _ & _ & _ & Hk').
    rewrite Hk in Hk'. injection Hk' as <- <-.
    exact (proj1 (assoc_lookup_correct_proof _ _ _ _ _ _) Hl).
  Qed.

  Variable v : V.
  Variable en0 : En.
  Variable w : tm.
  Variable x0 : nat.
  Variable Hw : talg_nf Fk_eq_dec Gen_eq_dec T w = Some x0.
  Variable Hx0 : In x0 (sat_en En_eq_dec T en0).

  Definition dpo_tcp (srt : sort Ty En) (u : tm) : Prop :=
    match srt with
    | s_en en => exists x tx, talg_nf Fk_eq_dec Gen_eq_dec T u = Some x
                   /\ In (x, (en, tx)) (sat_rows T)
    | s_ty ty => exists l, trans_x Fk_eq_dec Gen_eq_dec T u = ta_ok l
                   /\ has_sort obj_test PD [] [] l (s_ty ty)
    end.

  Lemma dpo_maps_single {K X : Type} (k y : K) (e f : X) :
    maps_to [(k, e)] y f -> y = k /\ f = e.
  Proof.
    intros (l1 & l2 & E & _). destruct l1 as [|p l1].
    - simpl in E. injection E as -> -> _. split; reflexivity.
    - simpl in E. injection E as _ E. destruct l1; discriminate E.
  Qed.

  Lemma dpo_tc (s : sch_term V Ty Sym Fk Att Obj) :
    forall srt, has_sort obj_test SD [] [(v, en0)] s srt ->
    dpo_tcp srt (subst1 V_eq_dec v w (col_sch_lift (Gen := Gen) (Sk := Sk) s)).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun s => forall srt, has_sort obj_test SD [] [(v, en0)] s srt ->
         dpo_tcp srt (subst1 V_eq_dec v w (col_sch_lift (Gen := Gen) (Sk := Sk) s)))
      _ _ _ _ _ _ _ s).
    - intros y srt H. inversion H; subst.
      + exfalso. eapply tns_maps_nil. eassumption.
      + match goal with HM : maps_to [(v, en0)] y _ |- _ =>
          destruct (dpo_maps_single _ _ _ _ HM) as [-> ->] end.
        cbn [col_sch_lift subst1 dpo_tcp].
        destruct (V_eq_dec v v) as [_|N]; [|contradiction N; reflexivity].
        destruct (dpo_in_sat_en En_eq_dec T en0 x0 Hx0) as [tx Htx].
        exists x0, tx. split; [exact Hw|exact Htx].
    - intros f args IH srt H. inversion H; subst.
      match goal with H9 : Forall2 _ args _ |- _ => rename H9 into HF end.
      match goal with H8 : maps_to _ f _ |- _ => rename H8 into HM end.
      match goal with H7 : sort_declared _ (s_ty _) |- _ => rename H7 into HD end.
      cbn [col_sch_lift subst1 dpo_tcp].
      rewrite tgo_sym.
      assert (G : exists ls,
        tgo Fk_eq_dec Gen_eq_dec T
          (map (subst1 V_eq_dec v w) (map (col_sch_lift (Gen := Gen) (Sk := Sk)) args))
        = ta_ok ls
        /\ Forall2 (fun u dd => has_sort obj_test PD [] [] u (s_ty dd)) ls dom).
      { clear H HM HD. revert dom HF.
        induction IH as [|u us Pu Pus IHus]; intros dom0 HF0.
        - inversion HF0; subst. exists []. split; [reflexivity|constructor].
        - inversion HF0 as [|? dd ? ds Hu Hus]; subst.
          destruct (Pu (s_ty dd) Hu) as (l & El & Hl).
          destruct (IHus ds Hus) as (ls & Els & Hls).
          exists (l :: ls). split.
          + cbn [map tgo]. rewrite El, Els. reflexivity.
          + constructor; [exact Hl|exact Hls]. }
      destruct G as (ls & Els & Hls).
      rewrite Els. exists (t_sym f ls). split; [reflexivity|].
      eapply hs_sym; [exact HM|exact Hls|exact HD].
    - intros a arg IH srt H. inversion H; subst.
      match goal with H8 : maps_to _ a _ |- _ => rename H8 into HM end.
      match goal with H7 : has_sort _ _ _ _ arg _ |- _ => rename H7 into Ha end.
      match goal with H6 : sort_declared _ (s_ty _) |- _ => rename H6 into HD end.
      pose proof (tns_has_sort_declared _ _ _ _ _ _ Ha) as Hen.
      cbn in Hen.
      destruct (IH _ Ha) as (x & tx & Ex & Hrow).
      cbn [col_sch_lift subst1 dpo_tcp trans_x]. rewrite Ex.
      exists (t_sk (inr (x, a))). split; [reflexivity|].
      apply hs_sk; [|exact HD].
      exact (dpo_att_gen a _ _ x tx HM Hen Hrow).
    - intros k arg IH srt H. inversion H; subst.
      match goal with H8 : maps_to _ k _ |- _ => rename H8 into HM end.
      match goal with H7 : has_sort _ _ _ _ arg _ |- _ => rename H7 into Ha end.
      destruct (IH _ Ha) as (x & tx & Ex & Hrow).
      cbn [col_sch_lift subst1 dpo_tcp talg_nf]. rewrite Ex.
      destruct (saturate_fk_total_proof V Ty En Sym Fk Att Gen Sk Obj
        En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C T x _ _ tx k HS Hrow
        (tns_maps_first Fk_eq_dec _ _ _ HM)) as (y & ty & Ey & Hy).
      exists y, ty. split; [exact Ey|exact Hy].
    - intros g. destruct g.
    - intros s0. destruct s0.
    - intros o ty srt H. inversion H; subst.
      cbn [col_sch_lift subst1 dpo_tcp trans_x].
      exists (t_obj o ty). split; [reflexivity|].
      eapply hs_obj; eassumption.
  Qed.
End Sorts.

Section Eqs.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation tx := (trans_x Fk_eq_dec Gen_eq_dec T).
  Local Abbreviation teq := (trans_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T).

  Lemma dpo_teq_in (l r : tm) k p :
    teq l r = ta_ok k -> In p k ->
    exists l' r', tx l = ta_ok l' /\ tx r = ta_ok r' /\ p = (l', r').
  Proof.
    unfold trans_eq. intros E Hp.
    destruct (tx l) as [l'|w]; [|discriminate].
    destruct (tx r) as [r'|w]; [|discriminate].
    destruct (talg_term_eqb _ _ _ _ _ _ l' r'); injection E as <-; [destruct Hp|].
    destruct Hp as [<-|[]]. exists l', r'. split; [reflexivity|split; reflexivity].
  Qed.

  Lemma dpo_teq_cover (l r : tm) k l' r' :
    teq l r = ta_ok k -> tx l = ta_ok l' -> tx r = ta_ok r' ->
    l' = r' \/ In (l', r') k.
  Proof.
    unfold trans_eq. intros E El Er. rewrite El, Er in E.
    destruct (talg_term_eqb _ _ _ _ _ _ l' r') eqn:Eb.
    - left. unfold talg_term_eqb in Eb.
      exact (proj1 (term_eqb_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l' r') Eb).
    - injection E as <-. right. left. reflexivity.
  Qed.

  Lemma dpo_col_eqs_in es k p :
    talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T es = ta_ok k -> In p k ->
    exists ce k', In ce es /\ ceq_ctx ce = []
      /\ teq (ceq_lhs ce) (ceq_rhs ce) = ta_ok k' /\ In p k'.
  Proof.
    revert k. induction es as [|ce es IH]; intros k E Hp.
    - cbn in E. injection E as <-. destruct Hp.
    - cbn [talg_col_eqs] in E.
      destruct (ceq_ctx ce) as [|c0 cs] eqn:Ec.
      + destruct (has_type_type (ceq_lhs ce)) as [[|]|]; [|..|discriminate].
        * destruct (teq (ceq_lhs ce) (ceq_rhs ce)) as [k1|w] eqn:E1; [|discriminate].
          destruct (talg_col_eqs _ _ _ _ _ _ _ _ T es) as [k2|w] eqn:E2; [|discriminate].
          injection E as <-. apply in_app_or in Hp. destruct Hp as [Hp|Hp].
          -- exists ce, k1. split; [left; reflexivity|]. split; [exact Ec|].
             split; [exact E1|exact Hp].
          -- destruct (IH k2 eq_refl Hp) as (ce' & k' & H1 & H2 & H3 & H4).
             exists ce', k'. split; [right; exact H1|]. split; [exact H2|split; assumption].
        * destruct (IH k E Hp) as (ce' & k' & H1 & H2 & H3 & H4).
          exists ce', k'. split; [right; exact H1|]. split; [exact H2|split; assumption].
      + destruct (IH k E Hp) as (ce' & k' & H1 & H2 & H3 & H4).
        exists ce', k'. split; [right; exact H1|]. split; [exact H2|split; assumption].
  Qed.

  Local Abbreviation lhs_at e q :=
    (subst1 V_eq_dec (sch_eq_var e) q (col_sch_lift (Gen := Gen) (Sk := Sk) (sch_eq_lhs e))).
  Local Abbreviation rhs_at e q :=
    (subst1 V_eq_dec (sch_eq_var e) q (col_sch_lift (Gen := Gen) (Sk := Sk) (sch_eq_rhs e))).

  Lemma dpo_sch_eq_go_in (e : sch_eq V Ty En Sym Fk Att Obj) xs k :
    (fix go (xs : list nat) : ta_run V Ty En Sym Fk Att Gen Sk Obj (list (ttm * ttm)) :=
      match xs with
      | [] => ta_ok []
      | x :: xs' =>
          match sat_repr T x with
          | None => ta_stop (ta_no_repr x)
          | Some q =>
              match teq (lhs_at e q) (rhs_at e q) with
              | ta_stop w => ta_stop w
              | ta_ok k =>
                  match go xs' with
                  | ta_stop w => ta_stop w
                  | ta_ok r => ta_ok (k ++ r)
                  end
              end
          end
      end) xs = ta_ok k ->
    (forall p, In p k -> exists x q k', In x xs /\ sat_repr T x = Some q
       /\ teq (lhs_at e q) (rhs_at e q) = ta_ok k' /\ In p k')
    /\ (forall x, In x xs -> exists q k', sat_repr T x = Some q
       /\ teq (lhs_at e q) (rhs_at e q) = ta_ok k' /\ incl k' k).
  Proof.
    revert k. induction xs as [|x xs IH]; intros k E.
    - injection E as <-. split; [intros p []|intros x []].
    - destruct (sat_repr T x) as [q|] eqn:Eq; [|discriminate].
      destruct (teq (lhs_at e q) (rhs_at e q)) as [k1|w] eqn:E1; [|discriminate].
      match type of E with
      | match ?g with _ => _ end = _ =>
          destruct g as [k2|w] eqn:E2; [|discriminate]
      end.
      injection E as <-. destruct (IH k2 eq_refl) as [IH1 IH2]. split.
      + intros p Hp. apply in_app_or in Hp. destruct Hp as [Hp|Hp].
        * exists x, q, k1. split; [left; reflexivity|]. split; [exact Eq|split; assumption].
        * destruct (IH1 p Hp) as (x' & q' & k' & H1 & H2 & H3 & H4).
          exists x', q', k'. split; [right; exact H1|]. split; [exact H2|split; assumption].
      + intros x' [<-|Hx'].
        * exists q, k1. split; [exact Eq|]. split; [exact E1|].
          intros a Ha. apply in_or_app. left. exact Ha.
        * destruct (IH2 x' Hx') as (q' & k' & H1 & H2 & H3).
          exists q', k'. split; [exact H1|]. split; [exact H2|].
          intros a Ha. apply in_or_app. right. exact (H3 a Ha).
  Qed.

  Lemma dpo_sch_eqs_in es k :
    talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T es = ta_ok k ->
    (forall p, In p k -> exists e x q k', In e es
       /\ sch_side_is_entity (sch_eq_lhs e) = false
       /\ In x (sat_en En_eq_dec T (sch_eq_en e)) /\ sat_repr T x = Some q
       /\ teq (lhs_at e q) (rhs_at e q) = ta_ok k' /\ In p k')
    /\ (forall e x, In e es -> sch_side_is_entity (sch_eq_lhs e) = false ->
       In x (sat_en En_eq_dec T (sch_eq_en e)) ->
       exists q k', sat_repr T x = Some q
       /\ teq (lhs_at e q) (rhs_at e q) = ta_ok k' /\ incl k' k).
  Proof.
    revert k. induction es as [|e es IH]; intros k E.
    - cbn in E. injection E as <-. split; [intros p []|intros e x []].
    - cbn [talg_sch_eqs] in E.
      destruct (sch_side_is_entity (sch_eq_lhs e)) eqn:Es.
      + destruct (IH k E) as [IH1 IH2]. split.
        * intros p Hp. destruct (IH1 p Hp) as (e' & x & q & k' & H1 & H2 & H3 & H4 & H5 & H6).
          exists e', x, q, k'. split; [right; exact H1|]. auto.
        * intros e' x [<-|He'] Hn Hx; [rewrite Es in Hn; discriminate|].
          exact (IH2 e' x He' Hn Hx).
      + unfold talg_sch_eq in E.
        match type of E with
        | match ?g with _ => _ end = _ =>
            destruct g as [k1|w] eqn:E1; [|discriminate]
        end.
        destruct (talg_sch_eqs _ _ _ _ _ _ _ _ _ T es) as [k2|w] eqn:E2; [|discriminate].
        injection E as <-.
        destruct (dpo_sch_eq_go_in e _ k1 E1) as [_ G2].
        destruct (IH k2 eq_refl) as [IH1 IH2]. split.
        * intros p Hp. apply in_app_or in Hp. destruct Hp as [Hp|Hp].
          -- destruct (proj1 (dpo_sch_eq_go_in e _ k1 E1) p Hp)
               as (x & q & k' & H1 & H2 & H3 & H4).
             exists e, x, q, k'. split; [left; reflexivity|]. auto.
          -- destruct (IH1 p Hp) as (e' & x & q & k' & H1 & H2 & H3 & H4 & H5 & H6).
             exists e', x, q, k'. split; [right; exact H1|]. auto.
        * intros e' x [<-|He'] Hn Hx.
          -- destruct (G2 x Hx) as (q & k' & H1 & H2 & H3).
             exists q, k'. split; [exact H1|]. split; [exact H2|].
             intros a Ha. apply in_or_app. left. exact (H3 a Ha).
          -- destruct (IH2 e' x He' Hn Hx) as (q & k' & H1 & H2 & H3).
             exists q, k'. split; [exact H1|]. split; [exact H2|].
             intros a Ha. apply in_or_app. right. exact (H3 a Ha).
  Qed.
End Eqs.

Section Inv.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variables (v : V) (w q : term V Ty Sym Fk Att Gen Sk Obj).
  Variable Hwq : talg_nf Fk_eq_dec Gen_eq_dec T w = talg_nf Fk_eq_dec Gen_eq_dec T q.
  Variable Hns : forall l, trans_x Fk_eq_dec Gen_eq_dec T w <> ta_ok l.

  Lemma dpo_inv (t : term V Ty Sym Fk Att Gen Sk Obj) :
    talg_nf Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec v w t)
      = talg_nf Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec v q t)
    /\ forall l, trans_x Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec v w t) = ta_ok l ->
       trans_x Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec v q t) = ta_ok l.
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => talg_nf Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec v w t)
         = talg_nf Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec v q t)
       /\ forall l, trans_x Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec v w t) = ta_ok l ->
          trans_x Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec v q t) = ta_ok l)
      _ _ _ _ _ _ _ t).
    - intros y. cbn [subst1]. destruct (V_eq_dec y v).
      + split; [exact Hwq|]. intros l El. exfalso. exact (Hns l El).
      + split; [reflexivity|]. intros l El. exact El.
    - intros f args IH. cbn [subst1 talg_nf]. split; [reflexivity|].
      intros l. rewrite !tgo_sym.
      assert (G : forall ls, tgo Fk_eq_dec Gen_eq_dec T (map (subst1 V_eq_dec v w) args)
                     = ta_ok ls ->
                  tgo Fk_eq_dec Gen_eq_dec T (map (subst1 V_eq_dec v q) args) = ta_ok ls).
      { induction IH as [|u us Pu Pus IHus]; intros ls E; [exact E|].
        cbn [map tgo] in E |- *.
        destruct (trans_x Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec v w u)) as [u'|z] eqn:Eu;
          [|discriminate].
        rewrite (proj2 Pu u' eq_refl).
        destruct (tgo Fk_eq_dec Gen_eq_dec T (map (subst1 V_eq_dec v w) us)) as [us'|z] eqn:Eus;
          [|discriminate].
        rewrite (IHus us' eq_refl). exact E. }
      destruct (tgo Fk_eq_dec Gen_eq_dec T (map (subst1 V_eq_dec v w) args)) as [ls|z] eqn:E;
        [|discriminate].
      rewrite (G ls eq_refl). exact (fun H => H).
    - intros a arg [IH1 IH2]. cbn [subst1 talg_nf trans_x]. split; [reflexivity|].
      rewrite IH1. intros l H.
      destruct (talg_nf Fk_eq_dec Gen_eq_dec T (subst1 V_eq_dec v q arg));
        [exact H|discriminate].
    - intros k arg [IH1 IH2]. cbn [subst1 talg_nf trans_x]. rewrite IH1.
      split; [reflexivity|]. intros l H. discriminate.
    - intros g. cbn [subst1]. split; [reflexivity|exact (fun l H => H)].
    - intros s. cbn [subst1]. split; [reflexivity|exact (fun l H => H)].
    - intros o ty. cbn [subst1]. split; [reflexivity|exact (fun l H => H)].
  Qed.
End Inv.

Section TS.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable sc : schema V Ty En Sym Fk Att Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.

  Lemma dpo_ts (u : term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj) :
    forall ty, ts_has_type java_tys obj_test (ts_sig (sch_ts sc)) [] u ty ->
    exists l, trans_x Fk_eq_dec Gen_eq_dec T
                (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) u) = ta_ok l
      /\ has_sort obj_test (pi_types_decls (sch_ts sc) java_tys A) [] [] l (s_ty ty).
  Proof.
    unfold ts_has_type.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
      (fun u => forall ty,
         has_sort obj_test (ts_decls java_tys (ts_sig (sch_ts sc))) [] no_en_ctx u (s_ty ty) ->
         exists l, trans_x Fk_eq_dec Gen_eq_dec T
                     (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) u) = ta_ok l
           /\ has_sort obj_test (pi_types_decls (sch_ts sc) java_tys A) [] [] l (s_ty ty))
      _ _ _ _ _ _ _ u).
    - intros y ty H. inversion H; subst. exfalso. eapply tns_maps_nil. eassumption.
    - intros f args IH ty H. inversion H; subst.
      match goal with H9 : Forall2 _ args _ |- _ => rename H9 into HF end.
      match goal with H8 : maps_to _ f _ |- _ => rename H8 into HM end.
      match goal with H7 : sort_declared _ (s_ty _) |- _ => rename H7 into HD end.
      cbn [col_ts_lift]. rewrite tgo_sym.
      assert (G : exists ls,
        tgo Fk_eq_dec Gen_eq_dec T
          (map (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk)) args) = ta_ok ls
        /\ Forall2 (fun u dd => has_sort obj_test (pi_types_decls (sch_ts sc) java_tys A)
                                  [] [] u (s_ty dd)) ls dom).
      { clear H HM HD. revert dom HF.
        induction IH as [|u0 us Pu Pus IHus]; intros dom0 HF0.
        - inversion HF0; subst. exists []. split; [reflexivity|constructor].
        - inversion HF0 as [|? dd ? ds Hu Hus]; subst.
          destruct (Pu dd Hu) as (l & El & Hl).
          destruct (IHus ds Hus) as (ls & Els & Hls).
          exists (l :: ls). split.
          + cbn [map tgo]. rewrite El, Els. reflexivity.
          + constructor; [exact Hl|exact Hls]. }
      destruct G as (ls & Els & Hls).
      rewrite Els. exists (t_sym f ls). split; [reflexivity|].
      eapply hs_sym; [exact HM|exact Hls|exact HD].
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros s0. destruct s0.
    - intros o ty0 ty H. inversion H; subst.
      cbn [col_ts_lift trans_x].
      exists (t_obj o ty). split; [reflexivity|].
      eapply hs_obj; eassumption.
  Qed.
End TS.

Lemma dpo_l1 {V Ty En Sym Fk Att Obj Cls : Type} (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls) ctxt ctxe
    (s : term V Ty Sym Fk Att Empty_set Empty_set Obj) srt :
  sch_side_is_entity s = false -> has_sort obj_test D ctxt ctxe s srt ->
  exists ty, srt = s_ty ty.
Proof.
  intros Hn Hs. destruct s as [y|f args|a arg|k arg|g|s0|o ty]; cbn in Hn;
    try discriminate.
  - inversion Hs; subst. exists cod. reflexivity.
  - inversion Hs; subst. eexists. reflexivity.
  - destruct g.
  - destruct s0.
  - inversion Hs; subst. exists ty. reflexivity.
Qed.

Section Final.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                  (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Variable fuel : nat.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable t : En2.
  Variable YT : sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj.
  Variable YA : talg V Ty Sym Empty_set Att2 Obj.
  Variable DO : delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj.
  Variable Hwf : sch_wf java_tys obj_test (map_dst M).
  Variable Hts : sch_ts (map_src M) = sch_ts (map_dst M).
  Variable HR : repr_tables En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel (map_dst M) tt t
                = rr_ok YT.
  Variable HA : talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec (map_dst M)
      (inst_collage (@repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (map_dst M) tt t))
      YT = ta_ok YA.
  Variable HD : delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec M YT YA
    = dl_ok DO.

  Local Abbreviation IP := (@repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (map_dst M) tt t).
  Local Abbreviation C := (inst_collage IP).
  Local Abbreviation PD := (pi_types_decls (sch_ts (map_dst M)) java_tys YA).
  Local Abbreviation emb := (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation txY := (trans_x Fk2_eq_dec pi_unit_eq_dec YT).

  Lemma dpo_HS :
    saturate En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel (map_dst M) C = run_ok YT.
  Proof.
    pose proof HR as H. unfold repr_tables, saturate_inst in H.
    match type of H with
    | (if ?c then _ else _) = _ => destruct c as [_|_]; [|discriminate]
    end.
    match type of H with
    | match ?g with _ => _ end = _ => destruct g as [s|w] eqn:E; [|discriminate]
    end.
    injection H as H1. rewrite <- H1. exact E.
  Qed.

  Lemma dpo_DO :
    inst_sch (dlo_pres DO) = map_src M
    /\ inst_sks (dlo_pres DO) = talg_sks YA
    /\ dlo_talg DO = YA
    /\ forall l r, In (l, r) (talg_eqs YA) ->
       exists a b, emb l = dl_ok a /\ emb r = dl_ok b
         /\ (a = b \/ In (Build_inst_eq a b) (inst_eqs (dlo_pres DO))).
  Proof.
    pose proof HD as H.
    unfold delta_inst, dl_bind in H.
    destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M YT) as [rows|w]; [|discriminate].
    destruct (dl_map _ rows) as [data|w]; [|discriminate].
    destruct (dl_map _ (talg_eqs YA)) as [e1|w] eqn:E1; [|discriminate].
    destruct (dl_map _ (talg_sks YA)) as [e2|w]; [|discriminate].
    injection H as H. rewrite <- H. cbn [dlo_pres dlo_talg inst_sch inst_sks inst_eqs].
    split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
    intros l r Hin.
    destruct (dpo_dl_map_in _ _ _ (l, r) E1 Hin) as (b0 & Eb & Hb).
    cbn [fst snd] in Eb. unfold dl_bind in Eb.
    destruct (emb l) as [a|w]; [|discriminate].
    destruct (emb r) as [b|w]; [|discriminate].
    injection Eb as <-. exists a, b. split; [reflexivity|split; [reflexivity|]].
    unfold delta_eq_if in Hb.
    match type of Hb with
    | In (if ?c then _ else _) _ => destruct c eqn:Eq
    end.
    - left. unfold delta_term_eqb in Eq.
      exact (proj1 (term_eqb_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b) Eq).
    - right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left.
      apply in_concat. exists [Build_inst_eq a b]. split; [exact Hb|left; reflexivity].
  Qed.
  Lemma dpo_ty l r :
    In (l, r) (talg_eqs YA) ->
    exists ty, has_sort obj_test PD [] [] l (s_ty ty)
               /\ has_sort obj_test PD [] [] r (s_ty ty).
  Proof.
    intro Hin. pose proof HA as H. unfold talg_of in H.
    destruct (talg_col_eqs _ _ _ _ _ _ _ _ YT (col_eqs C)) as [e1|w] eqn:E1;
      [|discriminate].
    destruct (talg_sch_eqs _ _ _ _ _ _ _ _ _ YT (sch_eqs (map_dst M))) as [e2|w] eqn:E2;
      [|discriminate].
    injection H as H. rewrite <- H in Hin. cbn [talg_eqs] in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    - destruct (dpo_col_eqs_in _ _ _ _ _ _ _ _ YT _ _ _ E1 Hin)
        as (ce & k' & Hce & Hctx & Ek & Hp).
      destruct (dpo_teq_in _ _ _ _ _ _ _ _ _ _ _ _ _ Ek Hp) as (l' & r' & El & Er & Epq).
      injection Epq as <- <-.
      simpl in Hce. rewrite app_nil_r in Hce.
      apply in_app_or in Hce. destruct Hce as [Hce|Hce].
      + apply in_map_iff in Hce. destruct Hce as (e & <- & _). discriminate Hctx.
      + apply in_map_iff in Hce. destruct Hce as (e & <- & He).
        cbn [ts_eq_to_col ceq_ctx ceq_lhs ceq_rhs] in Hctx, El, Er.
        unfold ts_ctx_to_col in Hctx. apply map_eq_nil in Hctx.
        destruct Hwf as [[_ Htsw] _].
        destruct (Htsw e He) as (_ & _ & ty & Hl & Hr). rewrite Hctx in Hl, Hr.
        destruct (dpo_ts java_tys obj_test Fk2_eq_dec pi_unit_eq_dec (map_dst M) YT YA
                    _ ty Hl) as (l2 & El2 & Hl2).
        destruct (dpo_ts java_tys obj_test Fk2_eq_dec pi_unit_eq_dec (map_dst M) YT YA
                    _ ty Hr) as (r2 & Er2 & Hr2).
        rewrite El in El2. rewrite Er in Er2.
        injection El2 as <-. injection Er2 as <-.
        exists ty. split; assumption.
    - destruct (proj1 (dpo_sch_eqs_in _ _ _ _ _ _ _ _ _ YT _ _ E2) _ Hin)
        as (e & x & q & k' & He & Hn & Hx & Hq & Ek & Hp).
      destruct (dpo_teq_in _ _ _ _ _ _ _ _ _ _ _ _ _ Ek Hp) as (l' & r' & El & Er & Epq).
      injection Epq as <- <-.
      destruct Hwf as (_ & _ & _ & _ & _ & Heqs).
      destruct (Heqs e He) as (_ & srt & Hl & Hr).
      unfold sch_has_sort, eq_ctxt, eq_ctxe in Hl, Hr.
      destruct (dpo_l1 _ _ _ _ _ _ Hn Hl) as [ty ->].
      pose proof (talg_nf_sorts_repr_proof V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                    En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel IP YT x q dpo_HS Hq) as Hqx.
      pose proof (dpo_tc java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                    Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec
                    dY fuel (map_dst M) C YT YA dpo_HS HA (sch_eq_var e) (sch_eq_en e)
                    q x Hqx Hx (sch_eq_lhs e) (s_ty ty) Hl) as Tl.
      pose proof (dpo_tc java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                    Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec
                    dY fuel (map_dst M) C YT YA dpo_HS HA (sch_eq_var e) (sch_eq_en e)
                    q x Hqx Hx (sch_eq_rhs e) (s_ty ty) Hr) as Tr.
      cbn [dpo_tcp] in Tl, Tr.
      destruct Tl as (l2 & El2 & Hl2). destruct Tr as (r2 & Er2 & Hr2).
      rewrite El in El2. rewrite Er in Er2.
      injection El2 as <-. injection Er2 as <-.
      exists ty. split; assumption.
  Qed.

  Lemma dpo_eq l r ty :
    has_sort obj_test PD [] [] l (s_ty ty) ->
    has_sort obj_test PD [] [] r (s_ty ty) ->
    (l = r \/ In (l, r) (talg_eqs YA)) ->
    @dpoe_proves V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec (dlo_pres DO) l r.
  Proof.
    intros Hl Hr Hor. destruct dpo_DO as (Hsch & Hsks & _ & Hem).
    assert (G : exists a b, emb l = dl_ok a /\ emb r = dl_ok b
              /\ (a = b \/ In (Build_inst_eq a b) (inst_eqs (dlo_pres DO)))).
    { destruct Hor as [<-|Hin].
      - destruct (dpo_emb_acc (En2 := En2) (Fk2 := Fk2) (En1 := En1) (Fk1 := Fk1)
                    (Att1 := Att1) java_tys obj_test Ty_eq_dec _ _ l ty Hl) as (a & Ea & _).
        exists a, a. split; [exact Ea|split; [exact Ea|left; reflexivity]].
      - exact (Hem l r Hin). }
    destruct G as (a & b & Ea & Eb & Hab).
    exists a, b. split; [exact Ea|split; [exact Eb|]].
    apply (dpo_fin (En2 := En2) (Fk2 := Fk2) java_tys obj_test V_eq_dec Ty_eq_dec
             Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec
             (dlo_pres DO) (ts_sig (sch_ts (map_dst M))) (talg_sks YA) l r ty a b).
    - rewrite Hsch, Hts. reflexivity.
    - rewrite Hsks. reflexivity.
    - exact Hl.
    - exact Hr.
    - exact Ea.
    - exact Eb.
    - exact Hab.
  Qed.

  Lemma dpo_a l r :
    In (l, r) (talg_eqs YA) ->
    @dpoe_proves V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec (dlo_pres DO) l r.
  Proof.
    intro Hin. destruct (dpo_ty l r Hin) as (ty & Hl & Hr).
    exact (dpo_eq l r ty Hl Hr (or_intror Hin)).
  Qed.

  Lemma dpo_b :
    @dpoe_obs_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      (map_dst M) YT (dlo_pres DO).
  Proof.
    intros e w x He Hn Hw Hx.
    pose proof Hwf as Hwf'.
    destruct Hwf' as (_ & _ & _ & _ & _ & Heqs).
    destruct (Heqs e He) as (_ & srt & Hl & Hr).
    unfold sch_has_sort, eq_ctxt, eq_ctxe in Hl, Hr.
    destruct (dpo_l1 _ _ _ _ _ _ Hn Hl) as [ty ->].
    pose proof (dpo_tc java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec
                  dY fuel (map_dst M) C YT YA dpo_HS HA (sch_eq_var e) (sch_eq_en e)
                  w x Hw Hx (sch_eq_lhs e) (s_ty ty) Hl) as Tl.
    pose proof (dpo_tc java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec
                  dY fuel (map_dst M) C YT YA dpo_HS HA (sch_eq_var e) (sch_eq_en e)
                  w x Hw Hx (sch_eq_rhs e) (s_ty ty) Hr) as Tr.
    cbn [dpo_tcp] in Tl, Tr.
    destruct Tl as (l & El & Hl2). destruct Tr as (r & Er & Hr2).
    exists l, r. split; [exact El|split; [exact Er|]].
    pose proof HA as H. unfold talg_of in H.
    destruct (talg_col_eqs _ _ _ _ _ _ _ _ YT (col_eqs C)) as [e1|w0] eqn:E1;
      [|discriminate].
    destruct (talg_sch_eqs _ _ _ _ _ _ _ _ _ YT (sch_eqs (map_dst M))) as [e2|w0] eqn:E2;
      [|discriminate].
    injection H as H.
    destruct (proj2 (dpo_sch_eqs_in _ _ _ _ _ _ _ _ _ YT _ _ E2) e x He Hn Hx)
      as (q & k' & Hq & Ek & Hinc).
    pose proof (talg_nf_sorts_repr_proof V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                  En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel IP YT x q dpo_HS Hq) as Hqx.
    assert (Hwq : talg_nf Fk2_eq_dec pi_unit_eq_dec YT w
                  = talg_nf Fk2_eq_dec pi_unit_eq_dec YT q).
    { rewrite Hw, Hqx. reflexivity. }
    assert (Hns : forall l0, txY w <> ta_ok l0).
    { intros l0 E. destruct w; cbn in Hw, E; discriminate. }
    pose proof (proj2 (dpo_inv V_eq_dec Fk2_eq_dec pi_unit_eq_dec YT (sch_eq_var e) w q
                  Hwq Hns (col_sch_lift (sch_eq_lhs e))) l El) as El'.
    pose proof (proj2 (dpo_inv V_eq_dec Fk2_eq_dec pi_unit_eq_dec YT (sch_eq_var e) w q
                  Hwq Hns (col_sch_lift (sch_eq_rhs e))) r Er) as Er'.
    apply (dpo_eq l r ty Hl2 Hr2).
    destruct (dpo_teq_cover _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ek El' Er') as [Heq|Hin].
    - left. exact Heq.
    - right. rewrite <- H. cbn [talg_eqs]. apply in_or_app. right. exact (Hinc _ Hin).
  Qed.
End Final.

Theorem delta_pres_talg_eqs_proof : delta_pres_talg_eqs.
Proof.
  unfold delta_pres_talg_eqs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t YT YA DO l r
    Hwf Hts HR HA HD Hin.
  exact (dpo_a java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
           Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
           dY fuel M t YT YA DO Hwf Hts HR HA HD l r Hin).
Qed.

Theorem delta_pres_obs_eqs_proof : delta_pres_obs_eqs.
Proof.
  unfold delta_pres_obs_eqs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t YT YA DO
    Hwf Hts HR HA HD.
  exact (dpo_b java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
           Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
           dY fuel M t YT YA DO Hwf Hts HR HA HD).
Qed.

Theorem delta_pres_obs_eqs_prep_proof : delta_pres_obs_eqs_prep.
Proof.
  unfold delta_pres_obs_eqs_prep.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t YT DO pl
    Hwf Hts H.
  unfold pi_prep in H. cbv zeta in H.
  destruct (repr_tables _ _ _ _ _ _ _ _) as [YT'|w] eqn:HR; try discriminate.
  match type of H with
  | match ?g with _ => _ end = _ => destruct g as [YA|w] eqn:HA; try discriminate
  end.
  match type of H with
  | match ?g with _ => _ end = _ => destruct g as [DO'|w] eqn:HD; try discriminate
  end.
  unfold pi_bind in H.
  match type of H with
  | match ?g with _ => _ end = _ => destruct g as [pl'|w]; try discriminate
  end.
  injection H as E1 E2 E3. subst.
  destruct (dpo_DO V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
              M YT YA DO HD) as (_ & _ & Etalg & _).
  split.
  - intros l r Hin. rewrite Etalg in Hin.
    exact (dpo_a java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
             Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
             dY fuel M t YT YA DO Hwf Hts HR HA HD l r Hin).
  - exact (dpo_b java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
             Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
             dY fuel M t YT YA DO Hwf Hts HR HA HD).
Qed.

Print Assumptions delta_pres_talg_eqs_proof.
Print Assumptions delta_pres_obs_eqs_proof.
Print Assumptions delta_pres_obs_eqs_prep_proof.
