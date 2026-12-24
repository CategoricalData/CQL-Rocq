(* sd-natural: helpers for
   sdnl_g3_step_eq_K (Proofs/sd_nat_lits_g3k_eq.v).
     - pv_lkM: provable equality in with_lits th L carries over to
       with_lits th L' whenever every symbol lookup of the first table
       succeeds the same way in the second (the general form of
       pv_litsM of Proofs/sigma_pointwise_types_pres.v);
     - lk_down: dropping from L the values already declared by the
       collage's own equations keeps every lookup;
     - hs_ent_noobjs / hs_tr_incl: a well-sorted term (has_sort) keeps
       its external values under translation (the has_sort form of
       trans_objs_incl of Proofs/sd_nat_lits_g3_lits_incl.v).
   No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_mapping Spec.base_translate Spec.base_collage
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound Spec.sigma_pointwise.
From CqlCoq Require Import Proofs.base_term Proofs.base_decide_sound
  Proofs.map_trans_respects_tables Proofs.sigma_pointwise_types_lpa.
From CqlCoq Require Proofs.sigma_types_iff_base.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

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

Section LkMono.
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

  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).

  Lemma g3k_ks : forall (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) L L',
    (forall h e, symlook h (kb_syms (with_lits th L)) = Some e ->
                 symlook h (kb_syms (with_lits th L')) = Some e) ->
    forall c t s,
    kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms (with_lits th L)) c t = Some s ->
    kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms (with_lits th L')) c t = Some s.
  Proof.
    intros th L L' Hi c t s H.
    exact (ksort_mono (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fkd := Fkd)
             (Attd := Attd) (Gend := Gend) (Skd := Skd) (Objd := Objd) (End := End)
             _ _ Hi c t s H).
  Qed.

  Lemma pv_lkM : forall (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) L L' c t u,
    (forall h e, symlook h (kb_syms (with_lits th L)) = Some e ->
                 symlook h (kb_syms (with_lits th L')) = Some e) ->
    PV (with_lits th L) c t u -> PV (with_lits th L') c t u.
  Proof.
    intros th L L' c t u Hi H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c l r s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u u' s _ IH H1 H2 | c k u u' s _ IH H1 H2
                   | gamma theta t t' sigma _ IH Hd Hm
                   | c | c t u ts us _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ =>
        provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End
          (with_lits th L') c ts us);
      unfold sort_of in *.
    - apply pv_refl with (s := s); [exact Hd | exact (g3k_ks th L L' Hi c t s Hs)].
    - apply pv_symm, IH.
    - eapply pv_trans; eassumption.
    - apply pv_ax with (s := s);
        [exact Hin | exact Hd | exact (g3k_ks th L L' Hi _ _ _ H1)
        | exact (g3k_ks th L L' Hi _ _ _ H2)].
    - apply pv_sym with (s := s);
        [exact Hd | exact IH | exact (g3k_ks th L L' Hi _ _ _ H1)
        | exact (g3k_ks th L L' Hi _ _ _ H2)].
    - apply pv_att with (s := s);
        [exact IH | exact (g3k_ks th L L' Hi _ _ _ H1)
        | exact (g3k_ks th L L' Hi _ _ _ H2)].
    - apply pv_fk with (s := s);
        [exact IH | exact (g3k_ks th L L' Hi _ _ _ H1)
        | exact (g3k_ks th L L' Hi _ _ _ H2)].
    - apply pv_subst with (theta := theta); [exact IH | exact Hd |].
      unfold ctx_morphism, sort_of in *. intros x s Hx.
      apply (g3k_ks th L L' Hi). apply Hm. exact Hx.
    - apply pa_nil.
    - apply pa_cons; assumption.
  Qed.

  (* Values of L already declared by C's equations can be dropped. *)
  Lemma lk_down : forall (C : col) L L',
    (forall p, In p L -> In p (col_objs C) \/ In p L') ->
    forall h e, symlook h (kb_syms (with_lits (col_to_kb C) L)) = Some e ->
                symlook h (kb_syms (with_lits (col_to_kb C) L')) = Some e.
  Proof.
    intros C L L' HL h e H.
    destruct h as [f|k|a|g|s|o ty].
    all: try (rewrite lkX in H by (intros; discriminate);
              rewrite lkX by (intros; discriminate); exact H).
    apply lkO_out in H. destruct H as [-> Hin].
    assert (Hin' : In (o, ty) (col_objs C) \/ In (o, ty) L')
      by (destruct Hin as [Hin|Hin]; [left; exact Hin | exact (HL _ Hin)]).
    destruct Hin' as [Hin'|Hin'].
    - cbn [with_lits kb_syms]. rewrite lk_app.
      rewrite (lk_obj_in _ _ _ Hin'). reflexivity.
    - apply lkO_in. exact Hin'.
  Qed.
End LkMono.

(* ------------------------------------------------------------------ *)
(* A well-sorted term keeps its external values under translation.    *)
(* ------------------------------------------------------------------ *)

Section HsObjs.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En1 Sym Fk1 Att1 Gen Sk Cls.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tr := (map_trans_term (Gen := Gen) (Sk := Sk) Vd Fk1d Att1d M).

  Lemma hs_ent_noobjs : forall (t : tm1) ct ce s,
    has_sort obj_test D ct ce t s -> forall en, s = s_en en -> term_objs t = [].
  Proof.
    intros t ct ce s H.
    induction H; intros en0 E; try discriminate; cbn [term_objs]; try reflexivity.
    exact (IHhas_sort _ eq_refl).
  Qed.

  Lemma g3k_path_objs : forall (path : list Fk2) (r : term V Ty Sym Fk2 Att2 Gen Sk Obj),
    incl (term_objs r) (term_objs (apply_path path r)).
  Proof.
    intros path. induction path as [|k p IH]; intros r; [apply incl_refl|].
    cbn [apply_path fold_left]. exact (IH (t_fk k r)).
  Qed.

  Lemma hs_tr_incl : forall (t : tm1) ct ce s,
    has_sort obj_test D ct ce t s ->
    forall u, tr t = tr_ok u -> incl (term_objs t) (term_objs u).
  Proof.
    refine (term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
      (fun t => forall ct ce s, has_sort obj_test D ct ce t s ->
         forall u, tr t = tr_ok u -> incl (term_objs t) (term_objs u))
      _ _ _ _ _ _ _).
    - intros x ct ce s _ u _ z [].
    - intros f args IH ct ce s Hs u H.
      assert (Hgen : forall dom rs,
        Forall2 (fun u d => has_sort obj_test D ct ce u (s_ty d)) args dom ->
        Proofs.sigma_types_iff_base.mtrs Vd Fk1d Att1d M args = inl rs ->
        incl (flat_map term_objs args) (flat_map term_objs rs)).
      { clear H Hs u s. induction IH as [|a l Ha _ IHl]; intros dom rs HF Em.
        - cbn in Em. injection Em as <-. apply incl_refl.
        - inversion HF as [|a' d0 l' dom' Hs0 HF']; subst.
          cbn [Proofs.sigma_types_iff_base.mtrs] in Em.
          destruct (tr a) as [ra|e] eqn:Ea; [|discriminate].
          destruct (Proofs.sigma_types_iff_base.mtrs Vd Fk1d Att1d M l) as [rl|e] eqn:El;
            [|discriminate].
          injection Em as <-. cbn [flat_map].
          apply incl_app.
          + apply incl_appl. exact (Ha _ _ _ Hs0 ra eq_refl).
          + apply incl_appr. exact (IHl _ _ HF' eq_refl). }
      rewrite Proofs.sigma_types_iff_base.map_trans_sym in H.
      destruct (Proofs.sigma_types_iff_base.mtrs Vd Fk1d Att1d M args) as [rs|e] eqn:Em;
        [|discriminate].
      injection H as <-. cbn [term_objs].
      inversion Hs; subst.
      match goal with
      | H2 : Forall2 _ args _ |- _ => exact (Hgen _ _ H2 eq_refl)
      end.
    - intros a arg IH ct ce s Hs u H.
      inversion Hs; subst. cbn [term_objs].
      match goal with
      | H2 : has_sort _ _ _ _ arg (s_en ?en) |- _ =>
          rewrite (hs_ent_noobjs _ _ _ _ H2 en eq_refl)
      end.
      intros z [].
    - intros k arg IH ct ce s Hs u H.
      inversion Hs; subst. cbn [map_trans_term] in H.
      destruct (tr arg) as [r|e] eqn:Er; [|discriminate].
      destruct (map_fk_img Fk1d M k) as [[e1 path]|]; [|discriminate].
      injection H as <-. cbn [term_objs].
      match goal with
      | H2 : has_sort _ _ _ _ arg _ |- _ =>
          eapply incl_tran; [exact (IH _ _ _ H2 r eq_refl)|]
      end.
      apply g3k_path_objs.
    - intros g _ _ _ _ u H. cbn in H. injection H as <-. apply incl_refl.
    - intros g _ _ _ _ u H. cbn in H. injection H as <-. apply incl_refl.
    - intros o ty _ _ _ _ u H. cbn in H. injection H as <-. apply incl_refl.
  Qed.
End HsObjs.
