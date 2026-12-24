(* dlt-h-ax-ent: the walk. An entity-sorted term of a schema equation is
   read as a row of the tables, and its row's representative is provably
   equal to the term with the variables replaced by representatives.
   Generic over the data. No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_cong
  Spec.base_decide_free Spec.base_collage Spec.base_saturate
  Spec.base_saturate_correct Spec.base_decide_sound Spec.base_instance
  Spec.pi_inst Spec.dlt_model.
From CqlCoq Require Import Proofs.dlt_h_ax_ent_core Proofs.base_decide_sound.
Set Warnings "-register-all".

#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Set Default Proof Using "All".

Section Walk.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {FkD AttD GenD SkD : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable I : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable js : list (Obj * Ty).
  Variable SKV : Sk -> option (nat + term V Ty Sym FkD AttD GenD SkD Obj).
  Variable AT : Att -> nat -> term V Ty Sym FkD AttD GenD SkD Obj.
  Variable E : V -> (nat + term V Ty Sym FkD AttD GenD SkD Obj)%type.
  Variable c : list (V * (Ty + En)).
  Variable sg : V -> term V Ty Sym Fk Att Gen Sk Obj.

  Local Abbreviation thI := (col_theory (inst_collage I)).
  Local Abbreviation thY := (col_theory (pi_declare (inst_collage I) js)).
  Local Abbreviation SLk := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation KS := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation PV := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec thI).
  Local Abbreviation SO := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec thI).

  Variable Hpres : sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T.
  Variable Hc : forall x s, ctx_lookup V Ty En V_eq_dec x c = Some s ->
    exists e n, s = inr e /\ E x = inl n /\ In (n, (e, sg x)) (sat_rows T).

  Lemma srt_eqb_true' (s s' : Ty + En) :
    srt_eqb Ty_eq_dec En_eq_dec s s' = true -> s = s'.
  Proof.
    destruct s, s'; cbn; try discriminate;
      match goal with |- context [if ?d then _ else _] => destruct d end;
      intro H; try discriminate; subst; reflexivity.
  Qed.

  Lemma srt_eqb_refl' (s : Ty + En) : srt_eqb Ty_eq_dec En_eq_dec s s = true.
  Proof.
    destruct s as [a|a]; cbn; [destruct (Ty_eq_dec a a)|destruct (En_eq_dec a a)];
      [reflexivity|contradiction|reflexivity|contradiction].
  Qed.

  Lemma look_YI (h : head Ty Sym Fk Att Gen Sk Obj) :
    (forall o ty, h <> h_obj o ty) ->
    SLk h (kb_syms thY) = SLk h (kb_syms thI).
  Proof.
    intro Hn. exact (look_declare Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_collage I) js h Hn).
  Qed.

  Lemma walk (l : term V Ty Sym Fk Att Gen Sk Obj) :
    forall en, KS (kb_syms thY) c l = Some (inr en) ->
      KS (kb_syms thI) c l = Some (inr en) /\
      exists y rep,
        dm_interp (sat_fk Fk_eq_dec T) (sat_gen Fk_eq_dec Gen_eq_dec T) SKV AT E l
          = Some (inl y) /\
        In (y, (en, rep)) (sat_rows T) /\ PV [] rep (tm_subst sg l).
  Proof.
    induction l as [x|f args|a u IHa|k u IH|g|s|o ty]; intros en H.
    - (* variable *)
      cbn in H. destruct (Hc x _ H) as (e & n & He & HE & Hrow).
      injection He as <-.
      split; [exact H|].
      exists n, (sg x). split; [cbn; rewrite HE; reflexivity|]. split; [exact Hrow|].
      cbn. eapply pv_refl.
      + intros x0 s0 [].
      + exact (proj1 (proj2 Hpres) n en (sg x) Hrow).
    - (* typeside symbol: result sort is a type *)
      exfalso. cbn [kb_sort] in H.
      destruct (SLk (h_sym f) (kb_syms thY)) as [[ss r]|] eqn:Hl; [|discriminate].
      match type of H with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
      injection H as Hr0; subst r.
      pose proof (look_in Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec _ _ _ Hl) as Hin.
      destruct (syms_res _ _ _ _ Hin) as [ty Hty]. discriminate Hty.
    - exfalso. cbn [kb_sort] in H.
      destruct (SLk (h_att a) (kb_syms thY)) as [[ss r]|] eqn:Hl; [|discriminate].
      destruct ss as [|s0 [|s1 ss]]; try discriminate.
      destruct (KS (kb_syms thY) c u) as [s'|]; [|discriminate].
      destruct (srt_eqb Ty_eq_dec En_eq_dec s0 s'); [|discriminate].
      injection H as Hr0; subst r.
      pose proof (look_in Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec _ _ _ Hl) as Hin.
      destruct (syms_res _ _ _ _ Hin) as [ty Hty]. discriminate Hty.
    - (* foreign key *)
      cbn [kb_sort] in H.
      destruct (SLk (h_fk k) (kb_syms thY)) as [[ss r]|] eqn:Hl; [|discriminate].
      destruct ss as [|s0 [|s1 ss]]; try discriminate.
      destruct (KS (kb_syms thY) c u) as [s'|] eqn:Hu; [|discriminate].
      destruct (srt_eqb Ty_eq_dec En_eq_dec s0 s') eqn:Hq; [|discriminate].
      injection H as Hr0; subst r.
      apply srt_eqb_true' in Hq. subst s'.
      pose proof (look_in Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec _ _ _ Hl) as Hin.
      destruct (syms_fk _ _ _ _ Hin) as (e1 & e2 & -> & Hr).
      injection Hr as Hr1; subst e2.
      assert (Hl' : SLk (h_fk k) (kb_syms thI) = Some ([inr e1], inr en)).
      { rewrite <- look_YI; [exact Hl|]. intros o ty. discriminate. }
      destruct (IH e1 eq_refl) as (Hsu & y & rep & Hint & Hrow & Hpp).
      assert (Hfs : forall u0, SO [] u0 = Some (inr e1) ->
                SO [] (t_fk k u0) = Some (inr en)).
      { intros u0 H0. unfold sort_of. cbn [kb_sort]. rewrite Hl'.
        unfold sort_of in H0. rewrite H0. rewrite srt_eqb_refl'. reflexivity. }
      split.
      { cbn [kb_sort]. rewrite Hl', Hsu, srt_eqb_refl'. reflexivity. }
      pose proof (proj1 (proj2 Hpres) _ _ _ Hrow) as Hrs.
      destruct (proj1 (proj2 (proj2 (proj2 (proj2 Hpres))))
                  y e1 en rep k Hrow (Hfs _ Hrs)) as (z & r' & Hz & Hrow' & Hp').
      exists z, r'. split.
      { cbn [dm_interp]. rewrite Hint. rewrite Hz. reflexivity. }
      split; [exact Hrow'|].
      cbn [tm_subst].
      pose proof (provable_well_sorted_proof V Ty En Sym Fk Att Gen Sk Obj V_eq_dec
        Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        En_eq_dec thI [] _ _ Hpp)
        as (_ & s0 & Hs1 & Hs2).
      assert (s0 = inr e1) by (unfold pres_en_term in Hrs; unfold sort_of in *;
        rewrite Hrs in Hs1; congruence).
      subst s0.
      eapply pv_trans; [apply pv_symm; exact Hp'|].
      eapply pv_fk; [exact Hpp| exact (Hfs _ Hs1) | exact (Hfs _ Hs2)].
    - (* generator *)
      cbn [kb_sort] in H.
      destruct (SLk (h_gen g) (kb_syms thY)) as [[ss r]|] eqn:Hl; [|discriminate].
      destruct ss; [|discriminate].
      injection H as Hr0; subst r.
      assert (Hl' : SLk (h_gen g) (kb_syms thI) = Some ([], inr en)).
      { rewrite <- look_YI; [exact Hl|]. intros o ty. discriminate. }
      split.
      { cbn [kb_sort]. rewrite Hl'. reflexivity. }
      assert (Hg : pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I en (t_gen g)).
      { unfold pres_en_term, sort_of. cbn [kb_sort]. rewrite Hl'. reflexivity. }
      destruct ((proj2 (proj2 (proj2 (proj2 (proj2 Hpres))))) g en Hg)
        as (x & r & Hx & Hrow & Hp).
      exists x, r. split.
      { cbn [dm_interp]. rewrite Hx. reflexivity. }
      split; [exact Hrow|].
      cbn [tm_subst]. apply pv_symm. exact Hp.
    - exfalso. cbn [kb_sort] in H.
      destruct (SLk (h_sk s) (kb_syms thY)) as [[ss r]|] eqn:Hl; [|discriminate].
      destruct ss; [|discriminate].
      injection H as Hr0; subst r.
      pose proof (look_in Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec _ _ _ Hl) as Hin.
      destruct (syms_res _ _ _ _ Hin) as [ty Hty]. discriminate Hty.
    - exfalso. cbn [kb_sort] in H.
      destruct (SLk (h_obj o ty) (kb_syms thY)) as [[ss r]|] eqn:Hl; [|discriminate].
      destruct ss; [|discriminate].
      injection H as Hr0; subst r.
      pose proof (look_in Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec _ _ _ Hl) as Hin.
      destruct (syms_res _ _ _ _ Hin) as [ty' Hty]. discriminate Hty.
  Qed.

  (* An equation of the instance's collage, in a declared context, with
     both sides of one entity sort, is read as one row on both sides. *)
  Lemma eq_read (l r : term V Ty Sym Fk Att Gen Sk Obj) (en : En) :
    In (c, l, r) (kb_eqs thI) ->
    ctx_declared thY c ->
    KS (kb_syms thY) c l = Some (inr en) ->
    KS (kb_syms thY) c r = Some (inr en) ->
    exists y,
      dm_interp (sat_fk Fk_eq_dec T) (sat_gen Fk_eq_dec Gen_eq_dec T) SKV AT E l
        = Some (inl y) /\
      dm_interp (sat_fk Fk_eq_dec T) (sat_gen Fk_eq_dec Gen_eq_dec T) SKV AT E r
        = Some (inl y).
  Proof.
    intros Hax Hd Hl Hr.
    destruct (walk l en Hl) as (Hsl & yl & repl & Hil & Hrl & Hpl).
    destruct (walk r en Hr) as (Hsr & yr & repr & Hir & Hrr & Hpr).
    assert (Hdi : ctx_declared thI c) by (intros x s0 Hx; exact (Hd x s0 Hx)).
    assert (Hp : PV c l r).
    { eapply pv_ax; [exact Hax|exact Hdi|exact Hsl|exact Hsr]. }
    assert (Hs : PV [] (tm_subst sg l) (tm_subst sg r)).
    { eapply pv_subst; [exact Hp|intros x s0 [] |].
      intros x s0 Hx. unfold sort_of in Hx. cbn [kb_sort] in Hx.
      destruct (Hc x _ Hx) as (e & n & -> & _ & Hrow).
      exact (proj1 (proj2 Hpres) n e (sg x) Hrow). }
    assert (Hq : pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I repl repr).
    { eapply pv_trans; [exact Hpl|].
      eapply pv_trans; [exact Hs|]. apply pv_symm. exact Hpr. }
    pose proof ((proj1 (proj2 (proj2 (proj2 Hpres)))) yl yr en en repl repr
      Hrl Hrr Hq) as ->.
    exists yr. split; assumption.
  Qed.
End Walk.
