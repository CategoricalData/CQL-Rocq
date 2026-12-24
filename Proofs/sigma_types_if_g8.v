(* Piece sigma-types-iff, gap G8 of Proofs/sigma_types_if.v (gap_full):
   when M is cartesian, every closed type-sorted term u of the collage of
   Sigma_M I's presentation J is provably equal (vals_eq) to the
   translation of a closed I-term of the same type.
   Induction on u (claimC, Section Full), adapted from claim of
   Proofs/sigma_pointwise_types_onto.v, with no lit_ok side conditions
   (vals_sort / vals_eq declare any external value):
   - function symbols: argument by argument, the typeside is shared;
   - attributes a(w): w is entity-sorted, so (decomp) it is literally a
     foreign-key path q(v) of M's target with one generator g of J put
     for v; g is a generator of I of an entity e with M e = t0. The
     target observable a(q(v)) on t0 is, by the onto clause of
     map_cartesian_at M e, provably equal to the translation u1' of a
     source observable t1 on e. Then a(w) = a(q)[g] = u1'[g] in J
     (LIFTall of Proofs/sigma_pointwise_types_pa.v, then pv_subst), and
     u1'[g] = tr(t1[g]) (TRSc there);
   - labelled nulls: J has the labelled nulls of I;
   - external values: translate to themselves.
   No entity-sorted onto (and so no is_dopf) is needed: entity-sorted
   closed J-terms are paths on generators.
   No Admitted, no axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise Spec.base_instance_check Spec.base_typeside_check
  Spec.base_talg Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.map_trans_respects_tables Proofs.map_trans_respects_core Proofs.sigma_pres
  Proofs.base_decide_sound Proofs.sigma_pw_trans_sort Proofs.sigma_pointwise_types_lpa
  Proofs.sigma_types_if_g7.
From CqlCoq Require Proofs.sigma_pointwise_types_onto Proofs.sigma_pointwise_types_pa
  Proofs.sigma_pw_onto Proofs.sigma_pw_reflect_pl Proofs.sigma_types_if.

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

Ltac incl_tac := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; rewrite ?in_app_iff in *; tauto.

Section Full.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,    {x = y} + {x <> y}}.
  Context {E1d  : forall x y : En1,  {x = y} + {x <> y}}.
  Context {F1d  : forall x y : Fk1,  {x = y} + {x <> y}}.
  Context {A1d  : forall x y : Att1, {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,   {x = y} + {x <> y}}.
  Context {Syd  : forall x y : Sym,  {x = y} + {x <> y}}.
  Context {E2d  : forall x y : En2,  {x = y} + {x <> y}}.
  Context {F2d  : forall x y : Fk2,  {x = y} + {x <> y}}.
  Context {A2d  : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gd   : forall x y : Gen,  {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,   {x = y} + {x <> y}}.
  Context {Od   : forall x y : Obj,  {x = y} + {x <> y}}.

  Local Abbreviation E0 := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Syd F1d A1d Gd Skd Od E1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Syd F2d A2d Gd Skd Od E2d).
  Local Abbreviation kss2 := (kb_sort Vd Tyd Syd F2d A2d E0 E0 Od E2d).
  Local Abbreviation PV2 := (provable Vd Tyd Syd F2d A2d Gd Skd Od E2d).
  Local Abbreviation PA2 := (provable_args Vd Tyd Syd F2d A2d Gd Skd Od E2d).

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable fk_var : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.

  Local Abbreviation tr := (map_trans_term Vd F1d A1d M).
  Local Notation TH1 L := (with_lits (col_to_kb (inst_collage I)) L).
  Local Notation TH2 L := (with_lits (col_to_kb (inst_collage J)) L).

  Variable Hts : sch_ts (map_src M) = sch_ts (map_dst M).
  Variable Hsch : inst_sch I = map_src M.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hsk : inst_sks J = inst_sks I.
  Variable Hg : Forall2
       (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img E1d M (snd p) = Some (snd p'))
       (inst_gens I) (inst_gens J).
  Variable HGE : forall g en, In (g, en) (inst_gens I) -> In en (sch_ens (map_src M)).
  Variable Hwf : map_wf java_tys obj_test fk_var M.
  Variable HC : map_cartesian Vd Tyd Syd E1d F1d A1d E2d F2d A2d Od M.

  Lemma sigIJ : sig_syms (col_sig (inst_collage I)) = sig_syms (col_sig (inst_collage J)).
  Proof.
    change (sig_syms (ts_sig (sch_ts (inst_sch I))) = sig_syms (ts_sig (sch_ts (inst_sch J)))).
    rewrite Hsch, HJ, Hts. reflexivity.
  Qed.

  (* A closed entity-sorted term of J is a path of M's target on one
     generator of J, which is a generator of I. *)
  Lemma decomp : forall (w : tm2) t,
    ks2 (kb_syms (col_to_kb (inst_collage J))) [] w = Some (inr t) ->
    exists g e t0 (q : stm2),
      assoc_lookup Gd g (inst_gens I) = Some e /\
      map_en_img E1d M e = Some t0 /\
      assoc_lookup Gd g (inst_gens J) = Some t0 /\
      kss2 (kb_syms (sch_theory (map_dst M))) [(fk_var, inr t0)] q = Some (inr t) /\
      w = tm_subst (fun _ => t_gen g) (col_sch_lift (Gen := Gen) (Sk := Sk) q).
  Proof.
    refine (term_induction_proof V Ty Sym Fk2 Att2 Gen Sk Obj
      (fun w => forall t, ks2 (kb_syms (col_to_kb (inst_collage J))) [] w = Some (inr t) ->
        exists g e t0 (q : stm2),
          assoc_lookup Gd g (inst_gens I) = Some e /\
          map_en_img E1d M e = Some t0 /\
          assoc_lookup Gd g (inst_gens J) = Some t0 /\
          kss2 (kb_syms (sch_theory (map_dst M))) [(fk_var, inr t0)] q = Some (inr t) /\
          w = tm_subst (fun _ => t_gen g) (col_sch_lift (Gen := Gen) (Sk := Sk) q))
      _ _ _ _ _ _ _).
    - intros x t H. cbn in H. discriminate.
    - intros f args _ t H. exfalso.
      destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 _]].
      rewrite lk_symI in H1.
      destruct (assoc_lookup Syd f (sig_syms (col_sig (inst_collage J)))) as [[d c]|];
        congruence.
    - intros a arg _ t H. exfalso.
      destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [H1 _]].
      rewrite lk_attI in H1.
      destruct (assoc_lookup A2d a (col_atts (inst_collage J))) as [[x y]|]; congruence.
    - intros k arg IH t H.
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 H2]].
      rewrite ks_fk in H1.
      destruct (assoc_lookup F2d k (col_fks (inst_collage J))) as [[a b]|] eqn:E;
        [|discriminate].
      injection H1 as E1 E2. subst s0 b.
      destruct (IH a H2) as [g [e [t0 [q [A1 [A2 [A3 [A4 A5]]]]]]]].
      exists g, e, t0, (t_fk k q).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split.
      + apply ksort_fk_intro with (s0 := inr a); [|exact A4].
        unfold sch_theory. rewrite ks_fk.
        change (col_fks (sch_collage (Gen := Empty_set) (Sk := Empty_set) (map_dst M)))
          with (sch_fks (map_dst M)).
        rewrite <- HJ. change (sch_fks (inst_sch J)) with (col_fks (inst_collage J)).
        rewrite E. reflexivity.
      + rewrite A5. reflexivity.
    - intros g t H. cbn [kb_sort] in H. rewrite ks_gen in H.
      destruct (assoc_lookup Gd g (col_gens (inst_collage J))) as [t0|] eqn:E;
        cbn in H; [|discriminate].
      injection H as <-.
      change (col_gens (inst_collage J)) with ([] ++ inst_gens J) in E.
      cbn [app] in E.
      destruct (Proofs.sigma_pw_onto.lk_gen_back Gd (map_en_img E1d M) _ _ Hg g t0 E)
        as [e [B1 B2]].
      exists g, e, t0, (t_var fk_var).
      split; [exact B1|]. split; [exact B2|]. split; [exact E|]. split.
      + cbn [kb_sort ctx_lookup]. destruct (Vd fk_var fk_var) as [_|n];
          [reflexivity | exfalso; exact (n eq_refl)].
      + reflexivity.
    - intros sk t H. exfalso. cbn [kb_sort] in H. rewrite ks_sk in H.
      destruct (assoc_lookup Skd sk (col_sks (inst_collage J))); cbn in H; congruence.
    - intros o ty t H. exfalso. apply ksort_obj_inv in H. apply lk_obj_out in H.
      destruct H as [E _]. congruence.
  Qed.

  (* Attribute images keep a constant substitution (from map_wf). *)
  Lemma HA_wf : forall a img, map_att_img A1d M a = Some img ->
    forall (R : tm2) sg,
    tm_subst sg (term_subst1 Vd (ai_var img) R (sch_term_lift (ai_term img)))
    = term_subst1 Vd (ai_var img) (tm_subst sg R) (sch_term_lift (ai_term img)).
  Proof.
    intros a img Ea R sg.
    pose proof Hwf as W. destruct W as [_ [_ [_ [_ [_ [W6 _]]]]]].
    assert (Hin : In (a, img) (map_atts M))
      by (apply maps_to_in; apply (lk_some A1d); exact Ea).
    destruct (W6 a img Hin) as [en' [ty' [_ [_ H3]]]].
    exact (Proofs.sigma_pointwise_types_pa.subst_comm_lift Vd obj_test _ sg _ _ R _ _ H3).
  Qed.

  Definition CLAIMC (w : tm2) : Prop :=
    forall L2 tau,
    ks2 (kb_syms (TH2 L2)) [] w = Some (inl tau) ->
    exists (u : tm1) (u' : tm2) L1 L3,
      ks1 (kb_syms (TH1 L1)) [] u = Some (inl tau) /\
      tr u = tr_ok u' /\ PV2 (TH2 (L2 ++ L3)) [] w u'.

  Lemma claimC : forall w, CLAIMC w.
  Proof.
    refine (term_induction_proof V Ty Sym Fk2 Att2 Gen Sk Obj CLAIMC _ _ _ _ _ _ _);
      unfold CLAIMC; cbv beta.
    - (* var *) intros x L2 tau H. cbn in H. discriminate.
    - (* sym *) intros f args HF L2 tau H.
      destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [Hl HA]].
      rewrite lkX in Hl by discriminate. rewrite lk_symI in Hl.
      destruct (assoc_lookup Syd f (sig_syms (col_sig (inst_collage J)))) as [[dd cod]|] eqn:Ea;
        [|discriminate].
      injection Hl as Ess Ecod. subst ss cod.
      assert (Hargs : forall (tys : list Ty) args0, incl args0 args ->
        Forall2 (fun a x => ks2 (kb_syms (TH2 L2)) [] a = Some x)
          args0 (map inl tys) ->
        exists (us : list tm1) (us' : list tm2) L1 L3,
          Forall2 (fun a x => ks1 (kb_syms (TH1 L1)) [] a = Some x)
            us (map inl tys) /\
          Proofs.sigma_pointwise_types_onto.trlO (Vd:=Vd) (Fk1d:=F1d) (Att1d:=A1d) M us
            = inl us' /\
          PA2 (TH2 (L2 ++ L3)) [] args0 us').
      { clear H HA Ea.
        induction tys as [|ty tys IH]; intros args0 Hi HA0; cbn [map] in HA0 |- *.
        - inversion HA0; subst.
          exists [], [], [], []. split; [constructor|].
          split; [reflexivity|]. apply pa_nil.
        - inversion HA0 as [|a x args1 ss1 Ha HA1]; subst.
          rewrite Forall_forall in HF.
          destruct (HF a (Hi a (or_introl eq_refl)) L2 ty Ha)
            as [ua [ua' [La1 [La3 [Ka [Ta Pa]]]]]].
          destruct (IH args1 (fun y Hy => Hi y (or_intror Hy)) HA1)
            as [us [us' [Lb1 [Lb3 [Kb [Tb Pb]]]]]].
          exists (ua :: us), (ua' :: us'), (La1 ++ Lb1), (La3 ++ Lb3).
          split.
          + constructor.
            * refine (Proofs.sigma_pw_reflect_pl.ksL_mono _ La1 (La1 ++ Lb1) _ _ _ _ Ka).
              incl_tac.
            * eapply Forall2_impl; [|exact Kb]. intros a0 x0 K0.
              refine (Proofs.sigma_pw_reflect_pl.ksL_mono _ Lb1 (La1 ++ Lb1) _ _ _ _ K0).
              incl_tac.
          + split; [cbn [Proofs.sigma_pointwise_types_onto.trlO]; rewrite Ta, Tb; reflexivity|].
            apply pa_cons.
            * refine (Proofs.sigma_pw_reflect_pl.pvL_mono _ (L2 ++ La3) (L2 ++ (La3 ++ Lb3)) _ _ _ _ Pa).
              incl_tac.
            * refine (Proofs.sigma_pointwise_types_onto.pa_mono _ (L2 ++ Lb3) (L2 ++ (La3 ++ Lb3)) _ _ _ _ Pb).
              incl_tac. }
      destruct (Hargs dd args (incl_refl _) HA)
        as [us [us' [L1 [L3 [Kus [Tus Pus]]]]]].
      exists (t_sym f us), (t_sym f us'), L1, L3.
      split.
      + apply ksort_sym_intro with (ss := map inl dd); [|exact Kus].
        rewrite lkX by discriminate. rewrite lk_symI, sigIJ, Ea. reflexivity.
      + split; [rewrite Proofs.sigma_pointwise_types_onto.trS, Tus; reflexivity|].
        apply pv_sym with (s := inl tau).
        * intros ? ? Hx; destruct Hx.
        * exact Pus.
        * unfold sort_of.
          refine (Proofs.sigma_pw_reflect_pl.ksL_mono _ L2 (L2 ++ L3) _ _ _ _ H). incl_tac.
        * unfold sort_of. apply ksort_sym_intro with (ss := map inl dd).
          -- rewrite lkX by discriminate. rewrite lk_symI, Ea. reflexivity.
          -- apply (Proofs.sigma_pointwise_types_onto.pa_sorts _ _ _ _ Pus).
             eapply Forall2_impl; [|exact HA].
             intros a0 x0 K0.
             refine (Proofs.sigma_pw_reflect_pl.ksL_mono _ L2 (L2 ++ L3) _ _ _ _ K0). incl_tac.
    - (* att *) intros a arg _ L2 tau H.
      destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [Hl Harg]].
      rewrite lkX in Hl by discriminate. rewrite lk_attI in Hl.
      destruct (assoc_lookup A2d a (col_atts (inst_collage J))) as [[t ty]|] eqn:Ea;
        [|discriminate].
      injection Hl as Es0 Ety. subst s0 ty.
      assert (Hst : ks2 (kb_syms (col_to_kb (inst_collage J))) [] arg = Some (inr t))
        by exact (Proofs.sigma_pointwise_types_onto.strip_en _ L2 arg t Harg).
      destruct (decomp arg t Hst) as [g [e [t0 [q [HgI [Hei [HgJ [Hq Hw]]]]]]]].
      assert (Hens : In e (sch_ens (map_src M)))
        by exact (HGE g e (Proofs.sigma_pw_onto.lk_in_gen Gd _ _ _ HgI)).
      assert (Ea' : assoc_lookup A2d a (sch_atts (map_dst M)) = Some (t, tau)).
      { rewrite <- HJ. exact Ea. }
      (* the target observable a(q) on t0, and the onto clause at e *)
      destruct (HC e Hens t0 fk_var tau Hei) as [_ [_ Hon]].
      destruct (Hon (t_att a q)) as [t1 [u1' [Ht1 [Htr1 [l Hl]]]]].
      { unfold obs_sort, vals_sort, sort_of.
        apply (ks_wv_restrict _ [] _ _ _ _); [|intros p Hp; right; exact Hp].
        eapply ksort_mono; [exact (lv_syms (sch_col (map_dst M)) [])|].
        apply Proofs.sigma_pointwise_types_pa.ks_lits.
        apply ksort_att_intro with (s0 := inr t); [|exact Hq].
        unfold sch_col. rewrite lk_attI.
        change (col_atts (sch_collage (Gen := Empty_set) (Sk := Empty_set) (map_dst M)))
          with (sch_atts (map_dst M)).
        rewrite Ea'. reflexivity. }
      (* the I-term t1[g] *)
      assert (Hg1 : ks1 (kb_syms (col_to_kb (inst_collage I))) [] (t_gen g) = Some (inr e)).
      { cbn [kb_sort]. rewrite ks_gen.
        change (col_gens (inst_collage I)) with ([] ++ inst_gens I). cbn [app].
        rewrite HgI. reflexivity. }
      assert (Hg2 : ks2 (kb_syms (col_to_kb (inst_collage J))) [] (t_gen g) = Some (inr t0)).
      { cbn [kb_sort]. rewrite ks_gen.
        change (col_gens (inst_collage J)) with ([] ++ inst_gens J). cbn [app].
        rewrite HgJ. reflexivity. }
      assert (K1 : ks1 (kb_syms (TH1 (term_objs t1))) [(fk_var, inr e)]
                     (col_sch_lift (Gen := Gen) (Sk := Sk) t1) = Some (inl tau)).
      { apply (Proofs.sigma_pointwise_types_pa.SORTall (Gend := Gd) (Skd := Skd)
                 (map_src M) I Hsch (term_objs t1)).
        unfold obs_sort, vals_sort, sort_of in Ht1.
        eapply ksort_mono; [|exact Ht1].
        exact (vl_syms (sch_col (map_src M)) (term_objs t1) (term_objs t1) (incl_refl _)). }
      exists (tm_subst (fun _ => t_gen g) (sch_term_lift t1)),
             (tm_subst (fun _ => t_gen g) (col_sch_lift (Gen := Gen) (Sk := Sk) u1')),
             (term_objs t1), l.
      split.
      + rewrite Proofs.sigma_pointwise_types_onto.stl_eq.
        assert (Hm1 : ctx_morphism Vd Tyd Syd F1d A1d Gd Skd Od E1d
                        (TH1 (term_objs t1)) [] [(fk_var, inr e)]
                        (fun _ => t_gen g)).
        { intros x0 s3 Hx0. unfold sort_of in Hx0 |- *. cbn [kb_sort ctx_lookup] in Hx0.
          destruct (Vd x0 fk_var); [|discriminate].
          injection Hx0 as <-. exact (Proofs.sigma_pointwise_types_pa.ks_lits _ _ _ _ _ Hg1). }
        pose proof (sort_subst V Ty En1 Sym Fk1 Att1 Gen Sk Obj Vd Tyd Syd F1d A1d Gd Skd Od E1d
                      _ [] [(fk_var, inr e)] (fun _ => t_gen g) Hm1
                      (col_sch_lift (Gen := Gen) (Sk := Sk) t1)) as A.
        unfold sort_of in A. rewrite A; [exact K1 | rewrite K1; discriminate].
      + split.
        * exact (Proofs.sigma_pointwise_types_pa.TRSc Vd F1d A1d M HA_wf
                   (t_gen g) (t_gen g) eq_refl t1 u1' Htr1).
        * apply pv_symm.
          assert (P1 : PV2 (TH2 l) [(fk_var, inr t0)]
                         (col_sch_lift (Gen := Gen) (Sk := Sk) u1')
                         (col_sch_lift (Gen := Gen) (Sk := Sk) (t_att a q))).
          { apply (Proofs.sigma_pointwise_types_pa.LIFTall (Gend := Gd) (Skd := Skd)
                     (map_dst M) J HJ l).
            exact (pv_vl (sch_col (map_dst M)) l l (incl_refl l) _ _ _ Hl). }
          assert (Ew : t_att a arg = tm_subst (fun _ : V => t_gen g)
                         (col_sch_lift (Gen := Gen) (Sk := Sk) (t_att a q))).
          { rewrite Hw. reflexivity. }
          rewrite Ew.
          eapply pv_subst with (theta := [(fk_var, inr t0)]) (sigma := fun _ : V => t_gen g).
          -- refine (Proofs.sigma_pw_reflect_pl.pvL_mono _ l (L2 ++ l) _ _ _ _ P1). incl_tac.
          -- intros ? ? Hx; destruct Hx.
          -- intros x0 s3 Hx0. unfold sort_of in Hx0 |- *. cbn [kb_sort ctx_lookup] in Hx0.
             destruct (Vd x0 fk_var); [|discriminate].
             injection Hx0 as <-. exact (Proofs.sigma_pointwise_types_pa.ks_lits _ _ _ _ _ Hg2).
    - (* fk *) intros k arg _ L2 tau H. exfalso.
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 _]].
      rewrite lkX in H1 by discriminate. rewrite ks_fk in H1.
      destruct (assoc_lookup F2d k (col_fks (inst_collage J))) as [[a b]|];
        congruence.
    - (* gen *) intros g L2 tau H. exfalso. cbn [kb_sort] in H.
      rewrite lkX in H by discriminate. rewrite ks_gen in H.
      destruct (assoc_lookup Gd g (col_gens (inst_collage J))); cbn in H; congruence.
    - (* sk *) intros sk L2 tau H.
      pose proof H as H0. cbn [kb_sort] in H.
      rewrite lkX in H by discriminate. rewrite ks_sk in H.
      destruct (assoc_lookup Skd sk (col_sks (inst_collage J))) as [ty|] eqn:E;
        cbn in H; [|discriminate].
      injection H as <-.
      exists (t_sk sk), (t_sk sk), [], []. split.
      + cbn [kb_sort]. rewrite lkX by discriminate. rewrite ks_sk.
        change (col_sks (inst_collage J)) with ([] ++ inst_sks J) in E.
        change (col_sks (inst_collage I)) with ([] ++ inst_sks I).
        rewrite Hsk in E. rewrite E. reflexivity.
      + split; [reflexivity|].
        eapply pv_refl; [intros ? ? Hx; destruct Hx|].
        unfold sort_of. rewrite app_nil_r. exact H0.
    - (* obj *) intros o ty L2 tau H.
      pose proof H as H0.
      apply ksort_obj_inv in H. apply lkO_out in H. destruct H as [E _].
      injection E as E1. subst tau.
      exists (t_obj o ty), (t_obj o ty), [(o, ty)], []. split.
      + apply ksort_obj_intro. apply lkO_in. left. reflexivity.
      + split; [reflexivity|].
        eapply pv_refl; [intros ? ? Hx; destruct Hx|].
        unfold sort_of. rewrite app_nil_r. exact H0.
  Qed.
End Full.

(* ------------------------------------------------------------------ *)
(* G8.                                                                 *)
(* ------------------------------------------------------------------ *)
Lemma gap_full_proof : Proofs.sigma_types_if.gap_full.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Syd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv dI dJ M I fuelI fuelJ TI AI o Hset Hiwf Hsch Hrun HC.
  destruct Hset as (Hws1 & Hws2 & Hwf & Hre & Hts & _ & _).
  destruct Hrun as (_ & _ & Hsgt).
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
                = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres o)).
  { unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I) as [J|e];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (HJ & Hsk & Hg & Heqs).
  assert (HGE : forall g en, In (g, en) (inst_gens I) -> In en (sch_ens (map_src M))).
  { intros g en Hin. destruct Hiwf as (_ & _ & H3 & _ & _).
    rewrite <- Hsch. exact (H3 g en Hin). }
  unfold Proofs.sigma_types_if.gap_full_at. cbv zeta.
  intros u tau Hu.
  set (J := sgt_out_pres o) in *.
  assert (Hu2 : kb_sort Vd Tyd Syd F2d A2d Gd Skd Od E2d
                  (kb_syms (with_lits (col_to_kb (inst_collage J)) (term_objs u))) [] u
                = Some (inl tau)).
  { unfold vals_sort, sort_of in Hu. eapply ksort_mono; [|exact Hu].
    exact (vl_syms (inst_collage J) (term_objs u) (term_objs u) (incl_refl _)). }
  destruct (claimC (Vd := Vd) (E1d := E1d) (F1d := F1d) (A1d := A1d) (Tyd := Tyd)
              (Syd := Syd) (E2d := E2d) (F2d := F2d) (A2d := A2d) (Gd := Gd)
              (Skd := Skd) (Od := Od) java_tys obj_test fk_var M I J
              Hts Hsch HJ Hsk Hg HGE Hwf HC u (term_objs u) tau Hu2)
    as [t [u' [L1 [L3 [Kt [Tt Pt]]]]]].
  exists t, u'. split; [|split; [exact Tt|]].
  - unfold vals_sort, sort_of.
    apply (ks_wv_restrict _ L1 _ _ _ _); [|intros p Hp; right; exact Hp].
    eapply ksort_mono; [exact (lv_syms (inst_collage I) L1) | exact Kt].
  - exists (term_objs u ++ L3). apply pv_lv. apply pv_symm. exact Pt.
Qed.

Print Assumptions gap_full_proof.
