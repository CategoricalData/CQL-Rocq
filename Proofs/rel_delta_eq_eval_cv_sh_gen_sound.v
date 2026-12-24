(* Piece rdec_sh_gen_sound (piece rel-delta-eq-eval): model
   soundness for rsh_ev models. Copy of eval_coeval_id_presents_core.v
   (sound_of_model) with cip_eval replaced by rsh_ev, ims_same by
   rsh_same, and inl 0 by inr (t_var x) as the default value. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
From CqlCoq Require Spec.base_schema Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_decide_free Spec.base_decide_cong
  Spec.pi_inst Spec.eval_coeval_pres.
From CqlCoq Require Import Spec.base_inst_model_sound.
From CqlCoq Require Proofs.base_decide_sound Proofs.base_term.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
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

Section GenCore.

  Variables V Ty En Sym Fk Att G K Obj R En' Fk' Att' Sk' : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable G_eq_dec   : forall x y : G,   {x = y} + {x <> y}.
  Variable K_eq_dec   : forall x y : K,   {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Att'_eq_dec : forall x y : Att', {x = y} + {x <> y}.
  Variable Sk'_eq_dec : forall x y : Sk', {x = y} + {x <> y}.
  Variable th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att G K Obj.
  Variable SA : Spec.base_schema.schema V Ty En' Sym Fk' Att' Obj.
  Variable A : talg V Ty Sym Sk' Att' Obj.
  Variable ms : list (Obj * Ty).
  Variable car : En -> R -> Prop.
  Variable gv : G -> option R.
  Variable kv : K -> option (talg_term V Ty Sym Sk' Att' Obj).
  Variable fkf : Fk -> R -> option R.
  Variable attf : Att -> R -> option (talg_term V Ty Sym Sk' Att' Obj).

  Local Notation GD := G_eq_dec.
  Local Notation KD := K_eq_dec.
  Local Notation tm := (term V Ty Sym Fk Att G K Obj).
  Local Notation val := (R + talg_term V Ty Sym Sk' Att' Obj)%type.
  Local Notation SO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec th).
  Local Notation PV := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec th).
  Local Notation EV := (rsh_ev gv kv fkf attf).
  Local Notation SAME := (rsh_same car
    (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
       Sym_eq_dec Att'_eq_dec Sk'_eq_dec Obj_eq_dec SA A ms)
    (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
       Ty_eq_dec Sym_eq_dec Att'_eq_dec Sk'_eq_dec Obj_eq_dec SA A ms)).
  Local Notation HOLDS := (rsh_holds EV SAME).
  Local Notation VS := (rsh_vs SO (fun x => t_var x) SAME).
  Local Notation TTH := (ims_talg_theory SA A ms).
  Local Notation TPV := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att'_eq_dec Sk'_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec TTH).
  Local Notation TPA := (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec
    Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att'_eq_dec Sk'_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec TTH).

  (* ---------------------------------------------------------------- *)
  (* ims_same is a partial equivalence.                               *)
  (* ---------------------------------------------------------------- *)

  Lemma same_sym : forall s (v v' : val), SAME s v v' -> SAME s v' v.
  Proof.
    intros [ty|en] [x|u] [y|w]; cbn; try tauto.
    - unfold ims_talg_provable. intros [H1 [H2 H3]].
      split; [exact H2|]. split; [exact H1|].
      apply Spec.base_decide_sound.pv_symm. exact H3.
    - intros [H1 H2]. subst y. split; [exact H1|reflexivity].
  Qed.

  Lemma same_trans : forall s (v v' v'' : val),
    SAME s v v' -> SAME s v' v'' -> SAME s v v''.
  Proof.
    intros [ty|en] [x|u] [y|w] [z|w']; cbn; try tauto.
    - unfold ims_talg_provable. intros [H1 [H2 H3]] [H4 [H5 H6]].
      split; [exact H1|]. split; [exact H5|].
      eapply Spec.base_decide_sound.pv_trans; [exact H3|exact H6].
    - intros [H1 H2] [H3 H4]. subst. split; [exact H1|reflexivity].
  Qed.

  Lemma same_r : forall s (v v' : val), SAME s v v' -> SAME s v' v'.
  Proof.
    intros s v v' H. eapply same_trans; [apply same_sym; exact H|exact H].
  Qed.

  Lemma same_l : forall s (v v' : val), SAME s v v' -> SAME s v v.
  Proof.
    intros s v v' H. eapply same_trans; [exact H|apply same_sym; exact H].
  Qed.

  Lemma vs_sym : forall c rho rho', VS c rho rho' -> VS c rho' rho.
  Proof.
    unfold rsh_vs. intros c rho rho' H x s Hs. apply same_sym. exact (H x s Hs).
  Qed.

  Lemma vs_r : forall c rho rho', VS c rho rho' -> VS c rho' rho'.
  Proof.
    unfold rsh_vs. intros c rho rho' H x s Hs. eapply same_r. exact (H x s Hs).
  Qed.

  Lemma vs_l : forall c rho rho', VS c rho rho' -> VS c rho rho.
  Proof.
    unfold rsh_vs. intros c rho rho' H x s Hs. eapply same_l. exact (H x s Hs).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Evaluation of argument lists.                                    *)
  (* ---------------------------------------------------------------- *)

  Fixpoint ev_list (rho : V -> val) (ts : list tm)
      : option (list (talg_term V Ty Sym Sk' Att' Obj)) :=
    match ts with
    | [] => Some []
    | u :: us =>
        match EV rho u with
        | Some (inr w) =>
            match ev_list rho us with
            | Some ws => Some (w :: ws)
            | None => None
            end
        | _ => None
        end
    end.

  Lemma ev_sym : forall rho f (args : list tm),
    EV rho (t_sym f args) =
    match ev_list rho args with
    | Some ws => Some (inr (t_sym f ws))
    | None => None
    end.
  Proof.
    intros rho f args. cbn [rsh_ev].
    match goal with |- match ?a with _ => _ end = match ?b with _ => _ end =>
      assert (Hab : a = b); [|rewrite Hab; reflexivity] end.
    induction args as [|u us IH]; [reflexivity|].
    cbn [ev_list]. rewrite <- IH. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Substitution.                                                    *)
  (* ---------------------------------------------------------------- *)

  Lemma tm_subst_sym' : forall (sigma : V -> tm) f (args : list tm),
    Spec.base_decide_sound.tm_subst sigma (t_sym f args)
    = t_sym f (map (Spec.base_decide_sound.tm_subst sigma) args).
  Proof.
    intros sigma f args. cbn [Spec.base_decide_sound.tm_subst]. f_equal.
    all: induction args as [|u us IH]; [reflexivity|]; cbn; f_equal; exact IH.
  Qed.

  (* The sort of t_sym f args unfolded: its arguments all have sorts. *)
  Lemma so_sym_args : forall c f (args : list tm),
    SO c (t_sym f args) <> None -> forall u, In u args -> SO c u <> None.
  Proof.
    intros c f args H. unfold Spec.base_decide_sound.sort_of in *.
    cbn [Spec.base_decide_cong.kb_sort] in H.
    match type of H with match ?e with Some _ => _ | None => _ end <> None =>
      destruct e as [[ss r]|]; [|congruence] end.
    match type of H with (if ?b then _ else _) <> None =>
      destruct b eqn:Eb; [|congruence] end.
    clear H. revert ss Eb. induction args as [|a args IH]; intros ss Eb u Hu;
      [destruct Hu|].
    destruct ss as [|s0 ss]; [discriminate|].
    match type of Eb with match ?e with Some _ => _ | None => _ end = true =>
      destruct e as [s'|] eqn:Ea; [|discriminate] end.
    apply Bool.andb_true_iff in Eb as [_ Eb].
    destruct Hu as [<-|Hu].
    - rewrite Ea. discriminate.
    - exact (IH ss Eb u Hu).
  Qed.

  Lemma so_un_arg : forall c (t : tm),
    (forall a u, t = t_att a u -> SO c t <> None -> SO c u <> None) /\
    (forall k u, t = t_fk k u -> SO c t <> None -> SO c u <> None).
  Proof.
    intros c t. split; intros a u -> H; unfold Spec.base_decide_sound.sort_of in *;
      cbn [Spec.base_decide_cong.kb_sort] in H;
      match type of H with match ?e with _ => _ end <> None =>
        destruct e as [[[|s0 [|s1 ss]] r]|]; try congruence end;
      match type of H with match ?e with Some _ => _ | None => _ end <> None =>
        destruct e; congruence end.
  Qed.

  Lemma ev_subst : forall (sigma : V -> tm) theta rho rho1,
    (forall x s, SO theta (t_var x) = Some s ->
       EV rho (sigma x) = Some (rho1 x)) ->
    forall t : tm, SO theta t <> None ->
    EV rho (Spec.base_decide_sound.tm_subst sigma t) = EV rho1 t.
  Proof.
    intros sigma theta rho rho1 Hx.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G K Obj
      (fun t => SO theta t <> None ->
         EV rho (Spec.base_decide_sound.tm_subst sigma t) = EV rho1 t)
      _ _ _ _ _ _ _).
    - intros x H. destruct (SO theta (t_var x)) as [s|] eqn:E; [|congruence].
      cbn [Spec.base_decide_sound.tm_subst]. rewrite (Hx x s E). reflexivity.
    - intros f args HF H. rewrite tm_subst_sym', !ev_sym.
      pose proof (so_sym_args theta f args H) as Ha.
      assert (E : ev_list rho (map (Spec.base_decide_sound.tm_subst sigma) args)
                  = ev_list rho1 args).
      { clear H. induction args as [|u us IH]; [reflexivity|].
        inversion HF as [|u0 us0 Hu Hus]; subst.
        cbn [map ev_list]. rewrite (Hu (Ha u (or_introl eq_refl))).
        rewrite IH; [reflexivity|exact Hus|].
        intros w Hw. exact (Ha w (or_intror Hw)). }
      rewrite E. reflexivity.
    - intros a u IH H. cbn [Spec.base_decide_sound.tm_subst rsh_ev].
      rewrite IH; [reflexivity|].
      exact (proj1 (so_un_arg theta (t_att a u)) a u eq_refl H).
    - intros k u IH H. cbn [Spec.base_decide_sound.tm_subst rsh_ev].
      rewrite IH; [reflexivity|].
      exact (proj2 (so_un_arg theta (t_fk k u)) k u eq_refl H).
    - intros g _. reflexivity.
    - intros s _. reflexivity.
    - intros o ty _. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Soundness from the model property.                               *)
  (* ---------------------------------------------------------------- *)

  Local Notation CD := (Spec.base_decide_sound.ctx_declared th).

  Lemma pv_ws : forall c (t t' : tm), PV c t t' ->
    CD c /\ exists s, SO c t = Some s /\ SO c t' = Some s.
  Proof.
    intros c t t' H.
    exact (Proofs.base_decide_sound.provable_well_sorted_proof _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD
      Obj_eq_dec En_eq_dec th c t t' H).
  Qed.

  Definition model_part1 : Prop :=
    forall c (t : tm) s rho rho', CD c -> SO c t = Some s -> VS c rho rho' ->
      HOLDS s rho rho' t t.

  Definition model_part2 : Prop :=
    forall c (l r : tm) s rho rho',
      In (c, l, r) (Spec.base_decide_free.kb_eqs th) -> CD c ->
      SO c l = Some s -> SO c r = Some s -> VS c rho rho' ->
      HOLDS s rho rho' l r.

  Lemma talg_ctx_nil : Spec.base_decide_sound.ctx_declared TTH [].
  Proof. intros x s H. destruct H. Qed.

  Lemma sound_of_model : model_part1 -> model_part2 ->
    forall c (l r : tm), PV c l r ->
    forall s rho rho', SO c l = Some s -> VS c rho rho' -> HOLDS s rho rho' l r.
  Proof.
    intros P1 P2.
    apply (Proofs.base_decide_sound.pv_mut _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD
      Obj_eq_dec En_eq_dec th
      (fun c l r _ => forall s rho rho', SO c l = Some s -> VS c rho rho' ->
         HOLDS s rho rho' l r)
      (fun c ts us _ => forall rho rho', VS c rho rho' ->
         forall ws ws', ev_list rho ts = Some ws -> ev_list rho' us = Some ws' ->
         TPA [] ws ws')).
    - (* refl *)
      intros c t s0 c0 e s rho rho' Hs' Hv. rewrite e in Hs'. injection Hs' as <-.
      exact (P1 c t s0 rho rho' c0 e Hv).
    - (* symm *)
      intros c t t' p IHprovable s rho rho' Hs Hv.
      destruct (pv_ws c t t' p) as [_ [s1 [H1 H2]]].
      rewrite H2 in Hs. injection Hs as <-.
      destruct (IHprovable s1 rho' rho H1 (vs_sym c rho rho' Hv))
        as [v [v' [E1 [E2 S]]]].
      exists v', v. split; [exact E2|]. split; [exact E1|]. apply same_sym. exact S.
    - (* trans *)
      intros c t t' t'' p IHprovable1 p2 IHprovable2 s rho rho' Hs Hv.
      destruct (pv_ws c t t' p) as [_ [s1 [H1 H2]]].
      rewrite H1 in Hs. injection Hs as <-.
      destruct (IHprovable1 s1 rho rho' H1 Hv) as [v1 [v2 [E1 [E2 S12]]]].
      destruct (IHprovable2 s1 rho' rho' H2 (vs_r c rho rho' Hv))
        as [v2' [v3 [E2' [E3 S23]]]].
      rewrite E2 in E2'. injection E2' as <-.
      exists v1, v3. split; [exact E1|]. split; [exact E3|].
      eapply same_trans; [exact S12|exact S23].
    - (* ax *)
      intros c l r s i c0 e e0 s0 rho rho' Hs Hv. rewrite e in Hs. injection Hs as <-.
      exact (P2 c l r s rho rho' i c0 e e0 Hv).
    - (* sym *)
      intros c f ts us s c0 pa IHprovable e e0 s0 rho rho' Hs Hv. rewrite e in Hs. injection Hs as <-.
      destruct (P1 c _ s rho rho c0 e (vs_l c rho rho' Hv)) as [v [v1 [E1 [E1' S1]]]].
      destruct (P1 c _ s rho' rho' c0 e0 (vs_r c rho rho' Hv)) as [w [w1 [E2 [E2' S2]]]].
      exists v, w. split; [exact E1|]. split; [exact E2|].
      rewrite ev_sym in E1, E2.
      destruct (ev_list rho ts) as [xs|] eqn:Ex; [|discriminate].
      destruct (ev_list rho' us) as [ys|] eqn:Ey; [|discriminate].
      injection E1 as <-. injection E2 as <-.
      rewrite ev_sym, Ex in E1'. injection E1' as <-.
      rewrite ev_sym, Ey in E2'. injection E2' as <-.
      pose proof (IHprovable rho rho' Hv xs ys Ex Ey) as Hxy.
      destruct s as [ty|en]; [|destruct S1].
      cbn in S1, S2 |- *. destruct S1 as [S1 _]. destruct S2 as [S2 _].
      split; [exact S1|]. split; [exact S2|].
      unfold ims_talg_provable. unfold ims_talg_sort in S1, S2.
      eapply Spec.base_decide_sound.pv_sym;
        [exact talg_ctx_nil|exact Hxy|exact S1|exact S2].
    - (* att *)
      intros c a u u' s H IHprovable e e0 s0 rho rho' Hs Hv. rewrite e in Hs. injection Hs as <-.
      destruct (pv_ws c u u' H) as [Hd [s1 [H1 H2]]].
      destruct (IHprovable s1 rho rho' H1 Hv) as [vu [vu' [Eu [Eu' Su]]]].
      destruct (P1 c _ s rho rho Hd e (vs_l c rho rho' Hv)) as [v [v1 [E1 [E1' S1]]]].
      destruct (P1 c _ s rho' rho' Hd e0 (vs_r c rho rho' Hv)) as [w [w1 [E2 [E2' S2]]]].
      rewrite E1 in E1'. injection E1' as <-.
      exists v, w. split; [exact E1|]. split; [exact E2|].
      cbn [rsh_ev] in E1, E2. rewrite Eu in E1. rewrite Eu' in E2.
      destruct vu as [x|?]; [|discriminate]. destruct vu' as [y|?]; [|discriminate].
      destruct s1 as [ty|en]; [destruct Su|]. destruct Su as [_ <-].
      rewrite E1 in E2. injection E2 as <-. exact S1.
    - (* fk *)
      intros c a u u' s H IHprovable e e0 s0 rho rho' Hs Hv. rewrite e in Hs. injection Hs as <-.
      destruct (pv_ws c u u' H) as [Hd [s1 [H1 H2]]].
      destruct (IHprovable s1 rho rho' H1 Hv) as [vu [vu' [Eu [Eu' Su]]]].
      destruct (P1 c _ s rho rho Hd e (vs_l c rho rho' Hv)) as [v [v1 [E1 [E1' S1]]]].
      destruct (P1 c _ s rho' rho' Hd e0 (vs_r c rho rho' Hv)) as [w [w1 [E2 [E2' S2]]]].
      rewrite E1 in E1'. injection E1' as <-.
      exists v, w. split; [exact E1|]. split; [exact E2|].
      cbn [rsh_ev] in E1, E2. rewrite Eu in E1. rewrite Eu' in E2.
      destruct vu as [x|?]; [|discriminate]. destruct vu' as [y|?]; [|discriminate].
      destruct s1 as [ty|en]; [destruct Su|]. destruct Su as [_ <-].
      rewrite E1 in E2. injection E2 as <-. exact S1.
    - (* subst *)
      intros gamma theta t t' sigma H IHprovable c0 c s rho rho' Hs Hv.
      pose (rho1 := fun x => match EV rho (sigma x) with Some v => v | None => inr (t_var x) end).
      pose (rho1' := fun x => match EV rho' (sigma x) with Some v => v | None => inr (t_var x) end).
      assert (Hx : forall x sx, SO theta (t_var x) = Some sx ->
                EV rho (sigma x) = Some (rho1 x) /\ EV rho' (sigma x) = Some (rho1' x)
                /\ SAME sx (rho1 x) (rho1' x)).
      { intros x sx Hx. pose proof (c x sx Hx) as Hg.
        destruct (P1 gamma (sigma x) sx rho rho' c0 Hg Hv) as [v [v' [E1 [E2 S]]]].
        unfold rho1, rho1'. rewrite E1, E2. auto. }
      destruct (pv_ws theta t t' H) as [_ [s1 [Ht Ht']]].
      pose proof (Proofs.base_decide_sound.sort_subst _ _ _ _ _ _ _ _ _
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD
        Obj_eq_dec En_eq_dec th gamma theta sigma c t) as Hst.
      rewrite Ht in Hst. rewrite (Hst ltac:(discriminate)) in Hs. injection Hs as <-.
      assert (Hv1 : VS theta rho1 rho1').
      { unfold rsh_vs. intros x sx Hsx. exact (proj2 (proj2 (Hx x sx Hsx))). }
      destruct (IHprovable s1 rho1 rho1' Ht Hv1) as [v [v' [E1 [E2 S]]]].
      exists v, v'.
      rewrite (ev_subst sigma theta rho rho1 (fun x sx H => proj1 (Hx x sx H)) t
                 ltac:(rewrite Ht; discriminate)).
      rewrite (ev_subst sigma theta rho' rho1' (fun x sx H => proj1 (proj2 (Hx x sx H))) t'
                 ltac:(rewrite Ht'; discriminate)).
      auto.
    - (* nil *)
      intros c rho rho' Hv ws ws' E1 E2. cbn in E1, E2.
      injection E1 as <-. injection E2 as <-. apply Spec.base_decide_sound.pa_nil.
    - (* cons *)
      intros c t u ts us p IHprovable pa IHprovable0 rho rho' Hv ws ws' E1 E2. cbn [ev_list] in E1, E2.
      destruct (EV rho t) as [[?|w]|] eqn:Et; try discriminate.
      destruct (ev_list rho ts) as [xs|] eqn:Ets; try discriminate.
      destruct (EV rho' u) as [[?|w']|] eqn:Eu; try discriminate.
      destruct (ev_list rho' us) as [ys|] eqn:Eus; try discriminate.
      injection E1 as <-. injection E2 as <-.
      destruct (pv_ws c t u p) as [_ [s1 [H1 _]]].
      destruct (IHprovable s1 rho rho' H1 Hv) as [v [v' [Et' [Eu' S]]]].
      rewrite Et in Et'. injection Et' as <-. rewrite Eu in Eu'. injection Eu' as <-.
      destruct s1 as [ty|en]; [|destruct S]. destruct S as [_ [_ Hp]].
      apply Spec.base_decide_sound.pa_cons; [exact Hp|].
      exact (IHprovable0 rho rho' Hv xs ys Ets Eus).
  Qed.

End GenCore.

Theorem rdec_sh_gen_sound_proof :
  Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_gen_sound.
Proof.
  intros V Ty En Sym Fk Att G K Obj R En' Fk' Att' Sk' V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec
    Att'_eq_dec Sk'_eq_dec th SA A ms car gv kv fkf attf SO PV CD EV SAME
    HOLDS VS P1 P2.
  exact (sound_of_model V Ty En Sym Fk Att G K Obj R En' Fk' Att' Sk'
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec
    Obj_eq_dec En_eq_dec Att'_eq_dec Sk'_eq_dec th SA A ms car gv kv fkf attf
    P1 P2).
Qed.

Print Assumptions rdec_sh_gen_sound_proof.

