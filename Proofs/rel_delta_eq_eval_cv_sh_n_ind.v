(* rdec_sh_n_ind (piece rel-delta-eq-eval): the term induction for
   talg_onto. Proved from rdec_sh_lits (taken as a hypothesis while it is
   being proved elsewhere): rdec_sh_n_ind_of_lits.
   Method: the Section Onto pattern of Proofs/eval_id_law_c4_onto.v, with P
   over En1/Fk1/Att1 and JA over T, and with the declared values of the
   result term u carried in the claim (the null and attribute hypotheses
   return terms u that may hold literals).
   Part 1: generic facts about declared values.
   Part 2: the induction (Section NInd).
   Part 3: assembly. *)
From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_saturate Spec.base_talg Spec.base_decide Spec.rel_query Spec.eval_inst
  Spec.eval_id_law Spec.base_instance Spec.base_collage Spec.base_sig
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_mapping Spec.eval_coeval Spec.eval_coeval_pres
  Spec.eval_coeval_check Spec.rel_delta_eq_eval Spec.pi_universal Spec.pi_inst
  Spec.declare_monotone Spec.base_decide_sound Spec.base_saturate_correct.
From CqlCoq Require Proofs.declare_monotone Proofs.base_term Proofs.base_decide_sound
  Proofs.eval_id_law_c3 Proofs.rel_delta_eq_eval_cv_presents
  Proofs.rel_delta_eq_eval_cv_sh_m_eqsplit.
From CqlCoq Require Import Proofs.base_inst_model_sound_lookup Proofs.eval_id_law_c4_onto.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
Set Warnings "-notation-overridden".
Set Warnings "-register-all".
Set Warnings "-notation-for-abbreviation".
Set Warnings "-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Part 1: declared values of terms.                                   *)
(* ------------------------------------------------------------------ *)

Section Vals.
  Variables V Ty Sym Fk Att Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable srts : list Ty.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation VL ts := (Spec.pi_universal.pu_term_values
    java_tys obj_test Ty_eq_dec srts (ts : list tm)).

  Lemma tv_in (ts : list tm) p :
    In p (VL ts) <-> In p (flat_map term_objs ts)
      /\ Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec srts p = true.
  Proof. unfold Spec.pi_universal.pu_term_values. apply filter_In. Qed.

  Lemma tv_sym f (us : list tm) u : In u us -> incl (VL [u]) (VL [t_sym f us]).
  Proof.
    intros Hu p Hp. apply tv_in in Hp as [H1 H2]. apply tv_in. split; [|exact H2].
    cbn [flat_map term_objs] in H1 |- *. rewrite app_nil_r in H1 |- *.
    apply in_flat_map. exists u. split; assumption.
  Qed.

  Lemma tv_pair_l (a b : tm) : incl (VL [a]) (VL [a; b]).
  Proof.
    intros p Hp. apply tv_in in Hp as [H1 H2]. apply tv_in. split; [|exact H2].
    cbn [flat_map] in H1 |- *. rewrite app_nil_r in H1. apply in_or_app. left. exact H1.
  Qed.

  Lemma tv_pair_r (a b : tm) : incl (VL [b]) (VL [a; b]).
  Proof.
    intros p Hp. apply tv_in in Hp as [H1 H2]. apply tv_in. split; [|exact H2].
    cbn [flat_map] in H1 |- *. rewrite app_nil_r in H1. apply in_or_app. right.
    apply in_or_app. left. exact H1.
  Qed.

  Lemma tv_pair_inv (a b : tm) p : In p (VL [a; b]) -> In p (VL [a]) \/ In p (VL [b]).
  Proof.
    intro Hp. apply tv_in in Hp as [H1 H2]. cbn [flat_map] in H1.
    rewrite app_nil_r in H1. apply in_app_or in H1 as [H1|H1]; [left|right];
      apply tv_in; (split; [|exact H2]); cbn [flat_map]; rewrite app_nil_r; exact H1.
  Qed.

  Lemma tv_noobjs (a : tm) : term_objs a = [] -> VL [a] = [].
  Proof.
    intro H. unfold Spec.pi_universal.pu_term_values. cbn [flat_map].
    rewrite H. reflexivity.
  Qed.
End Vals.

Lemma kl_app_none {K X : Type} (d : forall x y : K, {x = y} + {x <> y})
    (k : K) (l1 l2 : list (K * X)) :
  (forall p, In p l2 -> fst p <> k) ->
  key_lookup d k (l1 ++ l2) = key_lookup d k l1.
Proof.
  intro H. induction l1 as [|[k' v] l1 IH]; cbn.
  - induction l2 as [|[k2 v2] l2 IH2]; [reflexivity|]. cbn.
    destruct (d k k2) as [E|N].
    + exfalso. apply (H (k2, v2)); [left; reflexivity|]. cbn. symmetry. exact E.
    + apply IH2. intros p Hp. apply H. right. exact Hp.
  - destruct (d k k'); [reflexivity|exact IH].
Qed.

(* ------------------------------------------------------------------ *)
(* Part 2: the induction.                                              *)
(* ------------------------------------------------------------------ *)

Section NInd.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj Cls : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Variable T : schema V Ty En2 Sym Fk2 Att2 Obj.
  Variable JA : talg V Ty Sym Sk Att2 Obj.
  Local Abbreviation G := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation K := (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2).
  Variable P : inst_pres V Ty En1 Sym Fk1 Att1 G K Obj.
  Variable js : list (Obj * Ty).

  Local Abbreviation GD := (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  Local Abbreviation KD := (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
    Att2_eq_dec).
  Local Abbreviation TD := (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec).
  Local Abbreviation ED := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation tm := (term V Ty Sym Fk1 Att1 G K Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att2 Obj).
  Local Abbreviation ZP := (inst_collage P).
  Local Abbreviation ZA := (inst_collage (eil_talg_pres T JA)).
  Local Abbreviation up u := (Spec.rel_delta_eq_eval.rde_up (Fk1 := Fk1) (Att1 := Att1)
    (En2 := En2) u).
  Local Abbreviation SP L t := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare ZP L)) [] t).
  Local Abbreviation SA L t := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    ED ED ED TD Obj_eq_dec ED
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare ZA L)) [] t).
  Local Abbreviation PV L a b := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare ZP L)) [] a b).
  Local Abbreviation PAS L a b := (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare ZP L)) [] a b).
  Local Abbreviation srtP := (sig_sorts (col_sig ZP)).
  Local Abbreviation srtA := (sig_sorts (col_sig ZA)).
  Local Abbreviation acc p := (Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
    srtP p = true).
  Local Abbreviation VP ts := (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    srtP (ts : list tm)).
  Local Abbreviation VA us := (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    srtA (us : list ttm)).

  Hypothesis Hsig : col_sig ZA = col_sig ZP.
  Hypothesis HskR : forall y ty, key_lookup KD (inr y) (col_sks ZP) = Some ty ->
    key_lookup TD y (talg_sks JA) = Some ty.
  Hypothesis HO : forall p, In p (col_objs ZP) -> In p js.
  Hypothesis HK : forall (k : G) ty,
    SP (js ++ VP [t_sk (inl k)]) (t_sk (inl k)) = Some (inl ty) ->
    exists u, SA (js ++ VA [u]) u = Some (inl ty)
      /\ PV (js ++ VP [t_sk (inl k); up u]) (t_sk (inl k)) (up u).
  Hypothesis HA : forall a (t : tm) ty,
    SP (js ++ VP [t_att a t]) (t_att a t) = Some (inl ty) ->
    exists u, SA (js ++ VA [u]) u = Some (inl ty)
      /\ PV (js ++ VP [t_att a t; up u]) (t_att a t) (up u).

  Lemma n_sksA : col_sks ZA = talg_sks JA.
  Proof. reflexivity. Qed.

  Lemma n_ent_any L1 L2 (t : tm) en : SP L1 t = Some (inr en) -> SP L2 t = Some (inr en).
  Proof.
    revert en. induction t as [x|f args|a u IH|k u IH|g|s|o ty]; intros en H.
    - cbn in H. discriminate H.
    - apply g_sym in H as [tys [res [_ [E _]]]]. discriminate E.
    - apply g_att_inv in H as [en' [ty [_ [E _]]]]. discriminate E.
    - apply g_fk in H as [e1 [e2 [Hk [E Hu]]]]. apply g_fk.
      exists e1, e2. split; [exact Hk|]. split; [exact E|]. exact (IH e1 Hu).
    - apply g_gen in H as [e [Hg E]]. apply g_gen. exists e. split; [exact Hg|exact E].
    - apply g_sk in H as [ty [_ E]]. discriminate E.
    - apply g_obj_inv in H as [E _]. discriminate E.
  Qed.

  Lemma n_ent_noobjs L (t : tm) en : SP L t = Some (inr en) -> term_objs t = [].
  Proof.
    revert en. induction t as [x|f args|a u IH|k u IH|g|s|o ty]; intros en H.
    - cbn in H. discriminate H.
    - apply g_sym in H as [tys [res [_ [E _]]]]. discriminate E.
    - apply g_att_inv in H as [en' [ty [_ [E _]]]]. discriminate E.
    - apply g_fk in H as [e1 [e2 [Hk [E Hu]]]]. cbn [term_objs]. exact (IH e1 Hu).
    - reflexivity.
    - reflexivity.
    - apply g_obj_inv in H as [E _]. discriminate E.
  Qed.

  Lemma n_up_sym f (args : list ttm) :
    up (t_sym f args) = t_sym f (map (fun u => up u) args).
  Proof.
    unfold Spec.rel_delta_eq_eval.rde_up. cbn [Spec.eval_coeval_pres.ce_term_map].
    f_equal.
  Qed.

  Lemma n_dctx L : Spec.base_decide_sound.ctx_declared
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare ZP L)) [].
  Proof. intros x s H. destruct H. Qed.

  Lemma n_mono_sort L1 L2 (t : tm) s : incl L1 L2 -> SP L1 t = Some s -> SP L2 t = Some s.
  Proof. intros Hi H. eapply Proofs.declare_monotone.dm_pd_sort; [exact Hi|exact H]. Qed.

  Lemma n_mono_sortA L1 L2 (t : ttm) s : incl L1 L2 -> SA L1 t = Some s -> SA L2 t = Some s.
  Proof. intros Hi H. eapply Proofs.declare_monotone.dm_pd_sort; [exact Hi|exact H]. Qed.

  Lemma n_mono_pv L1 L2 (a b : tm) : incl L1 L2 -> PV L1 a b -> PV L2 a b.
  Proof. intros Hi H. eapply Proofs.declare_monotone.dm_pd_provable; [exact Hi|exact H]. Qed.

  (* From a provable equation at Lp to the claim's P side at L' above Lp. *)
  Lemma n_from_pv Lp L' (t : tm) u ty :
    incl Lp L' -> SP Lp t = Some (inl ty) -> PV Lp t (up u) ->
    SP L' (up u) = Some (inl ty) /\ PV L' t (up u).
  Proof.
    intros Hi Hs Hp. split; [|exact (n_mono_pv _ _ _ _ Hi Hp)].
    destruct (Proofs.base_decide_sound.pv_sorted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp)
      as [s [E1 E2]].
    assert (E1' : SP Lp t = Some s) by exact E1.
    assert (E2' : SP Lp (up u) = Some s) by exact E2.
    rewrite Hs in E1'. injection E1' as <-.
    exact (n_mono_sort _ _ _ _ Hi E2').
  Qed.

  Local Abbreviation Q L ty t u :=
    ((forall L', incl (js ++ VA [u]) L' -> SA L' u = Some (inl ty))
     /\ (forall L', incl (L ++ VP [up u]) L' ->
           SP L' (up u) = Some (inl ty) /\ PV L' t (up u))).

  Lemma n_list_lift L (args : list tm) tys :
    Forall (fun t => forall ty, SP L t = Some (inl ty) -> exists u, Q L ty t u) args ->
    Forall2 (fun a ty => SP L a = Some (inl ty)) args tys ->
    exists us : list ttm,
      (forall L', (forall u, In u us -> incl (js ++ VA [u]) L') ->
         Forall2 (fun u ty => SA L' u = Some (inl ty)) us tys)
      /\ (forall L', (forall u, In u us -> incl (L ++ VP [up u]) L') ->
         Forall2 (fun u ty => SP L' (up u) = Some (inl ty)) us tys
         /\ PAS L' args (map (fun u => up u) us)).
  Proof.
    intros HF H2. revert HF. induction H2 as [|a ty args tys Ha H2 IH]; intro HF.
    - exists []. split.
      + intros; constructor.
      + intros; split; constructor.
    - inversion HF as [|a0 args0 Hh Ht]; subst.
      destruct (Hh ty Ha) as [u [Hu1 Hu2]].
      destruct (IH Ht) as [us [Hs1 Hs2]].
      exists (u :: us). split.
      + intros L' Hi. constructor.
        * apply Hu1. apply Hi. left. reflexivity.
        * apply Hs1. intros u' Hu'. apply Hi. right. exact Hu'.
      + intros L' Hi.
        destruct (Hu2 L' (Hi u (or_introl eq_refl))) as [Hu3 Hu4].
        destruct (Hs2 L' (fun u' Hu' => Hi u' (or_intror Hu'))) as [Hs3 Hs4].
        split; constructor; assumption.
  Qed.

  Lemma n_f2_mapl {A B C : Type} (f : A -> B) (R : B -> C -> Prop) l1 l2 :
    Forall2 (fun a c => R (f a) c) l1 l2 -> Forall2 R (map f l1) l2.
  Proof. induction 1; cbn; constructor; assumption. Qed.

  Lemma n_main L (H1 : incl js L) (H2 : forall p, In p L -> In p js \/ acc p) :
    forall t : tm, forall ty, SP L t = Some (inl ty) -> exists u, Q L ty t u.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 G K Obj
      (fun t => forall ty, SP L t = Some (inl ty) -> exists u, Q L ty t u)
      _ _ _ _ _ _ _).
    - (* var *) intros x ty H. cbn in H. discriminate H.
    - (* sym *) intros f args HF ty H.
      pose proof H as H0.
      apply g_sym in H as [tys [res [Hl [E Hargs]]]].
      injection E as E. subst res.
      destruct (n_list_lift L args tys HF Hargs) as [us [Hs1 Hs2]].
      exists (t_sym f us). split.
      + intros L' Hi. apply g_sym. exists tys, ty. split; [|split; [reflexivity|]].
        * change (key_lookup Sym_eq_dec f (sig_syms (col_sig ZA)) = Some (tys, ty)).
          rewrite Hsig. exact Hl.
        * apply Hs1. intros u Hu p Hp. apply Hi.
          apply in_app_or in Hp as [Hp|Hp]; apply in_or_app; [left; exact Hp|right].
          exact (tv_sym _ _ _ _ _ _ _ _ _ _ _ _ _ f us u Hu p Hp).
      + intros L' Hi.
        assert (Hi' : forall u, In u us -> incl (L ++ VP [up u]) L').
        { intros u Hu p Hp. apply Hi.
          apply in_app_or in Hp as [Hp|Hp]; apply in_or_app; [left; exact Hp|right].
          rewrite n_up_sym.
          refine (tv_sym _ _ _ _ _ _ _ _ _ _ _ _ _ f _ (up u) _ p Hp).
          apply in_map. exact Hu. }
        destruct (Hs2 L' Hi') as [Hs3 Hs4].
        assert (Hsu : SP L' (up (t_sym f us)) = Some (inl ty)).
        { rewrite n_up_sym. apply g_sym. exists tys, ty.
          split; [exact Hl|split; [reflexivity|]].
          apply n_f2_mapl. exact Hs3. }
        split; [exact Hsu|].
        rewrite n_up_sym. rewrite n_up_sym in Hsu.
        eapply Spec.base_decide_sound.pv_sym with (s := inl ty).
        * apply n_dctx.
        * exact Hs4.
        * refine (n_mono_sort L L' _ _ _ H0).
          intros p Hp. apply Hi. apply in_or_app. left. exact Hp.
        * exact Hsu.
    - (* att *) intros a arg _ ty H.
      pose proof H as H0.
      apply g_att_inv in H as [en0 [ty0 [Hl [E Hs]]]].
      injection E as E. subst ty0.
      assert (Hobj : term_objs (t_att a arg) = []).
      { cbn [term_objs]. exact (n_ent_noobjs L arg en0 Hs). }
      assert (Hpre : SP (js ++ VP [t_att a arg]) (t_att a arg) = Some (inl ty)).
      { eapply g_att_intro; [exact Hl|]. exact (n_ent_any L _ arg en0 Hs). }
      destruct (HA a arg ty Hpre) as [u [Hu1 Hu2]].
      exists u. split.
      + intros L' Hi. exact (n_mono_sortA _ _ _ _ Hi Hu1).
      + intros L' Hi. eapply n_from_pv; [| |exact Hu2].
        * intros p Hp. apply in_app_or in Hp as [Hp|Hp].
          -- apply Hi. apply in_or_app. left. apply H1. exact Hp.
          -- apply tv_pair_inv in Hp as [Hp|Hp].
             ++ rewrite (tv_noobjs _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hobj) in Hp. destruct Hp.
             ++ apply Hi. apply in_or_app. right. exact Hp.
        * refine (n_mono_sort _ _ _ _ _ Hpre).
          intros p Hp. apply in_app_or in Hp as [Hp|Hp]; apply in_or_app; [left; exact Hp|].
          right. apply tv_pair_l. exact Hp.
    - (* fk *) intros k arg _ ty H.
      apply g_fk in H as [e1 [e2 [_ [E _]]]]. discriminate E.
    - (* gen *) intros g ty H.
      apply g_gen in H as [e [_ E]]. discriminate E.
    - (* sk *) intros s ty H.
      pose proof H as H0.
      apply g_sk in H as [ty0 [Hl E]]. injection E as E. subst ty0.
      destruct s as [k|y].
      + assert (Hpre : SP (js ++ VP [t_sk (inl k)]) (t_sk (inl k)) = Some (inl ty)).
        { apply g_sk. exists ty. split; [exact Hl|reflexivity]. }
        destruct (HK k ty Hpre) as [u [Hu1 Hu2]].
        exists u. split.
        * intros L' Hi. exact (n_mono_sortA _ _ _ _ Hi Hu1).
        * intros L' Hi. eapply n_from_pv; [| |exact Hu2].
          -- intros p Hp. apply in_app_or in Hp as [Hp|Hp].
             ++ apply Hi. apply in_or_app. left. apply H1. exact Hp.
             ++ apply tv_pair_inv in Hp as [Hp|Hp].
                ** cbn in Hp. destruct Hp.
                ** apply Hi. apply in_or_app. right. exact Hp.
          -- apply g_sk. exists ty. split; [exact Hl|reflexivity].
      + change (key_lookup KD (inr y) (col_sks ZP) = Some ty) in Hl.
        pose proof (HskR y ty Hl) as Hy.
        exists (t_sk y). split.
        * intros L' _. apply g_sk. exists ty. split; [|reflexivity].
          change (key_lookup TD y (col_sks ZA) = Some ty). rewrite n_sksA. exact Hy.
        * intros L' _.
          assert (Hs : SP L' (up (t_sk y)) = Some (inl ty)).
          { apply g_sk. exists ty. split; [exact Hl|reflexivity]. }
          split; [exact Hs|].
          eapply Spec.base_decide_sound.pv_refl; [apply n_dctx|exact Hs].
    - (* obj *) intros o ty0 ty H.
      pose proof H as H'.
      apply g_obj_inv in H as [E Hin]. injection E as E. subst ty0.
      exists (t_obj o ty). split.
      + intros L' Hi. apply g_obj_in.
        apply col_objs_decl. right. apply Hi.
        apply col_objs_decl in Hin as [Hin|Hin].
        * apply in_or_app. left. exact (HO _ Hin).
        * destruct (H2 _ Hin) as [Hj|Hj]; apply in_or_app; [left; exact Hj|right].
          apply tv_in. split; [cbn; left; reflexivity|].
          rewrite Hsig. exact Hj.
      + intros L' Hi.
        assert (Hs : SP L' (up (t_obj o ty)) = Some (inl ty)).
        { refine (n_mono_sort _ _ _ _ _ H').
          intros p Hp. apply Hi. apply in_or_app. left. exact Hp. }
        split; [exact Hs|].
        eapply Spec.base_decide_sound.pv_refl; [apply n_dctx|exact Hs].
  Qed.

End NInd.

(* ------------------------------------------------------------------ *)
(* Part 3: assembly.                                                   *)
(* ------------------------------------------------------------------ *)

Theorem rdec_sh_n_ind_of_lits :
  Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_lits ->
  Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_n_ind.
Proof.
  intro Hlits.
  unfold rdec_sh_n_ind. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    HK HA.
  pose proof (Hlits TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd)
    as Hl0.
  cbv zeta in Hl0. destruct Hl0 as [_ HL].
  pose proof (Proofs.rel_delta_eq_eval_cv_presents.rdec_step_presents_proof
    TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd)
    as Hp0.
  cbv zeta in Hp0. destruct Hp0 as [_ [Hsch _]].
  (* the signatures agree *)
  assert (Hsig : col_sig (inst_collage (eil_talg_pres (Spec.base_mapping.map_dst F) JA))
                 = col_sig (inst_collage (Spec.eval_coeval.cv_out_pres out))).
  { change (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst F))
      = Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts
          (inst_sch (Spec.eval_coeval.cv_out_pres out)))).
    rewrite Hsch, HTS. reflexivity. }
  (* P's literals are shared values *)
  assert (HO : forall p, In p (col_objs (inst_collage (Spec.eval_coeval.cv_out_pres out))) ->
    In p (eil_shared_values java_tys obj_test Ty_eq_dec (Spec.base_mapping.map_dst F) JA
            (Spec.eval_coeval.cv_out_pres out))).
  { intros p Hp. exact (HL p Hp). }
  (* P's inr-keyed nulls are JA's *)
  assert (HskR : forall y ty,
    key_lookup (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec)
      (inr y) (col_sks (inst_collage (Spec.eval_coeval.cv_out_pres out))) = Some ty ->
    key_lookup (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) y (talg_sks JA) = Some ty).
  { intros y ty Hl.
    change (key_lookup (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
      Att2_eq_dec) (inr y) (inst_sks (Spec.eval_coeval.cv_out_pres out)) = Some ty) in Hl.
    clear -Hcoe Hl.
    unfold Spec.eval_coeval.coeval_tables in Hcoe.
    destruct (Spec.eval_coeval_check.coeval_checked TE_eq_dec IM_eq_dec OK_eq_dec
      OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
      XJ XQ (Spec.base_mapping.map_dst F) JT JA Q) as [h t | t h | [P | e]] eqn:HCK;
      try discriminate.
    cbn in Hcoe.
    repeat (match type of Hcoe with context [match ?x with _ => _ end] =>
              destruct x eqn:?; try discriminate Hcoe end).
    injection Hcoe as <-. cbn in Hl.
    unfold Spec.eval_coeval_check.coeval_checked in HCK.
    repeat (match type of HCK with context [match ?x with _ => _ end] =>
              destruct x eqn:?; try discriminate HCK end).
    unfold Spec.eval_coeval_pres.coeval_pres in HCK.
    repeat (match type of HCK with context [match ?x with _ => _ end] =>
              destruct x eqn:?; try discriminate HCK end).
    inversion HCK; subst. cbn in Hl.
    match type of Hl with context [_ ++ ?ss] =>
      assert (Hss : forall p, In p ss -> fst p <> inr y) end.
    { intros p Hp.
      match goal with H : _ = inl l0 |- _ =>
        unfold Spec.eval_coeval_pres.ce_per_row in H;
        destruct (Proofs.rel_delta_eq_eval_cv_sh_m_eqsplit.ce_all_in _ _ _ H _ Hp)
          as (t0 & bs & _ & Hf & Hb) end.
      destruct (Proofs.rel_delta_eq_eval_cv_sh_m_eqsplit.ce_all_in _ _ _ Hf _ Hb)
        as (j & bs' & _ & Hf' & Hb').
      unfold Spec.eval_coeval_pres.ce_row_sks in Hf'.
      match type of Hf' with context [match ?x with _ => _ end] => destruct x end;
        [|discriminate Hf'].
      injection Hf' as <-. apply in_map_iff in Hb' as [qq [<- _]]. cbn. discriminate. }
    rewrite (kl_app_none _ _ _ _ Hss) in Hl.
    unfold Spec.eval_coeval_pres.ce_talg_sks in Hl.
    rewrite Proofs.eval_id_law_c3.c3_kl_inr in Hl. exact Hl. }
  set (P := Spec.eval_coeval.cv_out_pres out) in *.
  set (T := Spec.base_mapping.map_dst F) in *.
  set (js := eil_shared_values java_tys obj_test Ty_eq_dec T JA P) in *.
  pose proof (n_main V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Att2_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test T JA P js Hsig HskR HO)
    as OM.
  assert (HPS : forall t, eil_pres_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec)
      Obj_eq_dec En1_eq_dec P js t
    = Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec)
      Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare (inst_collage P)
        (js ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
                 (sig_sorts (col_sig (inst_collage P))) [t]))) [] t).
  { intro t. unfold eil_pres_sort, Spec.pi_universal.pu_sort_with.
    rewrite Proofs.declare_monotone.dm_pu_th. reflexivity. }
  assert (HAS : forall u, eil_talg_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA js u
    = Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec Spec.base_talg.empty_set_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare
        (inst_collage (eil_talg_pres T JA))
        (js ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
                 (sig_sorts (col_sig (inst_collage (eil_talg_pres T JA)))) [u]))) [] u).
  { intro u. unfold eil_talg_sort, eil_pres_sort, Spec.pi_universal.pu_sort_with.
    rewrite Proofs.declare_monotone.dm_pu_th. reflexivity. }
  assert (HPE : forall a b, Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec)
      Obj_eq_dec En1_eq_dec P js a b
    <-> Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec)
      Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare (inst_collage P)
        (js ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
                 (sig_sorts (col_sig (inst_collage P))) [a; b]))) [] a b).
  { intros a b. unfold Spec.pi_universal.pu_eq_with.
    rewrite Proofs.declare_monotone.dm_pu_th. reflexivity. }
  specialize (OM (fun k ty Hs =>
    match HK k ty (eq_trans (HPS _) Hs) with
    | ex_intro _ u (conj A B) =>
        ex_intro _ u (conj (eq_trans (eq_sym (HAS u)) A) (proj1 (HPE _ _) B))
    end)).
  specialize (OM (fun a t ty Hs =>
    match HA a t ty (eq_trans (HPS _) Hs) with
    | ex_intro _ u (conj A B) =>
        ex_intro _ u (conj (eq_trans (eq_sym (HAS u)) A) (proj1 (HPE _ _) B))
    end)).
  unfold Proofs.rel_delta_eq_eval_cv_iface.rdec_talg_onto. cbv zeta.
  intros t ty H.
  rewrite HPS in H.
  destruct (OM (js ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
      (sig_sorts (col_sig (inst_collage P))) [t])
    (fun p Hp => in_or_app _ _ _ (or_introl Hp))
    (fun p Hp => match in_app_or _ _ _ Hp with
       | or_introl h => or_introl h
       | or_intror h => or_intror (proj2 (proj1 (filter_In _ _ _) h)) end)
    t ty H) as [u [Q1 Q2]].
  exists u. split.
  - rewrite HAS. apply Q1. apply incl_refl.
  - apply HPE. refine (proj2 (Q2 _ _)). intros p Hp.
    apply in_app_or in Hp as [Hp|Hp]; [apply in_app_or in Hp as [Hp|Hp]|];
      apply in_or_app; [left; exact Hp|right|right].
    + exact (tv_pair_l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp).
    + exact (tv_pair_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp).
Qed.

Print Assumptions rdec_sh_n_ind_of_lits.
