(* Evaluation soundness for piece pi-universal-nodup (step (c) of the
   plan in the header of Proofs/pi_universal.v).

   Two J-terms provably equal in J's collage theory evaluate, under a
   valid h: J -> Pi_M(I) (pun_hom_valid), to the same row (entity sort)
   or to terms provably equal in I (type sort, read as pic_eq).

   Layout:
     - Section Gen: an evaluator with an environment (ev), a sameness
       relation per sort (same), and sound_of_model: from (1) sort
       preservation and (2) the axioms of J's theory holding, every
       provable equation of J holds (induction on provable, as in
       Proofs/base_inst_model_sound_core.v).
     - eval_sound_conditional: soundness from nine conditions.
     - Section Setting (round 2): each condition from the setting of
       pi_universal_nodup: schs_of_fk (from pi_fk_sound), gens_of_hom,
       sks_of_hom, syms_of_setting, fks_of_setting (pfc_step_exists +
       pi_fk_target_sound_proof), atts_of_setting (pfs_row_entries +
       delta_null_types_proof + pi_img_sorted_proof), tss_of_setting
       (axiom of I's collage at the substitution read off rho, then
       pv_subst; congruence from model_part1), objs_of_setting.
     - pun_eval_sound: the final statement. Hypotheses: pi_fk_sound, pu_setting_pi, NoDup of both entity lists,
       pu_setting_J, pun_hom_valid h; DJ = pu_term_values [u; v].
   Everything is closed with Qed; Print Assumptions of pun_eval_sound:
   closed under the global context. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_universal Spec.pi_inst_complete Spec.pi_universal_nodup
  Spec.pi_fk_sound Spec.base_decide_sound Spec.base_decide_free Spec.base_decide_cong
  Spec.base_saturate_correct Spec.base_collage Spec.base_instance Spec.base_sig
  Spec.base_saturate Spec.pi_inst Spec.declare_monotone Spec.base_decide Spec.base_typeside Spec.base_schema.
From CqlCoq Require Proofs.base_decide_sound Proofs.base_term Proofs.declare_monotone Proofs.pi_universal_nodup_base
  Proofs.sort_with_check_agree Proofs.base_term_type
  Proofs.base_inst_model_sound_lookup Proofs.base_saturate
  Proofs.pi_fk_path_comp_reduce Proofs.pi_fk_target_sound
  Proofs.pi_fk_sound Proofs.pi_parts_by_prep Proofs.delta_null_types
  Proofs.pi_img_sorted Proofs.pi_declared_accepted.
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

Section Gen.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
  Variable JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
  Variable h : Spec.pi_universal.pu_hom En2 GenJ SkJ (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Variable DJ : list (Obj * Ty).

  Local Notation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Notation tmJ := (term V Ty Sym Fk2 Att2 GenJ SkJ Obj).
  Local Notation val := (Spec.pi_universal.pu_val En2 tmI).
  Local Notation IC := (Spec.base_collage.inst_collage IP).
  Local Notation thD D := (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare IC D)).
  Local Notation SOD D := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (thD D)).
  Local Notation PVD D := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (thD D)).
  Local Notation PAD D := (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (thD D)).
  Local Notation ACC D := (forall p, In p D ->
    Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
      (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig IC)) p = true).
  Local Notation thJ := (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage JP DJ)).
  Local Notation SOJ := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec thJ).
  Local Notation PVJ := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec thJ).
  Local Notation CDJ := (Spec.base_decide_sound.ctx_declared thJ).
  Local Notation prow := (Spec.pi_universal.pu_row En2_eq_dec o).
  Local Notation keq := (Spec.pi_universal.pu_key_eq_dec En2_eq_dec).
  Local Notation PEV := (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
    GenJ_eq_dec SkJ_eq_dec o h).

  (* ---------------------------------------------------------------- *)
  (* Monotonicity in the declared list.                               *)
  (* ---------------------------------------------------------------- *)

  Lemma sod_mono D1 D2 c (t : tmI) s : incl D1 D2 -> SOD D1 c t = Some s -> SOD D2 c t = Some s.
  Proof.
    intros Hi H.
    exact (Proofs.declare_monotone.declare_monotone_sort_proof _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En1_eq_dec IC D1 D2 c t s Hi H).
  Qed.

  Lemma pvd_mono D1 D2 c (u v : tmI) : incl D1 D2 -> PVD D1 c u v -> PVD D2 c u v.
  Proof.
    intros Hi H.
    exact (Proofs.declare_monotone.declare_monotone_provable_proof _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En1_eq_dec IC D1 D2 c u v Hi H).
  Qed.

  Lemma pad_mono D1 D2 c (us vs : list tmI) : incl D1 D2 -> PAD D1 c us vs -> PAD D2 c us vs.
  Proof.
    intros Hi H. induction H as [c|c t u ts us Ht Hts IH].
    - apply Spec.base_decide_sound.pa_nil.
    - apply Spec.base_decide_sound.pa_cons; [exact (pvd_mono D1 D2 c t u Hi Ht)|exact IH].
  Qed.

  Lemma acc_app D1 D2 : ACC D1 -> ACC D2 -> ACC (D1 ++ D2).
  Proof.
    intros H1 H2 p Hp. apply in_app_or in Hp. destruct Hp as [Hp|Hp]; auto.
  Qed.

  Lemma incl_l (D1 D2 : list (Obj * Ty)) : incl D1 (D1 ++ D2).
  Proof. intros p Hp. apply in_or_app. left. exact Hp. Qed.

  Lemma incl_r (D1 D2 : list (Obj * Ty)) : incl D2 (D1 ++ D2).
  Proof. intros p Hp. apply in_or_app. right. exact Hp. Qed.

  (* ---------------------------------------------------------------- *)
  (* Sameness of values, per sort.                                    *)
  (* ---------------------------------------------------------------- *)

  Definition same (s : Ty + En2) (a b : val) : Prop :=
    match s, a, b with
    | inr en, Spec.pi_universal.pv_row r, Spec.pi_universal.pv_row r' =>
        r = r' /\ fst r = en /\ exists al, prow r = Some al
    | inl ty, Spec.pi_universal.pv_tm u, Spec.pi_universal.pv_tm u' =>
        exists D, ACC D /\ SOD D [] u = Some (inl ty) /\ SOD D [] u' = Some (inl ty)
                  /\ PVD D [] u u'
    | _, _, _ => False
    end.

  Lemma cd_nil D : Spec.base_decide_sound.ctx_declared (thD D) [].
  Proof. intros x s H. destruct H. Qed.

  Lemma same_sym : forall s a b, same s a b -> same s b a.
  Proof.
    intros [ty|en] [r|u] [r'|u']; cbn; try tauto.
    - intros (D & HA & H1 & H2 & H3). exists D. split; [exact HA|].
      split; [exact H2|]. split; [exact H1|]. apply Spec.base_decide_sound.pv_symm. exact H3.
    - intros (<- & H1 & H2). auto.
  Qed.

  Lemma same_trans : forall s a b c, same s a b -> same s b c -> same s a c.
  Proof.
    intros [ty|en] [r|u] [r'|u'] [r''|u'']; cbn; try tauto.
    - intros (D1 & HA1 & H1 & H2 & H3) (D2 & HA2 & H4 & H5 & H6).
      exists (D1 ++ D2). split; [exact (acc_app D1 D2 HA1 HA2)|].
      split; [exact (sod_mono _ _ _ _ _ (incl_l D1 D2) H1)|].
      split; [exact (sod_mono _ _ _ _ _ (incl_r D1 D2) H5)|].
      eapply Spec.base_decide_sound.pv_trans.
      + exact (pvd_mono _ _ _ _ _ (incl_l D1 D2) H3).
      + exact (pvd_mono _ _ _ _ _ (incl_r D1 D2) H6).
    - intros (<- & H1 & H2) (<- & _ & _). auto.
  Qed.

  Lemma same_r : forall s a b, same s a b -> same s b b.
  Proof. intros s a b H. eapply same_trans; [apply same_sym; exact H|exact H]. Qed.

  Lemma same_l : forall s a b, same s a b -> same s a a.
  Proof. intros s a b H. eapply same_trans; [exact H|apply same_sym; exact H]. Qed.

  (* ---------------------------------------------------------------- *)
  (* Evaluation under an environment.                                 *)
  (* ---------------------------------------------------------------- *)

  Fixpoint ev (rho : V -> val) (t : tmJ) {struct t} : option val :=
    match t with
    | t_var v => Some (rho v)
    | t_obj c ty => Some (Spec.pi_universal.pv_tm (t_obj c ty))
    | t_gen g =>
        match Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h) with
        | Some r => Some (Spec.pi_universal.pv_row r)
        | None => None
        end
    | t_sk s =>
        match Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h) with
        | Some u => Some (Spec.pi_universal.pv_tm u)
        | None => None
        end
    | t_fk fk a =>
        match ev rho a with
        | Some (Spec.pi_universal.pv_row r) =>
            match Spec.base_saturate.key_lookup keq r (Spec.pi_inst.po_fks o) with
            | Some l =>
                match Spec.base_saturate.key_lookup Fk2_eq_dec fk l with
                | Some r' => Some (Spec.pi_universal.pv_row r')
                | None => None
                end
            | None => None
            end
        | _ => None
        end
    | t_att att a =>
        match ev rho a with
        | Some (Spec.pi_universal.pv_row r) =>
            match Spec.base_saturate.key_lookup keq r (Spec.pi_inst.po_atts o) with
            | Some l =>
                match Spec.base_saturate.key_lookup Att2_eq_dec att l with
                | Some u => Some (Spec.pi_universal.pv_tm u)
                | None => None
                end
            | None => None
            end
        | _ => None
        end
    | t_sym f args =>
        let fix go (ts : list tmJ) : option (list tmI) :=
          match ts with
          | [] => Some []
          | u :: us =>
              match ev rho u with
              | Some (Spec.pi_universal.pv_tm u') =>
                  match go us with
                  | Some us' => Some (u' :: us')
                  | None => None
                  end
              | _ => None
              end
          end in
        match go args with
        | Some args' => Some (Spec.pi_universal.pv_tm (t_sym f args'))
        | None => None
        end
    end.

  Fixpoint ev_list (rho : V -> val) (ts : list tmJ) : option (list tmI) :=
    match ts with
    | [] => Some []
    | u :: us =>
        match ev rho u with
        | Some (Spec.pi_universal.pv_tm w) =>
            match ev_list rho us with
            | Some ws => Some (w :: ws)
            | None => None
            end
        | _ => None
        end
    end.

  Lemma ev_sym : forall rho f (args : list tmJ),
    ev rho (t_sym f args) =
    match ev_list rho args with
    | Some ws => Some (Spec.pi_universal.pv_tm (t_sym f ws))
    | None => None
    end.
  Proof.
    intros rho f args. cbn [ev].
    match goal with |- match ?a with _ => _ end = match ?b with _ => _ end =>
      assert (Hab : a = b); [|rewrite Hab; reflexivity] end.
    induction args as [|u us IH]; [reflexivity|].
    cbn [ev_list]. rewrite <- IH. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Substitution.                                                    *)
  (* ---------------------------------------------------------------- *)

  Lemma tm_subst_sym' : forall (sigma : V -> tmJ) f (args : list tmJ),
    Spec.base_decide_sound.tm_subst sigma (t_sym f args)
    = t_sym f (map (Spec.base_decide_sound.tm_subst sigma) args).
  Proof.
    intros sigma f args. cbn [Spec.base_decide_sound.tm_subst]. f_equal.
    all: induction args as [|u us IH]; [reflexivity|]; cbn; f_equal; exact IH.
  Qed.

  Lemma so_sym_args : forall c f (args : list tmJ),
    SOJ c (t_sym f args) <> None -> forall u, In u args -> SOJ c u <> None.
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

  Lemma so_un_arg : forall c (t : tmJ),
    (forall a u, t = t_att a u -> SOJ c t <> None -> SOJ c u <> None) /\
    (forall k u, t = t_fk k u -> SOJ c t <> None -> SOJ c u <> None).
  Proof.
    intros c t. split; intros a u -> H; unfold Spec.base_decide_sound.sort_of in *;
      cbn [Spec.base_decide_cong.kb_sort] in H;
      match type of H with match ?e with _ => _ end <> None =>
        destruct e as [[[|s0 [|s1 ss]] r]|]; try congruence end;
      match type of H with match ?e with Some _ => _ | None => _ end <> None =>
        destruct e; congruence end.
  Qed.

  Lemma ev_subst : forall (sigma : V -> tmJ) theta rho rho1,
    (forall x s, SOJ theta (t_var x) = Some s -> ev rho (sigma x) = Some (rho1 x)) ->
    forall t : tmJ, SOJ theta t <> None ->
    ev rho (Spec.base_decide_sound.tm_subst sigma t) = ev rho1 t.
  Proof.
    intros sigma theta rho rho1 Hx.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 GenJ SkJ Obj
      (fun t => SOJ theta t <> None ->
         ev rho (Spec.base_decide_sound.tm_subst sigma t) = ev rho1 t)
      _ _ _ _ _ _ _).
    - intros x H. destruct (SOJ theta (t_var x)) as [s|] eqn:E; [|congruence].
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
    - intros a u IH H. cbn [Spec.base_decide_sound.tm_subst ev].
      rewrite IH; [reflexivity|].
      exact (proj1 (so_un_arg theta (t_att a u)) a u eq_refl H).
    - intros k u IH H. cbn [Spec.base_decide_sound.tm_subst ev].
      rewrite IH; [reflexivity|].
      exact (proj2 (so_un_arg theta (t_fk k u)) k u eq_refl H).
    - intros g _. reflexivity.
    - intros s _. reflexivity.
    - intros c ty _. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Soundness from the model property.                               *)
  (* ---------------------------------------------------------------- *)

  Definition vs (c : Spec.base_decide.dp_ctx V Ty En2) (rho rho' : V -> val) : Prop :=
    forall x s, SOJ c (t_var x) = Some s -> same s (rho x) (rho' x).

  Definition holds (s : Ty + En2) (rho rho' : V -> val) (l r : tmJ) : Prop :=
    exists a b, ev rho l = Some a /\ ev rho' r = Some b /\ same s a b.

  Lemma vs_sym : forall c rho rho', vs c rho rho' -> vs c rho' rho.
  Proof. unfold vs. intros c rho rho' H x s Hs. apply same_sym. exact (H x s Hs). Qed.

  Lemma vs_r : forall c rho rho', vs c rho rho' -> vs c rho' rho'.
  Proof. unfold vs. intros c rho rho' H x s Hs. eapply same_r. exact (H x s Hs). Qed.

  Lemma vs_l : forall c rho rho', vs c rho rho' -> vs c rho rho.
  Proof. unfold vs. intros c rho rho' H x s Hs. eapply same_l. exact (H x s Hs). Qed.

  Lemma pv_ws : forall c (t t' : tmJ), PVJ c t t' ->
    CDJ c /\ exists s, SOJ c t = Some s /\ SOJ c t' = Some s.
  Proof.
    intros c t t' H.
    exact (Proofs.base_decide_sound.provable_well_sorted_proof _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
      Obj_eq_dec En2_eq_dec thJ c t t' H).
  Qed.

  Definition model_part1 : Prop :=
    forall c (t : tmJ) s rho rho', CDJ c -> SOJ c t = Some s -> vs c rho rho' ->
      holds s rho rho' t t.

  Definition model_part2 : Prop :=
    forall c (l r : tmJ) s rho rho',
      In (c, l, r) (Spec.base_decide_free.kb_eqs thJ) -> CDJ c ->
      SOJ c l = Some s -> SOJ c r = Some s -> vs c rho rho' ->
      holds s rho rho' l r.

  Lemma sound_of_model : model_part1 -> model_part2 ->
    forall c (l r : tmJ), PVJ c l r ->
    forall s rho rho', SOJ c l = Some s -> vs c rho rho' -> holds s rho rho' l r.
  Proof.
    intros P1 P2.
    apply (Proofs.base_decide_sound.pv_mut _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
      Obj_eq_dec En2_eq_dec thJ
      (fun c l r _ => forall s rho rho', SOJ c l = Some s -> vs c rho rho' ->
         holds s rho rho' l r)
      (fun c ts us _ => forall rho rho', vs c rho rho' ->
         forall ws ws', ev_list rho ts = Some ws -> ev_list rho' us = Some ws' ->
         exists D, ACC D /\ PAD D [] ws ws')).
    - (* refl *)
      intros c t s0 c0 e s rho rho' Hs' Hv. rewrite e in Hs'. injection Hs' as <-.
      exact (P1 c t s0 rho rho' c0 e Hv).
    - (* symm *)
      intros c t t' p IHp s rho rho' Hs Hv.
      destruct (pv_ws c t t' p) as [_ [s1 [H1 H2]]].
      rewrite H2 in Hs. injection Hs as <-.
      destruct (IHp s1 rho' rho H1 (vs_sym c rho rho' Hv)) as [v [v' [E1 [E2 S]]]].
      exists v', v. split; [exact E2|]. split; [exact E1|]. apply same_sym. exact S.
    - (* trans *)
      intros c t t' t'' p IHp1 p2 IHp2 s rho rho' Hs Hv.
      destruct (pv_ws c t t' p) as [_ [s1 [H1 H2]]].
      rewrite H1 in Hs. injection Hs as <-.
      destruct (IHp1 s1 rho rho' H1 Hv) as [v1 [v2 [E1 [E2 S12]]]].
      destruct (IHp2 s1 rho' rho' H2 (vs_r c rho rho' Hv)) as [v2' [v3 [E2' [E3 S23]]]].
      rewrite E2 in E2'. injection E2' as <-.
      exists v1, v3. split; [exact E1|]. split; [exact E3|].
      eapply same_trans; [exact S12|exact S23].
    - (* ax *)
      intros c l r s i c0 e e0 s0 rho rho' Hs Hv. rewrite e in Hs. injection Hs as <-.
      exact (P2 c l r s rho rho' i c0 e e0 Hv).
    - (* sym *)
      intros c f ts us s c0 pa IHp e e0 s0 rho rho' Hs Hv. rewrite e in Hs. injection Hs as <-.
      destruct (P1 c _ s rho rho c0 e (vs_l c rho rho' Hv)) as [v [v1 [E1 [E1' S1]]]].
      destruct (P1 c _ s rho' rho' c0 e0 (vs_r c rho rho' Hv)) as [w [w1 [E2 [E2' S2]]]].
      exists v, w. split; [exact E1|]. split; [exact E2|].
      rewrite ev_sym in E1, E2.
      destruct (ev_list rho ts) as [xs|] eqn:Ex; [|discriminate].
      destruct (ev_list rho' us) as [ys|] eqn:Ey; [|discriminate].
      injection E1 as <-. injection E2 as <-.
      rewrite ev_sym, Ex in E1'. injection E1' as <-.
      rewrite ev_sym, Ey in E2'. injection E2' as <-.
      destruct (IHp rho rho' Hv xs ys Ex Ey) as (D0 & HA0 & Hxy).
      destruct s as [ty|en]; [|destruct S1].
      cbn [same] in S1, S2 |- *. destruct S1 as (D1 & HA1 & S1 & _).
      destruct S2 as (D2 & HA2 & S2 & _).
      exists (D0 ++ D1 ++ D2).
      assert (I0 : incl D0 (D0 ++ D1 ++ D2)) by apply incl_l.
      assert (I1 : incl D1 (D0 ++ D1 ++ D2))
        by (intros p Hp; apply in_or_app; right; apply in_or_app; left; exact Hp).
      assert (I2 : incl D2 (D0 ++ D1 ++ D2))
        by (intros p Hp; apply in_or_app; right; apply in_or_app; right; exact Hp).
      split; [exact (acc_app _ _ HA0 (acc_app _ _ HA1 HA2))|].
      pose proof (sod_mono _ _ _ _ _ I1 S1) as S1'.
      pose proof (sod_mono _ _ _ _ _ I2 S2) as S2'.
      split; [exact S1'|]. split; [exact S2'|].
      eapply Spec.base_decide_sound.pv_sym;
        [exact (cd_nil _)|exact (pad_mono _ _ _ _ _ I0 Hxy)|exact S1'|exact S2'].
    - (* att *)
      intros c a u u' s H IHp e e0 s0 rho rho' Hs Hv. rewrite e in Hs. injection Hs as <-.
      destruct (pv_ws c u u' H) as [Hd [s1 [H1 H2]]].
      destruct (IHp s1 rho rho' H1 Hv) as [vu [vu' [Eu [Eu' Su]]]].
      destruct (P1 c _ s rho rho Hd e (vs_l c rho rho' Hv)) as [v [v1 [E1 [E1' S1]]]].
      destruct (P1 c _ s rho' rho' Hd e0 (vs_r c rho rho' Hv)) as [w [w1 [E2 [E2' S2]]]].
      rewrite E1 in E1'. injection E1' as <-.
      exists v, w. split; [exact E1|]. split; [exact E2|].
      cbn [ev] in E1, E2. rewrite Eu in E1. rewrite Eu' in E2.
      destruct vu as [x|?]; [|discriminate]. destruct vu' as [y|?]; [|discriminate].
      destruct s1 as [ty|en]; [destruct Su|]. destruct Su as [<- _].
      rewrite E1 in E2. injection E2 as <-. exact S1.
    - (* fk *)
      intros c a u u' s H IHp e e0 s0 rho rho' Hs Hv. rewrite e in Hs. injection Hs as <-.
      destruct (pv_ws c u u' H) as [Hd [s1 [H1 H2]]].
      destruct (IHp s1 rho rho' H1 Hv) as [vu [vu' [Eu [Eu' Su]]]].
      destruct (P1 c _ s rho rho Hd e (vs_l c rho rho' Hv)) as [v [v1 [E1 [E1' S1]]]].
      destruct (P1 c _ s rho' rho' Hd e0 (vs_r c rho rho' Hv)) as [w [w1 [E2 [E2' S2]]]].
      rewrite E1 in E1'. injection E1' as <-.
      exists v, w. split; [exact E1|]. split; [exact E2|].
      cbn [ev] in E1, E2. rewrite Eu in E1. rewrite Eu' in E2.
      destruct vu as [x|?]; [|discriminate]. destruct vu' as [y|?]; [|discriminate].
      destruct s1 as [ty|en]; [destruct Su|]. destruct Su as [<- _].
      rewrite E1 in E2. injection E2 as <-. exact S1.
    - (* subst *)
      intros gamma theta t t' sigma H IHp c0 c s rho rho' Hs Hv.
      pose (rho1 := fun x => match ev rho (sigma x) with Some v => v | None => rho x end).
      pose (rho1' := fun x => match ev rho' (sigma x) with Some v => v | None => rho x end).
      assert (Hx : forall x sx, SOJ theta (t_var x) = Some sx ->
                ev rho (sigma x) = Some (rho1 x) /\ ev rho' (sigma x) = Some (rho1' x)
                /\ same sx (rho1 x) (rho1' x)).
      { intros x sx Hx. pose proof (c x sx Hx) as Hg.
        destruct (P1 gamma (sigma x) sx rho rho' c0 Hg Hv) as [v [v' [E1 [E2 S]]]].
        unfold rho1, rho1'. rewrite E1, E2. auto. }
      destruct (pv_ws theta t t' H) as [_ [s1 [Ht Ht']]].
      pose proof (Proofs.base_decide_sound.sort_subst _ _ _ _ _ _ _ _ _
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
        Obj_eq_dec En2_eq_dec thJ gamma theta sigma c t) as Hst.
      rewrite Ht in Hst. rewrite (Hst ltac:(discriminate)) in Hs. injection Hs as <-.
      assert (Hv1 : vs theta rho1 rho1').
      { unfold vs. intros x sx Hsx. exact (proj2 (proj2 (Hx x sx Hsx))). }
      destruct (IHp s1 rho1 rho1' Ht Hv1) as [v [v' [E1 [E2 S]]]].
      exists v, v'.
      rewrite (ev_subst sigma theta rho rho1 (fun x sx H => proj1 (Hx x sx H)) t
                 ltac:(rewrite Ht; discriminate)).
      rewrite (ev_subst sigma theta rho' rho1' (fun x sx H => proj1 (proj2 (Hx x sx H))) t'
                 ltac:(rewrite Ht'; discriminate)).
      auto.
    - (* nil *)
      intros c rho rho' Hv ws ws' E1 E2. cbn in E1, E2.
      injection E1 as <-. injection E2 as <-. exists []. split.
      + intros p [].
      + apply Spec.base_decide_sound.pa_nil.
    - (* cons *)
      intros c t u ts us p IHp pa IHp0 rho rho' Hv ws ws' E1 E2. cbn [ev_list] in E1, E2.
      destruct (ev rho t) as [[?|w]|] eqn:Et; try discriminate.
      destruct (ev_list rho ts) as [xs|] eqn:Ets; try discriminate.
      destruct (ev rho' u) as [[?|w']|] eqn:Eu; try discriminate.
      destruct (ev_list rho' us) as [ys|] eqn:Eus; try discriminate.
      injection E1 as <-. injection E2 as <-.
      destruct (pv_ws c t u p) as [_ [s1 [H1 _]]].
      destruct (IHp s1 rho rho' H1 Hv) as [v [v' [Et' [Eu' S]]]].
      rewrite Et in Et'. injection Et' as <-. rewrite Eu in Eu'. injection Eu' as <-.
      destruct s1 as [ty|en]; [|destruct S]. destruct S as (D1 & HA1 & _ & _ & Hp).
      destruct (IHp0 rho rho' Hv xs ys Ets Eus) as (D2 & HA2 & Hps).
      exists (D1 ++ D2). split; [exact (acc_app _ _ HA1 HA2)|].
      apply Spec.base_decide_sound.pa_cons.
      + exact (pvd_mono _ _ _ _ _ (incl_l D1 D2) Hp).
      + exact (pad_mono _ _ _ _ _ (incl_r D1 D2) Hps).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* ev agrees with pu_eval on closed sorted terms.                   *)
  (* ---------------------------------------------------------------- *)

  Lemma ev_closed : forall (t : tmJ), SOJ [] t <> None ->
    forall rho v, ev rho t = Some v -> PEV t = Spec.pi_universal.pu_ok v.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 GenJ SkJ Obj
      (fun t => SOJ [] t <> None ->
         forall rho v, ev rho t = Some v -> PEV t = Spec.pi_universal.pu_ok v)
      _ _ _ _ _ _ _).
    - intros x H. exfalso. apply H. reflexivity.
    - intros f args HF H rho v E. rewrite ev_sym in E.
      pose proof (so_sym_args [] f args H) as Ha.
      destruct (ev_list rho args) as [ws|] eqn:Ew; [|discriminate].
      injection E as <-. cbn [Spec.pi_universal.pu_eval].
      match goal with |- match ?a with _ => _ end = _ =>
        assert (Hab : a = Spec.pi_universal.pu_ok ws); [|rewrite Hab; reflexivity] end.
      clear H. revert ws Ew. induction args as [|u us IH]; intros ws Ew.
      + cbn in Ew. injection Ew as <-. reflexivity.
      + inversion HF as [|u0 us0 Hu Hus]; subst.
        cbn [ev_list] in Ew.
        destruct (ev rho u) as [[?|w]|] eqn:Eu; try discriminate.
        destruct (ev_list rho us) as [ws'|] eqn:Eus; try discriminate.
        injection Ew as <-.
        rewrite (Hu (Ha u (or_introl eq_refl)) rho _ Eu).
        rewrite (IH Hus (fun w Hw => Ha w (or_intror Hw)) ws' eq_refl). reflexivity.
    - intros a u IH H rho v E. cbn [ev] in E. cbn [Spec.pi_universal.pu_eval].
      destruct (ev rho u) as [[r|?]|] eqn:Eu; try discriminate.
      rewrite (IH (proj1 (so_un_arg [] (t_att a u)) a u eq_refl H) rho _ Eu).
      destruct (Spec.base_saturate.key_lookup keq r (Spec.pi_inst.po_atts o)); [|discriminate].
      destruct (Spec.base_saturate.key_lookup Att2_eq_dec a _); [|discriminate].
      injection E as <-; reflexivity.
    - intros k u IH H rho v E. cbn [ev] in E. cbn [Spec.pi_universal.pu_eval].
      destruct (ev rho u) as [[r|?]|] eqn:Eu; try discriminate.
      rewrite (IH (proj2 (so_un_arg [] (t_fk k u)) k u eq_refl H) rho _ Eu).
      destruct (Spec.base_saturate.key_lookup keq r (Spec.pi_inst.po_fks o)); [|discriminate].
      destruct (Spec.base_saturate.key_lookup Fk2_eq_dec k _); [|discriminate].
      injection E as <-; reflexivity.
    - intros g _ rho v E. cbn [ev] in E. cbn [Spec.pi_universal.pu_eval].
      destruct (Spec.base_saturate.key_lookup GenJ_eq_dec g _); [|discriminate].
      injection E as <-; reflexivity.
    - intros sk _ rho v E. cbn [ev] in E. cbn [Spec.pi_universal.pu_eval].
      destruct (Spec.base_saturate.key_lookup SkJ_eq_dec sk _); [|discriminate].
      injection E as <-; reflexivity.
    - intros c ty _ rho v E. cbn [ev] in E. injection E as <-. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Closed soundness, and the reading as pun_val_same.               *)
  (* ---------------------------------------------------------------- *)

  Lemma vs_nil : forall rho rho', vs [] rho rho'.
  Proof. intros rho rho' x s H. discriminate H. Qed.

  Theorem eval_sound_of_model : model_part1 -> model_part2 ->
    forall (u v : tmJ), PVJ [] u v ->
    exists s a b, SOJ [] u = Some s /\ SOJ [] v = Some s /\
      PEV u = Spec.pi_universal.pu_ok a /\ PEV v = Spec.pi_universal.pu_ok b /\
      same s a b.
  Proof.
    intros P1 P2 u v H.
    destruct (pv_ws [] u v H) as [_ [s [Hu Hv]]].
    pose (rho := fun x : V => Spec.pi_universal.pv_tm (En2 := En2) (t_var x : tmI)).
    destruct (sound_of_model P1 P2 [] u v H s rho rho Hu (vs_nil rho rho))
      as [a [b [Ea [Eb S]]]].
    exists s, a, b. split; [exact Hu|]. split; [exact Hv|].
    split; [exact (ev_closed u ltac:(rewrite Hu; discriminate) rho a Ea)|].
    split; [exact (ev_closed v ltac:(rewrite Hv; discriminate) rho b Eb)|].
    exact S.
  Qed.

  Lemma same_pun : forall s a b, same s a b ->
    Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      IP a b.
  Proof.
    intros [ty|en] [r|u] [r'|u']; cbn [same]; try tauto.
    - intros (D & HA & H1 & H2 & H3). cbn. exists D. split; [exact HA|].
      unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with.
      rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof).
      exact (pvd_mono _ _ _ _ _ (incl_l _ _) H3).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Symbol tables.                                                   *)
  (* ---------------------------------------------------------------- *)

  Local Notation JC := (Spec.base_collage.inst_collage JP).
  Local Notation XJ := (Spec.pi_inst.pi_declare JC DJ).
  Local Notation XI D := (Spec.pi_inst.pi_declare IC D).

  Lemma kbJ : Spec.base_decide_free.kb_syms thJ = Spec.base_collage.kb_syms_of XJ.
  Proof.
    unfold Spec.base_saturate_correct.col_theory.
    rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof). reflexivity.
  Qed.

  Lemma kbI D : Spec.base_decide_free.kb_syms (thD D) = Spec.base_collage.kb_syms_of (XI D).
  Proof. reflexivity. Qed.

  Local Notation ksJ := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec).
  Local Notation ksI := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec).

  Lemma soj_eq c (t : tmJ) : SOJ c t = ksJ (Spec.base_collage.kb_syms_of XJ) c t.
  Proof. unfold Spec.base_decide_sound.sort_of. rewrite kbJ. reflexivity. Qed.

  Lemma soj_gen c g s : SOJ c (t_gen g) = Some s ->
    exists en, Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.base_collage.col_gens XJ)
               = Some en /\ s = inr en.
  Proof.
    rewrite soj_eq. intro H.
    apply (Proofs.base_inst_model_sound_lookup.ks_gen_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec) in H.
    rewrite (Proofs.base_inst_model_sound_lookup.gen_lk _ _ _ _ _ _ _ _ _ Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec) in H.
    destruct (Spec.base_saturate.key_lookup GenJ_eq_dec g _) as [en|]; [|discriminate].
    injection H as <-. exists en. auto.
  Qed.

  Lemma soj_sk c g s : SOJ c (t_sk g) = Some s ->
    exists ty, Spec.base_saturate.key_lookup SkJ_eq_dec g (Spec.base_collage.col_sks XJ)
               = Some ty /\ s = inl ty.
  Proof.
    rewrite soj_eq. intro H.
    apply (Proofs.base_inst_model_sound_lookup.ks_sk_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec) in H.
    rewrite (Proofs.base_inst_model_sound_lookup.sk_lk _ _ _ _ _ _ _ _ _ Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec) in H.
    destruct (Spec.base_saturate.key_lookup SkJ_eq_dec g _) as [ty|]; [|discriminate].
    injection H as <-. exists ty. auto.
  Qed.

  Lemma soj_obj c x ty s : SOJ c (t_obj x ty) = Some s ->
    s = inl ty /\ In (x, ty) (Proofs.base_inst_model_sound_lookup.col_objs XJ).
  Proof.
    rewrite soj_eq. intro H.
    apply (Proofs.base_inst_model_sound_lookup.ks_obj_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec) in H.
    destruct (Proofs.base_inst_model_sound_lookup.obj_lk_some _ _ _ _ _ _ _ _ _ Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec XJ x ty _ H)
      as [E Hin].
    injection E as <-. auto.
  Qed.

  Lemma soj_fk c k (u : tmJ) s : SOJ c (t_fk k u) = Some s ->
    exists en en', Spec.base_saturate.key_lookup Fk2_eq_dec k (Spec.base_collage.col_fks XJ)
      = Some (en, en') /\ s = inr en' /\ SOJ c u = Some (inr en).
  Proof.
    rewrite soj_eq. intro H.
    destruct (Proofs.base_inst_model_sound_lookup.ks_fk_inv _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec _ c k u s H)
      as [s0 [H1 H2]].
    rewrite (Proofs.base_inst_model_sound_lookup.fk_lk _ _ _ _ _ _ _ _ _ Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec) in H1.
    destruct (Spec.base_saturate.key_lookup Fk2_eq_dec k _) as [[en en']|]; [|discriminate].
    injection H1 as <- <-. exists en, en'. rewrite soj_eq. auto.
  Qed.

  Lemma soj_att c a (u : tmJ) s : SOJ c (t_att a u) = Some s ->
    exists en ty, Spec.base_saturate.key_lookup Att2_eq_dec a (Spec.base_collage.col_atts XJ)
      = Some (en, ty) /\ s = inl ty /\ SOJ c u = Some (inr en).
  Proof.
    rewrite soj_eq. intro H.
    destruct (Proofs.base_inst_model_sound_lookup.ks_att_inv _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec _ c a u s H)
      as [s0 [H1 H2]].
    rewrite (Proofs.base_inst_model_sound_lookup.att_lk _ _ _ _ _ _ _ _ _ Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec) in H1.
    destruct (Spec.base_saturate.key_lookup Att2_eq_dec a _) as [[en ty]|]; [|discriminate].
    injection H1 as <- <-. exists en, ty. rewrite soj_eq. auto.
  Qed.

  Lemma soj_sym c f (args : list tmJ) s : SOJ c (t_sym f args) = Some s ->
    exists tys ty, Spec.base_saturate.key_lookup Sym_eq_dec f
        (Spec.base_sig.sig_syms (Spec.base_collage.col_sig XJ)) = Some (tys, ty)
      /\ s = inl ty /\ Forall2 (fun u s0 => SOJ c u = Some s0) args (map inl tys).
  Proof.
    rewrite soj_eq. intro H.
    apply (Proofs.base_inst_model_sound_lookup.ks_sym_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec) in H.
    destruct H as [ss [H1 H2]].
    rewrite (Proofs.base_inst_model_sound_lookup.sym_lk _ _ _ _ _ _ _ _ _ Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec) in H1.
    destruct (Spec.base_saturate.key_lookup Sym_eq_dec f _) as [[tys ty]|]; [|discriminate].
    injection H1 as <- <-. exists tys, ty. split; [reflexivity|]. split; [reflexivity|].
    eapply Forall2_impl; [|exact H2]. intros u s0 Hu. rewrite soj_eq. exact Hu.
  Qed.

  Lemma sod_obj D x ty : In (x, ty) D -> SOD D [] (t_obj x ty) = Some (inl ty).
  Proof.
    intro Hin. unfold Spec.base_decide_sound.sort_of. rewrite kbI.
    apply (Proofs.base_inst_model_sound_lookup.ks_obj_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec).
    apply (Proofs.base_inst_model_sound_lookup.obj_lk_in _ _ _ _ _ _ _ _ _ Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
    unfold Proofs.base_inst_model_sound_lookup.col_objs. apply in_flat_map.
    exists (Spec.base_collage.Build_col_eq [] (t_obj x ty) (t_obj x ty)). split.
    - cbn [Spec.pi_inst.pi_declare Spec.base_collage.col_eqs]. apply in_or_app. right.
      apply in_map_iff. exists (x, ty). auto.
    - cbn. auto.
  Qed.

  Lemma sod_sym D f tys ty (ws : list tmI) :
    Spec.base_saturate.key_lookup Sym_eq_dec f
      (Spec.base_sig.sig_syms (Spec.base_collage.col_sig IC)) = Some (tys, ty) ->
    Forall2 (fun w s0 => SOD D [] w = Some s0) ws (map inl tys) ->
    SOD D [] (t_sym f ws) = Some (inl ty).
  Proof.
    intros Hk Hf. unfold Spec.base_decide_sound.sort_of. rewrite kbI.
    apply (Proofs.base_inst_model_sound_lookup.ks_sym_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec).
    exists (map inl tys). split.
    - rewrite (Proofs.base_inst_model_sound_lookup.sym_lk _ _ _ _ _ _ _ _ _ Ty_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
      cbn [Spec.pi_inst.pi_declare Spec.base_collage.col_sig]. rewrite Hk. reflexivity.
    - eapply Forall2_impl; [|exact Hf]. intros w s0 Hw. exact Hw.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Sort preservation (model_part1) from facts about h and the       *)
  (* tables of Pi_M(I).                                               *)
  (* ---------------------------------------------------------------- *)

  (* Every generator of J goes to a row of Pi_M(I) of its entity. *)
  Definition h_gens_ok : Prop :=
    forall g en, Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.base_collage.col_gens XJ)
                 = Some en ->
    exists j al, Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h)
                 = Some (en, j) /\ prow (en, j) = Some al.

  (* Every labelled null of J goes to a term of I of its type. *)
  Definition h_sks_ok : Prop :=
    forall g ty, Spec.base_saturate.key_lookup SkJ_eq_dec g (Spec.base_collage.col_sks XJ)
                 = Some ty ->
    exists u D, Spec.base_saturate.key_lookup SkJ_eq_dec g (Spec.pi_universal.ph_sks h)
                 = Some u /\ ACC D /\ SOD D [] u = Some (inl ty).

  (* Every external value J's theory knows is accepted at I's types. *)
  Definition objs_ok : Prop :=
    forall x ty, In (x, ty) (Proofs.base_inst_model_sound_lookup.col_objs XJ) ->
    Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
      (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig IC)) (x, ty) = true.

  (* J and I have the same typeside symbols. *)
  Definition syms_ok : Prop :=
    forall f, Spec.base_saturate.key_lookup Sym_eq_dec f
        (Spec.base_sig.sig_syms (Spec.base_collage.col_sig XJ))
      = Spec.base_saturate.key_lookup Sym_eq_dec f
        (Spec.base_sig.sig_syms (Spec.base_collage.col_sig IC)).

  (* po_fks has, at every row of entity en, a row of entity en' for
     each foreign key en -> en' of T. *)
  Definition fks_ok : Prop :=
    forall k en en' r al,
      Spec.base_saturate.key_lookup Fk2_eq_dec k (Spec.base_collage.col_fks XJ) = Some (en, en') ->
      fst r = en -> prow r = Some al ->
      exists l r' al', Spec.base_saturate.key_lookup keq r (Spec.pi_inst.po_fks o) = Some l
        /\ Spec.base_saturate.key_lookup Fk2_eq_dec k l = Some r'
        /\ fst r' = en' /\ prow r' = Some al'.

  (* po_atts has, at every row of entity en, a term of I of type ty for
     each attribute en -> ty of T. *)
  Definition atts_ok : Prop :=
    forall a en ty r al,
      Spec.base_saturate.key_lookup Att2_eq_dec a (Spec.base_collage.col_atts XJ) = Some (en, ty) ->
      fst r = en -> prow r = Some al ->
      exists l w D, Spec.base_saturate.key_lookup keq r (Spec.pi_inst.po_atts o) = Some l
        /\ Spec.base_saturate.key_lookup Att2_eq_dec a l = Some w
        /\ ACC D /\ SOD D [] w = Some (inl ty).

  Lemma same_refl_tm D (w : tmI) ty : ACC D -> SOD D [] w = Some (inl ty) ->
    same (inl ty) (Spec.pi_universal.pv_tm w) (Spec.pi_universal.pv_tm w).
  Proof.
    intros HA Hs. exists D. split; [exact HA|]. split; [exact Hs|]. split; [exact Hs|].
    eapply Spec.base_decide_sound.pv_refl; [exact (cd_nil D)|exact Hs].
  Qed.

  Section Part1.
    Hypothesis Hg : h_gens_ok.
    Hypothesis Hk : h_sks_ok.
    Hypothesis Ho : objs_ok.
    Hypothesis Hy : syms_ok.
    Hypothesis Hf : fks_ok.
    Hypothesis Ha : atts_ok.

    Lemma part1_list : forall c rho rho' (args : list tmJ) tys,
      Forall (fun t => forall s, SOJ c t = Some s -> holds s rho rho' t t) args ->
      Forall2 (fun u s0 => SOJ c u = Some s0) args (map inl tys) ->
      exists ws ws' D, ev_list rho args = Some ws /\ ev_list rho' args = Some ws' /\ ACC D
        /\ Forall2 (fun w s0 => SOD D [] w = Some s0) ws (map inl tys)
        /\ Forall2 (fun w s0 => SOD D [] w = Some s0) ws' (map inl tys)
        /\ PAD D [] ws ws'.
    Proof.
      intros c rho rho' args. induction args as [|t ts IH]; intros tys HF H2.
      - destruct tys; [|inversion H2]. exists [], [], []. cbn.
        split; [reflexivity|]. split; [reflexivity|]. split; [intros p []|].
        split; [constructor|]. split; [constructor|]. apply Spec.base_decide_sound.pa_nil.
      - destruct tys as [|ty0 tys]; [inversion H2|].
        inversion H2 as [|? ? ? ? Ht Hts]; subst. inversion HF as [|? ? Ht' HF']; subst.
        destruct (Ht' _ Ht) as [a [b [Ea [Eb Sab]]]].
        destruct a as [?|w]; [destruct b; destruct Sab|].
        destruct b as [?|w']; [destruct Sab|].
        destruct Sab as (D1 & HA1 & S1 & S1' & P1).
        destruct (IH tys HF' Hts) as (ws & ws' & D2 & E1 & E2 & HA2 & F1 & F2 & P2).
        exists (w :: ws), (w' :: ws'), (D1 ++ D2). cbn [ev_list].
        rewrite Ea, E1, Eb, E2. split; [reflexivity|]. split; [reflexivity|].
        split; [exact (acc_app _ _ HA1 HA2)|].
        split; [constructor; [exact (sod_mono _ _ _ _ _ (incl_l _ _) S1)|]|].
        { eapply Forall2_impl; [|exact F1]. intros x s0 Hx.
          exact (sod_mono _ _ _ _ _ (incl_r _ _) Hx). }
        split; [constructor; [exact (sod_mono _ _ _ _ _ (incl_l _ _) S1')|]|].
        { eapply Forall2_impl; [|exact F2]. intros x s0 Hx.
          exact (sod_mono _ _ _ _ _ (incl_r _ _) Hx). }
        apply Spec.base_decide_sound.pa_cons.
        + exact (pvd_mono _ _ _ _ _ (incl_l _ _) P1).
        + exact (pad_mono _ _ _ _ _ (incl_r _ _) P2).
    Qed.

    Lemma part1 : model_part1.
    Proof.
      intros c t s rho rho' Hcd Hs Hv. revert s Hs.
      refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 GenJ SkJ Obj
        (fun t => forall s, SOJ c t = Some s -> holds s rho rho' t t)
        _ _ _ _ _ _ _ t).
      - intros x s Hs. exists (rho x), (rho' x). cbn [ev]. split; [reflexivity|].
        split; [reflexivity|]. exact (Hv x s Hs).
      - intros f args HF s Hs.
        destruct (soj_sym c f args s Hs) as (tys & ty & Hl & -> & H2).
        destruct (part1_list c rho rho' args tys HF H2)
          as (ws & ws' & D & E1 & E2 & HA & F1 & F2 & P).
        exists (Spec.pi_universal.pv_tm (t_sym f ws)), (Spec.pi_universal.pv_tm (t_sym f ws')).
        rewrite !ev_sym, E1, E2. split; [reflexivity|]. split; [reflexivity|].
        rewrite (Hy f) in Hl.
        pose proof (sod_sym D f tys ty ws Hl F1) as S1.
        pose proof (sod_sym D f tys ty ws' Hl F2) as S2.
        exists D. split; [exact HA|]. split; [exact S1|]. split; [exact S2|].
        eapply Spec.base_decide_sound.pv_sym; [exact (cd_nil D)|exact P|exact S1|exact S2].
      - intros a u IH s Hs.
        destruct (soj_att c a u s Hs) as (en & ty & Hl & -> & Hu).
        destruct (IH _ Hu) as [x [y [Ex [Ey Sxy]]]].
        destruct x as [r|?]; [|destruct y; destruct Sxy].
        destruct y as [r'|?]; [|destruct Sxy].
        destruct Sxy as (<- & Hfst & al & Hal).
        destruct (Ha a en ty r al Hl Hfst Hal) as (l & w & D & E1 & E2 & HA & Sw).
        exists (Spec.pi_universal.pv_tm w), (Spec.pi_universal.pv_tm w).
        cbn [ev]. rewrite Ex, Ey, E1, E2. split; [reflexivity|]. split; [reflexivity|].
        exact (same_refl_tm D w ty HA Sw).
      - intros k u IH s Hs.
        destruct (soj_fk c k u s Hs) as (en & en' & Hl & -> & Hu).
        destruct (IH _ Hu) as [x [y [Ex [Ey Sxy]]]].
        destruct x as [r|?]; [|destruct y; destruct Sxy].
        destruct y as [r'|?]; [|destruct Sxy].
        destruct Sxy as (<- & Hfst & al & Hal).
        destruct (Hf k en en' r al Hl Hfst Hal) as (l & r2 & al' & E1 & E2 & Hfst' & Hal').
        exists (Spec.pi_universal.pv_row r2), (Spec.pi_universal.pv_row r2).
        cbn [ev]. rewrite Ex, Ey, E1, E2. split; [reflexivity|]. split; [reflexivity|].
        cbn [same]. split; [reflexivity|]. split; [exact Hfst'|]. exists al'. exact Hal'.
      - intros g s Hs.
        destruct (soj_gen c g s Hs) as (en & Hl & ->).
        destruct (Hg g en Hl) as (j & al & E & Hal).
        exists (Spec.pi_universal.pv_row (en, j)), (Spec.pi_universal.pv_row (en, j)).
        cbn [ev]. rewrite E. split; [reflexivity|]. split; [reflexivity|].
        cbn [same]. split; [reflexivity|]. split; [reflexivity|]. exists al. exact Hal.
      - intros g s Hs.
        destruct (soj_sk c g s Hs) as (ty & Hl & ->).
        destruct (Hk g ty Hl) as (u & D & E & HA & Su).
        exists (Spec.pi_universal.pv_tm u), (Spec.pi_universal.pv_tm u).
        cbn [ev]. rewrite E. split; [reflexivity|]. split; [reflexivity|].
        exact (same_refl_tm D u ty HA Su).
      - intros x ty s Hs.
        destruct (soj_obj c x ty s Hs) as [-> Hin].
        exists (Spec.pi_universal.pv_tm (t_obj x ty)), (Spec.pi_universal.pv_tm (t_obj x ty)).
        cbn [ev]. split; [reflexivity|]. split; [reflexivity|].
        apply (same_refl_tm [(x, ty)]).
        + intros p [<-|[]]. exact (Ho x ty Hin).
        + apply sod_obj. left. reflexivity.
    Qed.

  End Part1.

  (* ---------------------------------------------------------------- *)
  (* pu_eval results are ev results.                                  *)
  (* ---------------------------------------------------------------- *)

  Lemma ev_of_pev : forall (t : tmJ) rho v,
    PEV t = Spec.pi_universal.pu_ok v -> ev rho t = Some v.
  Proof.
    intros t rho. revert t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 GenJ SkJ Obj
      (fun t => forall v, PEV t = Spec.pi_universal.pu_ok v -> ev rho t = Some v)
      _ _ _ _ _ _ _).
    - intros x v E. discriminate E.
    - intros f args HF v E. rewrite ev_sym. cbn [Spec.pi_universal.pu_eval] in E.
      match type of E with match ?a with _ => _ end = _ =>
        destruct a as [ws|w] eqn:Ea; [|discriminate] end.
      injection E as <-.
      assert (Hl : ev_list rho args = Some ws).
      { revert ws Ea. induction args as [|u us IH]; intros ws Ea.
        - injection Ea as <-. reflexivity.
        - inversion HF as [|u0 us0 Hu Hus]; subst. cbn [ev_list].
          destruct (PEV u) as [[r|w]|w] eqn:Eu; try discriminate.
          first [rewrite (Hu _ Eu) | rewrite (Hu _ eq_refl)].
          match type of Ea with match ?a with _ => _ end = _ =>
            destruct a as [ws'|w'] eqn:Eus; [|discriminate] end.
          injection Ea as <-.
          first [rewrite (IH Hus ws' Eus) | rewrite (IH Hus ws' eq_refl)]. reflexivity. }
      rewrite Hl. reflexivity.
    - intros a u IH v E. cbn [Spec.pi_universal.pu_eval] in E. cbn [ev].
      destruct (PEV u) as [[r|w]|w] eqn:Eu; try discriminate.
      first [rewrite (IH _ Eu) | rewrite (IH _ eq_refl)].
      destruct (Spec.base_saturate.key_lookup keq r (Spec.pi_inst.po_atts o)); [|discriminate].
      destruct (Spec.base_saturate.key_lookup Att2_eq_dec a _); [|discriminate].
      first [exact E | (injection E as <-; reflexivity)].
    - intros k u IH v E. cbn [Spec.pi_universal.pu_eval] in E. cbn [ev].
      destruct (PEV u) as [[r|w]|w] eqn:Eu; try discriminate.
      first [rewrite (IH _ Eu) | rewrite (IH _ eq_refl)].
      destruct (Spec.base_saturate.key_lookup keq r (Spec.pi_inst.po_fks o)); [|discriminate].
      destruct (Spec.base_saturate.key_lookup Fk2_eq_dec k _); [|discriminate].
      first [exact E | (injection E as <-; reflexivity)].
    - intros g v E. cbn [Spec.pi_universal.pu_eval] in E. cbn [ev].
      destruct (Spec.base_saturate.key_lookup GenJ_eq_dec g _); [|discriminate].
      first [exact E | (injection E as <-; reflexivity)].
    - intros g v E. cbn [Spec.pi_universal.pu_eval] in E. cbn [ev].
      destruct (Spec.base_saturate.key_lookup SkJ_eq_dec g _); [|discriminate].
      first [exact E | (injection E as <-; reflexivity)].
    - intros x ty v E. cbn [Spec.pi_universal.pu_eval] in E. cbn [ev]. first [exact E | (injection E as <-; reflexivity)].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* From pun_val_same, with sorts, to same.                          *)
  (* ---------------------------------------------------------------- *)

  Lemma acc_vals (ts : list tmI) :
    ACC (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
           (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig IC)) ts).
  Proof.
    intros p Hp. unfold Spec.pi_universal.pu_term_values in Hp.
    apply filter_In in Hp. exact (proj2 Hp).
  Qed.

  Lemma same_of_pun : forall s a b, same s a a -> same s b b ->
    Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      IP a b -> same s a b.
  Proof.
    intros [ty|en] [r|u] [r'|u']; cbn [same]; try tauto.
    - intros (D1 & HA1 & S1 & _) (D2 & HA2 & S2 & _) (js & HAj & Hp).
      unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with in Hp.
      rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof) in Hp.
      set (D3 := js ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
                   (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig IC)) [u; u']) in *.
      assert (HA3 : ACC D3) by (apply acc_app; [exact HAj|apply acc_vals]).
      exists (D1 ++ D2 ++ D3).
      assert (I1 : incl D1 (D1 ++ D2 ++ D3)) by apply incl_l.
      assert (I2 : incl D2 (D1 ++ D2 ++ D3))
        by (intros p Hq; apply in_or_app; right; apply in_or_app; left; exact Hq).
      assert (I3 : incl D3 (D1 ++ D2 ++ D3))
        by (intros p Hq; apply in_or_app; right; apply in_or_app; right; exact Hq).
      split; [exact (acc_app _ _ HA1 (acc_app _ _ HA2 HA3))|].
      split; [exact (sod_mono _ _ _ _ _ I1 S1)|].
      split; [exact (sod_mono _ _ _ _ _ I2 S2)|].
      exact (pvd_mono _ _ _ _ _ I3 Hp).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Schema terms of T: pfs_eval is ev with x bound to the row.       *)
  (* ---------------------------------------------------------------- *)

  Local Notation tmT := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Notation PFS x r := (Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec o x r).
  Local Notation LIFT := (Spec.base_collage.col_sch_lift (Gen := GenJ) (Sk := SkJ)
    (V := V) (Ty := Ty) (Sym := Sym) (Fk := Fk2) (Att := Att2) (Obj := Obj)).

  Lemma lift_sym f (args : list tmT) : LIFT (t_sym f args) = t_sym f (map LIFT args).
  Proof.
    reflexivity.
  Qed.

  Lemma bridge x r rho : rho x = Spec.pi_universal.pv_row r ->
    forall (u : tmT) a, PFS x r u = Spec.pi_universal.pu_ok a -> ev rho (LIFT u) = Some a.
  Proof.
    intros Hx.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
      (fun u => forall a, PFS x r u = Spec.pi_universal.pu_ok a -> ev rho (LIFT u) = Some a)
      _ _ _ _ _ _ _).
    - intros y a E. cbn in E. destruct (V_eq_dec y x) as [->|N]; [|discriminate].
      injection E as <-. cbn. rewrite Hx. reflexivity.
    - intros f args HF a E. rewrite lift_sym, ev_sym. cbn [Spec.pi_fk_sound.pfs_eval] in E.
      match type of E with match ?q with _ => _ end = _ =>
        destruct q as [ws|w] eqn:Ea; [|discriminate] end.
      injection E as <-.
      assert (Hl : ev_list rho (map LIFT args) = Some ws).
      { revert ws Ea. induction args as [|u us IH]; intros ws Ea.
        - injection Ea as <-. reflexivity.
        - inversion HF as [|u0 us0 Hu Hus]; subst. cbn [ev_list map].
          destruct (PFS x r u) as [[r0|w]|w] eqn:Eu; try discriminate.
          first [rewrite (Hu _ Eu) | rewrite (Hu _ eq_refl)].
          match type of Ea with match ?q with _ => _ end = _ =>
            destruct q as [ws'|w'] eqn:Eus; [|discriminate] end.
          injection Ea as <-.
          first [rewrite (IH Hus ws' Eus) | rewrite (IH Hus ws' eq_refl)]. reflexivity. }
      rewrite Hl. reflexivity.
    - intros at' u IH a E. cbn [Spec.pi_fk_sound.pfs_eval] in E.
      cbn [Spec.base_collage.col_sch_lift ev].
      destruct (PFS x r u) as [[r0|w]|w] eqn:Eu; try discriminate.
      first [rewrite (IH _ Eu) | rewrite (IH _ eq_refl)].
      destruct (Spec.base_saturate.key_lookup keq r0 (Spec.pi_inst.po_atts o)); [|discriminate].
      destruct (Spec.base_saturate.key_lookup Att2_eq_dec at' _); [|discriminate].
      first [exact E | (injection E as <-; reflexivity)].
    - intros k u IH a E. cbn [Spec.pi_fk_sound.pfs_eval] in E.
      cbn [Spec.base_collage.col_sch_lift ev].
      destruct (PFS x r u) as [[r0|w]|w] eqn:Eu; try discriminate.
      first [rewrite (IH _ Eu) | rewrite (IH _ eq_refl)].
      destruct (Spec.base_saturate.key_lookup keq r0 (Spec.pi_inst.po_fks o)); [|discriminate].
      destruct (Spec.base_saturate.key_lookup Fk2_eq_dec k _); [|discriminate].
      first [exact E | (injection E as <-; reflexivity)].
    - intros g. destruct g.
    - intros g. destruct g.
    - intros c ty a E. cbn in E. cbn. first [exact E | (injection E as <-; reflexivity)].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The axioms (model_part2).                                        *)
  (* ---------------------------------------------------------------- *)

  (* Every equation of J holds under h (pun_hom_valid, third part). *)
  Definition ieqs_ok : Prop :=
    forall e, In e (Spec.base_instance.inst_eqs JP) ->
    exists a b, PEV (Spec.base_instance.ieq_lhs e) = Spec.pi_universal.pu_ok a
      /\ PEV (Spec.base_instance.ieq_rhs e) = Spec.pi_universal.pu_ok b
      /\ Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           IP a b.

  (* Every equation of T holds at every row (pi_fk_sound, read at
     pic_eq strength). *)
  Definition schs_ok : Prop :=
    forall e j al, In e (Spec.base_schema.sch_eqs (Spec.base_instance.inst_sch JP)) ->
      prow (Spec.base_schema.sch_eq_en e, j) = Some al ->
    exists a b,
      PFS (Spec.base_schema.sch_eq_var e) (Spec.base_schema.sch_eq_en e, j)
        (Spec.base_schema.sch_eq_lhs e) = Spec.pi_universal.pu_ok a
      /\ PFS (Spec.base_schema.sch_eq_var e) (Spec.base_schema.sch_eq_en e, j)
        (Spec.base_schema.sch_eq_rhs e) = Spec.pi_universal.pu_ok b
      /\ Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           IP a b.

  (* Every typeside equation holds (the typeside case of model_part2). *)
  Definition tss_ok : Prop :=
    forall e, In e (Spec.base_typeside.ts_eqs
                      (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch JP))) ->
    forall (s : Ty + En2) (rho rho' : V -> val),
      let c := Spec.base_collage.ts_ctx_to_col (En := En2) (Spec.base_typeside.ts_eq_ctx e) in
      let l := Spec.base_collage.col_ts_lift (Fk := Fk2) (Att := Att2) (Gen := GenJ) (Sk := SkJ)
                 (Spec.base_typeside.ts_eq_lhs e) in
      let r := Spec.base_collage.col_ts_lift (Fk := Fk2) (Att := Att2) (Gen := GenJ) (Sk := SkJ)
                 (Spec.base_typeside.ts_eq_rhs e) in
      CDJ c -> SOJ c l = Some s -> SOJ c r = Some s -> vs c rho rho' ->
      holds s rho rho' l r.

  Lemma kbeJ : Spec.base_decide_free.kb_eqs thJ
    = map (Spec.base_collage.col_eq_to_kb) (Spec.base_collage.col_eqs XJ).
  Proof.
    unfold Spec.base_saturate_correct.col_theory.
    rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof). reflexivity.
  Qed.

  Section Part2.
    Hypothesis P1 : model_part1.
    Hypothesis Hi : ieqs_ok.
    Hypothesis Hs : schs_ok.
    Hypothesis Ht : tss_ok.

    Lemma holds_self s rho c (t : tmJ) v : CDJ c -> SOJ c t = Some s ->
      vs c rho rho -> ev rho t = Some v -> same s v v.
    Proof.
      intros Hc Hst Hv E. destruct (P1 c t s rho rho Hc Hst Hv) as [a [b [Ea [Eb S]]]].
      rewrite E in Ea, Eb. injection Ea as <-. injection Eb as <-. exact S.
    Qed.

    Lemma part2 : model_part2.
    Proof.
      intros c l r s rho rho' Hin Hc Hl Hr Hv.
      rewrite kbeJ in Hin. apply in_map_iff in Hin. destruct Hin as [e [Ee Hin]].
      cbn [Spec.pi_inst.pi_declare Spec.base_collage.col_eqs Spec.base_collage.inst_collage
           Spec.base_collage.sch_collage] in Hin.
      apply in_app_or in Hin. destruct Hin as [Hin|Hin].
      - apply in_app_or in Hin. destruct Hin as [Hin|Hin].
        + apply in_app_or in Hin. destruct Hin as [Hin|Hin].
          * (* schema equation *)
            apply in_map_iff in Hin. destruct Hin as [se [<- Hse]].
            unfold Spec.base_collage.col_eq_to_kb, Spec.base_collage.sch_eq_to_col in Ee.
            cbn in Ee. injection Ee as <- <- <-.
            set (x := Spec.base_schema.sch_eq_var se) in *.
            set (en := Spec.base_schema.sch_eq_en se) in *.
            assert (Hx : SOJ [(x, inr en)] (t_var x) = Some (inr en)).
            { rewrite soj_eq. cbn. destruct (V_eq_dec x x) as [_|N]; [reflexivity|].
              exfalso. apply N. reflexivity. }
            pose proof (Hv x _ Hx) as Sx.
            destruct (rho x) as [rr|?] eqn:Erx; [|destruct (rho' x); destruct Sx].
            destruct (rho' x) as [rr'|?] eqn:Erx'; [|destruct Sx].
            destruct Sx as (<- & Hfst & al & Hal).
            destruct rr as [en0 j]. cbn in Hfst. subst en0.
            destruct (Hs se j al Hse Hal) as (a & b & Ea & Eb & Sab).
            pose proof (bridge x _ rho Erx _ a Ea) as Ea'.
            pose proof (bridge x _ rho' Erx' _ b Eb) as Eb'.
            exists a, b. split; [exact Ea'|]. split; [exact Eb'|].
            apply same_of_pun; [| |exact Sab].
            -- exact (holds_self s rho _ _ a Hc Hl (vs_l _ _ _ Hv) Ea').
            -- exact (holds_self s rho' _ _ b Hc Hr (vs_r _ _ _ Hv) Eb').
          * (* typeside equation *)
            apply in_map_iff in Hin. destruct Hin as [te [<- Hte]].
            unfold Spec.base_collage.col_eq_to_kb, Spec.base_collage.ts_eq_to_col in Ee.
            cbn in Ee. injection Ee as <- <- <-.
            exact (Ht te Hte s rho rho' Hc Hl Hr Hv).
        + (* equation of J *)
          apply in_map_iff in Hin. destruct Hin as [ie [<- Hie]].
          unfold Spec.base_collage.col_eq_to_kb, Spec.base_collage.inst_eq_to_col in Ee.
          cbn in Ee. injection Ee as <- <- <-.
          destruct (Hi ie Hie) as (a & b & Ea & Eb & Sab).
          pose proof (ev_of_pev _ rho a Ea) as Ea'.
          pose proof (ev_of_pev _ rho' b Eb) as Eb'.
          exists a, b. split; [exact Ea'|]. split; [exact Eb'|].
          apply same_of_pun; [| |exact Sab].
          * exact (holds_self s rho _ _ a Hc Hl (vs_l _ _ _ Hv) Ea').
          * exact (holds_self s rho' _ _ b Hc Hr (vs_r _ _ _ Hv) Eb').
      - (* a declared value: o = o *)
        apply in_map_iff in Hin. destruct Hin as [p [<- _]].
        unfold Spec.base_collage.col_eq_to_kb in Ee. cbn in Ee. injection Ee as <- <- <-.
        exact (P1 _ _ s rho rho' Hc Hl Hv).
    Qed.

  End Part2.

  (* ---------------------------------------------------------------- *)
  (* The combined conditional soundness theorem.                      *)
  (* ---------------------------------------------------------------- *)

  Theorem eval_sound_conditional :
    h_gens_ok -> h_sks_ok -> objs_ok -> syms_ok -> fks_ok -> atts_ok ->
    ieqs_ok -> schs_ok -> tss_ok ->
    forall (u v : tmJ), PVJ [] u v ->
    exists a b, PEV u = Spec.pi_universal.pu_ok a /\ PEV v = Spec.pi_universal.pu_ok b /\
      Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        IP a b.
  Proof.
    intros Hg Hk Ho Hy Hf Ha Hi Hs Ht u v H.
    pose proof (part1 Hg Hk Ho Hy Hf Ha) as P1.
    pose proof (part2 P1 Hi Hs Ht) as P2.
    destruct (eval_sound_of_model P1 P2 u v H) as (s & a & b & _ & _ & Ea & Eb & S).
    exists a, b. split; [exact Ea|]. split; [exact Eb|]. exact (same_pun s a b S).
  Qed.

  (* ieqs_ok is the third part of pun_hom_valid. *)
  Lemma ieqs_of_hom :
    Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP h ->
    ieqs_ok.
  Proof. intros (_ & _ & H3). exact H3. Qed.

  (* ---------------------------------------------------------------- *)
  (* Discharging the hypotheses from the setting.                     *)
  (* ---------------------------------------------------------------- *)

  Lemma kl_maps_to {K X : Type} (d : forall x y : K, {x = y} + {x <> y})
      (l : list (K * X)) k v :
    Spec.base_saturate.key_lookup d k l = Some v -> Spec.base_term_type.maps_to l k v.
  Proof.
    induction l as [|[k' v'] l IH]; cbn; [discriminate|].
    destruct (d k k') as [<-|Hne].
    - intros E. injection E as <-. exists [], l. split; [reflexivity|].
      intros w Hw. destruct Hw.
    - intros E. destruct (IH E) as (l1 & l2 & -> & Hn).
      exists ((k', v') :: l1), l2. split; [reflexivity|].
      intros w [Hw|Hw]; [injection Hw as -> _; exact (Hne eq_refl)|exact (Hn w Hw)].
  Qed.

  Lemma mem_of_in (x : Ty) l : In x l -> Spec.base_term_type.mem_dec Ty_eq_dec x l = true.
  Proof.
    induction l as [|y l IH]; cbn; [intros []|].
    intros [E|H]; destruct (Ty_eq_dec x y) as [_|n]; try reflexivity;
      [exfalso; exact (n (eq_sym E)) | exact (IH H)].
  Qed.

  Lemma acc_of sorts (p : Obj * Ty) c :
    Spec.base_term_type.maps_to java_tys (snd p) c -> obj_test c (fst p) = Spec.base_term_type.obj_ok ->
    In (snd p) sorts ->
    Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec sorts p = true.
  Proof.
    intros Hc Ho Hs. unfold Spec.pi_universal.pu_obj_accepted.
    rewrite (mem_of_in _ _ Hs), (Proofs.base_term_type.maps_to_lookup Ty_eq_dec _ _ _ Hc), Ho.
    reflexivity.
  Qed.

  Lemma kl_forall2 {K A B : Type} (d : forall x y : K, {x = y} + {x <> y})
      (R : K * A -> K * B -> Prop) xs ys k v :
    Forall2 R xs ys -> (forall p c, R p c -> fst c = fst p) ->
    Spec.base_saturate.key_lookup d k xs = Some v ->
    exists w, Spec.base_saturate.key_lookup d k ys = Some w /\ R (k, v) (k, w).
  Proof.
    intros H Hf. induction H as [|[k0 v0] [k1 w1] xs ys Hr _ IH]; cbn; [discriminate|].
    pose proof (Hf _ _ Hr) as E. cbn in E. subst k1.
    destruct (d k k0) as [<-|_].
    - intros E. injection E as <-. exists w1. split; [reflexivity|exact Hr].
    - exact IH.
  Qed.

  Lemma kl_from {K E X : Type} (dec : forall x y : K, {x = y} + {x <> y})
      (edec : forall x y : E, {x = y} + {x <> y})
      (k : K) (t : E) (t1 : X) (L : list (K * (E * X))) :
    Spec.base_saturate.key_lookup dec k L = Some (t, t1) ->
    Spec.base_saturate.key_lookup dec k
      (map (fun p => (fst p, snd (snd p)))
         (filter (fun p => if edec (fst (snd p)) t then true else false) L))
    = Some t1.
  Proof.
    induction L as [|[k0 [s d]] L IH]; intro H; [discriminate H|].
    cbn [Spec.base_saturate.key_lookup] in H. cbn [filter fst snd].
    destruct (dec k k0) as [<-|Hne].
    - injection H as -> ->. destruct (edec t t) as [_|C]; [|contradiction].
      cbn [map fst snd Spec.base_saturate.key_lookup].
      destruct (dec k k) as [_|C]; [reflexivity|contradiction].
    - destruct (edec s t).
      + cbn [map fst snd Spec.base_saturate.key_lookup].
        destruct (dec k k0) as [C|_]; [contradiction|]. exact (IH H).
      + exact (IH H).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Typeside equations (tss_ok).                                     *)
  (* ---------------------------------------------------------------- *)

  Local Notation tsT := (Spec.base_typeside.ts_term V Ty Sym Obj).
  Local Notation LJ t := (Spec.base_collage.col_ts_lift (Fk := Fk2) (Att := Att2) (Gen := GenJ) (Sk := SkJ) t).
  Local Notation LI t := (Spec.base_collage.col_ts_lift (Fk := Fk1) (Att := Att1) (Gen := Gen) (Sk := Sk) t).
  Local Notation CJ c0 := (Spec.base_collage.ts_ctx_to_col (En := En2) c0).
  Local Notation CI c0 := (Spec.base_collage.ts_ctx_to_col (En := En1) c0).

  Fixpoint tlk (x : V) (c0 : list (V * Ty)) : option Ty :=
    match c0 with
    | [] => None
    | (y, ty) :: c' => if V_eq_dec x y then Some ty else tlk x c'
    end.

  Lemma soj_var c0 x : SOJ (CJ c0) (t_var x) = option_map inl (tlk x c0).
  Proof.
    unfold Spec.base_decide_sound.sort_of. cbn [Spec.base_decide_cong.kb_sort].
    induction c0 as [|[y ty] c0 IH]; cbn; [reflexivity|].
    destruct (V_eq_dec x y); [reflexivity|exact IH].
  Qed.

  Lemma sod_var D c0 x : SOD D (CI c0) (t_var x) = option_map inl (tlk x c0).
  Proof.
    unfold Spec.base_decide_sound.sort_of. cbn [Spec.base_decide_cong.kb_sort].
    induction c0 as [|[y ty] c0 IH]; cbn; [reflexivity|].
    destruct (V_eq_dec x y); [reflexivity|exact IH].
  Qed.

  Lemma sod_var_nil D x : SOD D [] (t_var x) = None.
  Proof. reflexivity. Qed.

  Lemma tm_subst_symI : forall (sigma : V -> tmI) f (args : list tmI),
    Spec.base_decide_sound.tm_subst sigma (t_sym f args)
    = t_sym f (map (Spec.base_decide_sound.tm_subst sigma) args).
  Proof.
    intros sigma f args. cbn [Spec.base_decide_sound.tm_subst]. f_equal.
    all: induction args as [|u us IH]; [reflexivity|]; cbn; f_equal; exact IH.
  Qed.

  Definition sg (c0 : list (V * Ty)) (rho : V -> val) (x : V) : tmI :=
    match tlk x c0 with
    | Some _ => match rho x with Spec.pi_universal.pv_tm a => a | _ => t_var x end
    | None => t_var x
    end.

  Lemma ev_lift c0 rho :
    (forall x ty, tlk x c0 = Some ty -> exists a, rho x = Spec.pi_universal.pv_tm a) ->
    forall t : tsT, SOJ (CJ c0) (LJ t) <> None ->
    ev rho (LJ t) = Some (Spec.pi_universal.pv_tm
                           (Spec.base_decide_sound.tm_subst (sg c0 rho) (LI t))).
  Proof.
    intros Hex.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
      Empty_set Obj (fun t => SOJ (CJ c0) (LJ t) <> None ->
        ev rho (LJ t) = Some (Spec.pi_universal.pv_tm
                           (Spec.base_decide_sound.tm_subst (sg c0 rho) (LI t))))
      _ _ _ _ _ _ _).
    - intros x H. cbn [Spec.base_collage.col_ts_lift] in H |- *.
      rewrite soj_var in H.
      destruct (tlk x c0) as [ty|] eqn:E; [|cbn in H; congruence].
      destruct (Hex x ty E) as (a & Ea).
      cbn [ev Spec.base_decide_sound.tm_subst]. unfold sg. rewrite E, Ea. reflexivity.
    - intros f args HF H. cbn [Spec.base_collage.col_ts_lift] in H |- *.
      rewrite tm_subst_symI, ev_sym.
      pose proof (so_sym_args _ f _ H) as Ha.
      assert (E : ev_list rho (map (Spec.base_collage.col_ts_lift (Fk := Fk2) (Att := Att2) (Gen := GenJ) (Sk := SkJ)) args)
                  = Some (map (Spec.base_decide_sound.tm_subst (sg c0 rho))
                              (map (Spec.base_collage.col_ts_lift (Fk := Fk1) (Att := Att1) (Gen := Gen) (Sk := Sk)) args))).
      { clear H. induction args as [|u us IH]; [reflexivity|].
        inversion HF as [|u0 us0 Hu Hus]; subst.
        cbn [map ev_list]. rewrite (Hu (Ha _ (or_introl eq_refl))).
        rewrite IH; [reflexivity|exact Hus|].
        intros w Hw. exact (Ha w (or_intror Hw)). }
      rewrite E. reflexivity.
    - intros [].
    - intros [].
    - intros [].
    - intros [].
    - intros x ty _. reflexivity.
  Qed.

  Lemma refl_sort D c0 (sigma : V -> tmI) :
    (forall x s', SOD D [] (sigma x) = Some s' -> option_map inl (tlk x c0) = Some s') ->
    forall (t : tsT) s, SOD D [] (Spec.base_decide_sound.tm_subst sigma (LI t)) = Some s ->
    SOD D (CI c0) (LI t) = Some s.
  Proof.
    intros Hx.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
      Empty_set Obj (fun t => forall s,
        SOD D [] (Spec.base_decide_sound.tm_subst sigma (LI t)) = Some s ->
        SOD D (CI c0) (LI t) = Some s)
      _ _ _ _ _ _ _).
    - intros x s H. cbn [Spec.base_collage.col_ts_lift Spec.base_decide_sound.tm_subst] in H |- *.
      rewrite sod_var. exact (Hx x s H).
    - intros f args HF s H. cbn [Spec.base_collage.col_ts_lift] in H |- *.
      rewrite tm_subst_symI in H. unfold Spec.base_decide_sound.sort_of in H |- *.
      apply (Proofs.base_inst_model_sound_lookup.ks_sym_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec) in H.
      apply (Proofs.base_inst_model_sound_lookup.ks_sym_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec).
      destruct H as [ss [H1 H2]]. exists ss. split; [exact H1|].
      clear H1. revert ss H2. induction args as [|u us IH]; intros ss H2.
      + inversion H2. constructor.
      + inversion HF as [|u0 us0 Hu Hus]; subst.
        cbn [map] in H2. inversion H2 as [|a0 s0 l0 ss0 Ha0 Hl0]; subst.
        cbn [map]. constructor; [exact (Hu _ Ha0)|exact (IH Hus _ Hl0)].
    - intros [].
    - intros [].
    - intros [].
    - intros [].
    - intros x ty s H. cbn [Spec.base_collage.col_ts_lift Spec.base_decide_sound.tm_subst] in H |- *.
      unfold Spec.base_decide_sound.sort_of in H |- *.
      apply (Proofs.base_inst_model_sound_lookup.ks_obj_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec) in H.
      apply (Proofs.base_inst_model_sound_lookup.ks_obj_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec).
      exact H.
  Qed.

  Lemma tlk_in x c0 ty : tlk x c0 = Some ty -> In x (map fst c0).
  Proof.
    induction c0 as [|[y t0] c0 IH]; cbn; [discriminate|].
    destruct (V_eq_dec x y) as [<-|_]; [intros _; left; reflexivity|].
    intros H. right. exact (IH H).
  Qed.

  Lemma vars_D c0 rho :
    (forall x ty, tlk x c0 = Some ty -> same (inl ty) (rho x) (rho x)) ->
    exists D, ACC D /\ forall x ty, tlk x c0 = Some ty -> SOD D [] (sg c0 rho x) = Some (inl ty).
  Proof.
    intros H.
    assert (G : forall L, exists D, ACC D /\ forall x ty, In x L -> tlk x c0 = Some ty ->
               SOD D [] (sg c0 rho x) = Some (inl ty)).
    { induction L as [|y L IH].
      - exists []. split; [intros p []|]. intros x ty [].
      - destruct IH as (D0 & A0 & H0).
        destruct (tlk y c0) as [ty0|] eqn:Ey.
        + pose proof (H y ty0 Ey) as Sy.
          destruct (rho y) as [rr|a] eqn:Er; [cbn in Sy; contradiction|].
          destruct Sy as (Dy & Ay & Sa & _ & _).
          exists (Dy ++ D0). split; [exact (acc_app _ _ Ay A0)|].
          intros x ty [<-|Hx] Ex.
          * rewrite Ey in Ex. injection Ex as <-. unfold sg. rewrite Ey, Er.
            exact (sod_mono _ _ _ _ _ (incl_l _ _) Sa).
          * exact (sod_mono _ _ _ _ _ (incl_r _ _) (H0 x ty Hx Ex)).
        + exists D0. split; [exact A0|].
          intros x ty [<-|Hx] Ex; [rewrite Ey in Ex; discriminate|exact (H0 x ty Hx Ex)]. }
    destruct (G (map fst c0)) as (D & A & HD). exists D. split; [exact A|].
    intros x ty Ex. exact (HD x ty (tlk_in _ _ _ Ex) Ex).
  Qed.

  Lemma kbtys_inl {V0 Ty0 En0 Sym0 Fk0 Att0 Gen0 Sk0 Obj0 : Type}
      (C : Spec.base_collage.collage V0 Ty0 En0 Sym0 Fk0 Att0 Gen0 Sk0 Obj0) ty :
    In (inl ty) (Spec.base_collage.kb_tys_of C) ->
    In ty (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig C)).
  Proof.
    unfold Spec.base_collage.kb_tys_of. intros H. apply in_app_or in H.
    destruct H as [H|H]; apply in_map_iff in H; destruct H as (z & E & Hz);
      [injection E as ->; exact Hz|discriminate E].
  Qed.

  Section Setting.
    Variable cls_enum : Cls -> option (list Obj).
    Variable fk_var : V.
    Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
    Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
    Variables fuel size : nat.
    Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
    Hypothesis Hset : Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      fk_var dI dY fuel size M IP o.
    Hypothesis Hsrc : List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)).
    Hypothesis Hdst : List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)).
    Hypothesis HJ : Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M.
    Hypothesis Hhom : Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP h.

    Lemma schs_of_fk : Spec.pi_fk_sound.pi_fk_sound -> schs_ok.
    Proof.
      intros Hfk e j al He Hr. rewrite HJ in He.
      destruct (Hfk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
                  cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  fk_var dI dY fuel size M IP o _ j al e Hset Hsrc Hdst Hr He eq_refl)
        as (a & b & E1 & E2 & S).
      exists a, b. split; [exact E1|]. split; [exact E2|].
      destruct a as [r|u]; destruct b as [r'|u']; cbn in S |- *; try exact S.
      eapply Proofs.pi_universal_nodup_base.pun_eqI_pic; [exact Hset|exact S].
    Qed.

    Lemma gens_of_hom : h_gens_ok.
    Proof.
      intros g en E. cbn in E.
      destruct Hhom as (H1 & _ & _).
      apply H1. apply (kl_maps_to GenJ_eq_dec). exact E.
    Qed.

    Lemma sks_of_hom : h_sks_ok.
    Proof.
      intros g ty E. cbn in E.
      destruct Hhom as (_ & H2 & _).
      destruct (H2 g ty (kl_maps_to SkJ_eq_dec _ _ _ E)) as (u & Hu & Hs).
      exists u, (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
           (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig IC)) [u]).
      split; [exact Hu|]. split; [apply acc_vals|].
      unfold Spec.pi_inst_complete.pic_sort, Spec.pi_universal.pu_sort_with,
        Spec.pi_universal.pu_th_with in Hs.
      rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof in Hs.
      exact Hs.
    Qed.

    Lemma syms_of_setting : syms_ok.
    Proof.
      intros f. cbn. rewrite HJ.
      destruct Hset as (_ & _ & Hts & _ & _ & HI & _).
      rewrite HI, Hts. reflexivity.
    Qed.


    Lemma fks_of_setting : fks_ok.
    Proof.
      intros k en en' [t j] al Hk Ht Hr. cbn [fst] in Ht. subst t.
      cbn in Hk. rewrite HJ in Hk.
      pose proof Hset as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hpi).
      unfold Spec.pi_universal.pu_row, Spec.pi_universal.pu_part in Hr. cbn [fst snd] in Hr.
      destruct (Spec.base_saturate.key_lookup En2_eq_dec en
                  (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o)))
        as [P|] eqn:HP; [|discriminate Hr].
      destruct (Proofs.pi_fk_path_comp_reduce.pfc_step_exists java_tys obj_test cls_enum
                  V_eq_dec Ty_eq_dec Sym_eq_dec
                  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o en j P al k en'
                  Hpi HP Hr Hk) as (l & j1 & Hl & Hk1).
      assert (Hsat : exists IT, Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                       Gen_eq_dec dI fuel IP = Spec.base_saturate.run_ok IT).
      { unfold Spec.pi_inst.pi_inst in Hpi.
        destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
          as [IT|w]; [exists IT; reflexivity | discriminate Hpi]. }
      destruct Hsat as (IT & HIT).
      destruct (Proofs.pi_fk_target_sound.pi_fk_target_sound_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                  java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o en j P al l k en' j1
                  HIT Hpi HP Hr Hl Hk1) as (_ & P' & beta & HP' & Hb & _).
      exists l, (en', j1), beta.
      split; [exact Hl|]. split; [exact Hk1|]. split; [reflexivity|].
      unfold Spec.pi_universal.pu_row, Spec.pi_universal.pu_part. cbn [fst snd].
      rewrite HP'. exact Hb.
    Qed.

    Lemma atts_of_setting : atts_ok.
    Proof.
      intros a en ty [t j] al Hk Ht Hr. cbn [fst] in Ht. subst t.
      cbn in Hk. rewrite HJ in Hk.
      pose proof Hset as (_ & _ & _ & _ & _ & Hsch & _ & HdI & _ & Hpi).
      destruct (Proofs.pi_fk_sound.pfs_row_entries V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                  java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o en j al Hpi Hdst Hr)
        as (P & fs & vs & HinP & HPen & Hnth & _ & _ & Hvs & Hmap).
      assert (Hlat : Spec.base_saturate.key_lookup Att2_eq_dec a
                (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec (Spec.base_mapping.map_dst M) en)
              = Some ty).
      { unfold Spec.base_talg.atts_from.
        apply (kl_from Att2_eq_dec En2_eq_dec a en ty).
        rewrite Proofs.pi_fk_path_comp_reduce.pfc_lookup_first_keys. exact Hk. }
      apply Proofs.pi_parts_by_prep.pi_map_forall2 in Hmap.
      destruct (kl_forall2 Att2_eq_dec _ _ _ a ty Hmap
                  (fun p c Hc => Proofs.pi_nodup_unique_match.pnu_att_one_key _ _ _ _ _ _ _ Hc)
                  Hlat) as (w & Hw & Hone).
      exists vs, w, (Spec.pi_inst.po_declared o ++
        Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
          (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig IC)) [w]).
      split; [exact Hvs|]. split; [exact Hw|]. split.
      { intros p Hp. apply in_app_or in Hp. destruct Hp as [Hp|Hp]; [|exact (acc_vals _ p Hp)].
        exact (Proofs.pi_declared_accepted.pi_declared_accepted_proof V Ty Sym En1
           Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
           V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           dI dY fuel size M IP o Hpi p Hp). }
      unfold Spec.pi_inst.pi_att_one in Hone. cbv zeta in Hone.
      destruct (Spec.base_saturate.sat_gen _ _ _ _) as [xg|] eqn:Hg; [|discriminate Hone].
      destruct (Spec.base_transform.tf_sk_img _ _ _) as [w'|] eqn:Hw'; [|discriminate Hone].
      injection Hone as <-. cbn [fst] in Hw'.
      destruct (Proofs.pi_parts_by_prep.pi_parts_by_prep_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  _ _ _ _ _ _ _ Hpi) as [Hfix _].
      destruct (Proofs.pi_parts_by_prep.forall2_in_r _ _ _ Hfix P HinP) as (t0 & _ & Ht0 & Hprep).
      rewrite <- Ht0, HPen in Hprep.
      destruct (Proofs.delta_null_types.delta_null_types_proof _ _ _ _ _ _ _ _ _ _ _ _ _
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hprep) as (_ & Hnull & _).
      assert (Hin : In (a, ty) (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec
                                  (Spec.base_mapping.map_dst M) en)).
      { apply Proofs.base_term_type.lk_some in Hlat.
        apply Proofs.base_term_type.maps_to_in in Hlat. exact Hlat. }

      destruct (Hnull xg a ty Hg Hin) as (Hm & _).
      apply Proofs.base_term_type.maps_to_in in Hm.
      destruct (Proofs.pi_img_sorted.pi_img_sorted_proof V Ty Sym En1 Fk1 Att1 En2
                  Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
                  Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o
                  P al _ ty HdI Hsch Hpi HinP (nth_error_In _ _ Hnth) Hm) as (w0 & Hw0 & Hs).
      rewrite Hw' in Hw0. injection Hw0 as <-.
      pose proof (Hs [w']) as Hs1.
      unfold Spec.pi_universal.pu_th_with in Hs1.
      rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof in Hs1.
      exact Hs1.
    Qed.

    Lemma tss_of_setting : model_part1 -> tss_ok.
    Proof.
      intros P1 e He s rho rho'. cbv zeta. intros Hc Hl Hr Hv.
      set (c0 := Spec.base_typeside.ts_eq_ctx e) in *.
      set (lt := Spec.base_typeside.ts_eq_lhs e) in *.
      set (rt := Spec.base_typeside.ts_eq_rhs e) in *.
      destruct (P1 _ _ s rho rho' Hc Hr Hv) as (b1 & b2 & Eb1 & Eb2 & Sb).
      pose proof (vs_l _ _ _ Hv) as Hvl.
      assert (Hrho : forall x ty, tlk x c0 = Some ty -> same (inl ty) (rho x) (rho x)).
      { intros x ty E. apply Hvl. rewrite soj_var, E. reflexivity. }
      assert (Hex : forall x ty, tlk x c0 = Some ty -> exists a, rho x = Spec.pi_universal.pv_tm a).
      { intros x ty E. pose proof (Hrho x ty E) as S.
        destruct (rho x) as [rr|a]; [cbn in S; contradiction|exists a; reflexivity]. }
      assert (Elv := ev_lift c0 rho Hex lt ltac:(rewrite Hl; discriminate)).
      assert (Erv := ev_lift c0 rho Hex rt ltac:(rewrite Hr; discriminate)).
      destruct (P1 _ _ s rho rho Hc Hl Hvl) as (a1 & a2 & Ea1 & Ea2 & Sa).
      rewrite Elv in Ea1, Ea2. injection Ea1 as <-. injection Ea2 as <-.
      destruct (P1 _ _ s rho rho Hc Hr Hvl) as (c1 & c2 & Ec1 & Ec2 & Sc).
      rewrite Erv in Ec1, Ec2, Eb1. injection Ec1 as <-. injection Ec2 as <-. injection Eb1 as <-.
      destruct s as [ty|en]; [|cbn in Sa; contradiction].
      destruct Sa as (D1 & A1 & S1 & _ & _).
      destruct Sc as (D2 & A2 & S2 & _ & _).
      destruct (vars_D c0 rho Hrho) as (D3 & A3 & S3).
      set (D := D1 ++ D2 ++ D3).
      assert (I1 : incl D1 D) by (apply incl_l).
      assert (I2 : incl D2 D) by (intros p Hp; apply incl_r; apply incl_l; exact Hp).
      assert (I3 : incl D3 D) by (intros p Hp; apply incl_r; apply incl_r; exact Hp).
      assert (AD : ACC D) by (exact (acc_app _ _ A1 (acc_app _ _ A2 A3))).
      assert (Hs3 : forall x ty0, tlk x c0 = Some ty0 -> SOD D [] (sg c0 rho x) = Some (inl ty0)).
      { intros x ty0 E. exact (sod_mono _ _ _ _ _ I3 (S3 x ty0 E)). }
      assert (Href : forall x s', SOD D [] (sg c0 rho x) = Some s' ->
                       option_map inl (tlk x c0) = Some s').
      { intros x s' H. destruct (tlk x c0) as [ty0|] eqn:E.
        - rewrite (Hs3 x ty0 E) in H. exact H.
        - unfold sg in H. rewrite E in H. rewrite sod_var_nil in H. discriminate H. }
      pose proof (refl_sort D c0 (sg c0 rho) Href lt _ (sod_mono _ _ _ _ _ I1 S1)) as Hsl.
      pose proof (refl_sort D c0 (sg c0 rho) Href rt _ (sod_mono _ _ _ _ _ I2 S2)) as Hsr.
      destruct Hset as (_ & _ & Hts & _ & _ & HI & _).
      assert (Hcd : Spec.base_decide_sound.ctx_declared (thD D) (CI c0)).
      { intros x s0 Hin0. unfold Spec.base_collage.ts_ctx_to_col in Hin0.
        apply in_map_iff in Hin0. destruct Hin0 as ([y ty0] & E0 & Hp). cbn in E0.
        injection E0 as <- <-.
        assert (HJin : In (y, @inl Ty En2 ty0) (CJ c0)).
        { apply in_map_iff. exists (y, ty0). split; [reflexivity|exact Hp]. }
        pose proof (Hc y _ HJin) as Hk.
        unfold Spec.base_saturate_correct.col_theory, Spec.base_collage.col_to_kb in Hk.
        rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof in Hk.
        apply kbtys_inl in Hk.
        cbn [Spec.base_decide_free.kb_tys Spec.base_saturate_correct.col_theory
             Spec.base_collage.col_to_kb].
        unfold Spec.base_collage.kb_tys_of. apply in_or_app. left.
        apply in_map_iff. exists ty0. split; [reflexivity|].
        cbn in Hk |- *. rewrite HJ in Hk. rewrite HI, Hts. exact Hk. }
      assert (Hin : In (CI c0, LI lt, LI rt) (Spec.base_decide_free.kb_eqs (thD D))).
      { cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
             Spec.base_collage.col_to_kb].
        apply in_map_iff. exists (Spec.base_collage.ts_eq_to_col e). split; [reflexivity|].
        cbn [Spec.pi_inst.pi_declare Spec.base_collage.col_eqs Spec.base_collage.inst_collage
             Spec.base_collage.sch_collage].
        apply in_or_app. left. apply in_or_app. left. apply in_or_app. right.
        apply in_map_iff. exists e. split; [reflexivity|].
        rewrite HI, Hts, <- HJ. exact He. }
      assert (Hax : PVD D (CI c0) (LI lt) (LI rt)).
      { eapply Spec.base_decide_sound.pv_ax; [exact Hin|exact Hcd|exact Hsl|exact Hsr]. }
      assert (Hsub : PVD D [] (Spec.base_decide_sound.tm_subst (sg c0 rho) (LI lt))
                              (Spec.base_decide_sound.tm_subst (sg c0 rho) (LI rt))).
      { eapply Spec.base_decide_sound.pv_subst; [exact Hax|exact (cd_nil D)|].
        intros x s0 H. rewrite sod_var in H.
        destruct (tlk x c0) as [ty0|] eqn:E; cbn in H; [|discriminate H].
        injection H as <-. exact (Hs3 x ty0 E). }
      exists (Spec.pi_universal.pv_tm (Spec.base_decide_sound.tm_subst (sg c0 rho) (LI lt))), b2.
      split; [exact Elv|]. split; [exact Eb2|].
      eapply same_trans; [|exact Sb].
      exists D. split; [exact AD|]. split; [exact (sod_mono _ _ _ _ _ I1 S1)|].
      split; [exact (sod_mono _ _ _ _ _ I2 S2)|exact Hsub].
    Qed.

    Hypothesis HwfJ : Spec.base_instance_check.inst_wf java_tys obj_test JP.

    Lemma objs_of_setting (ts : list tmJ) :
      DJ = Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
             (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig JC)) ts ->
      objs_ok.
    Proof.
      intros HD x ty H.
      destruct Hset as (_ & Hwfd & Hts & _ & _ & HI & _).
      assert (ES : Spec.base_sig.sig_sorts (Spec.base_collage.col_sig IC)
                 = Spec.base_sig.sig_sorts
                     (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)))).
      { cbn. rewrite HI, Hts. reflexivity. }
      rewrite ES. clear ES.
      unfold Proofs.base_inst_model_sound_lookup.col_objs in H.
      apply in_flat_map in H. destruct H as (e & He & Hx).
      unfold Spec.pi_inst.pi_declare, Spec.base_collage.inst_collage,
        Spec.base_collage.sch_collage in He.
      cbn [Spec.base_collage.col_eqs] in He.
      apply in_app_or in He. destruct He as [He|He].
      2:{ apply in_map_iff in He. destruct He as ([x0 ty0] & <- & Hp).
          cbn in Hx. destruct Hx as [Hx|[Hx|[]]]; injection Hx as <- <-;
          rewrite HD in Hp; unfold Spec.pi_universal.pu_term_values in Hp;
          apply filter_In in Hp; destruct Hp as [_ Hp]; cbn in Hp; rewrite HJ in Hp; exact Hp. }
      rewrite HJ in He.
      destruct Hwfd as (Htsw & _ & _ & _ & _ & Hseq).
      apply in_app_or in He. destruct He as [He|He].
      2:{ apply in_map_iff in He. destruct He as (e0 & <- & He0).
          destruct HwfJ as (_ & _ & _ & _ & Hie).
          destruct (Hie e0 He0) as (s0 & Hl & Hr). cbn in Hx.
          apply in_app_or in Hx.
          destruct Hx as [Hx|Hx];
            [destruct (Proofs.sort_with_check_agree.swc_objs_ok _ _ _ _ _ _ Hl _ Hx) as (c & Hc & Ho & Hs)
            |destruct (Proofs.sort_with_check_agree.swc_objs_ok _ _ _ _ _ _ Hr _ Hx) as (c & Hc & Ho & Hs)];
          cbn in Hc, Hs; rewrite HJ in Hs; exact (acc_of _ (x, ty) c Hc Ho Hs). }
      apply in_app_or in He. destruct He as [He|He].
      - apply in_map_iff in He. destruct He as (e0 & <- & He0).
        destruct (Hseq e0 He0) as (_ & s0 & Hl & Hr). cbn in Hx.
        rewrite !Proofs.sort_with_check_agree.swc_sch_lift_objs in Hx. apply in_app_or in Hx.
        destruct Hx as [Hx|Hx];
          [destruct (Proofs.sort_with_check_agree.swc_objs_ok _ _ _ _ _ _ Hl _ Hx) as (c & Hc & Ho & Hs)
          |destruct (Proofs.sort_with_check_agree.swc_objs_ok _ _ _ _ _ _ Hr _ Hx) as (c & Hc & Ho & Hs)];
        cbn in Hc, Hs; exact (acc_of _ (x, ty) c Hc Ho Hs).
      - apply in_map_iff in He. destruct He as (e0 & <- & He0).
        destruct Htsw as (_ & Hte).
        destruct (Hte e0 He0) as (_ & _ & ty0 & Hl & Hr). cbn in Hx.
        rewrite !Proofs.sort_with_check_agree.swc_ts_lift_objs in Hx. apply in_app_or in Hx.
        destruct Hx as [Hx|Hx];
          [destruct (Proofs.sort_with_check_agree.swc_objs_ok _ _ _ _ _ _ Hl _ Hx) as (c & Hc & Ho & Hs)
          |destruct (Proofs.sort_with_check_agree.swc_objs_ok _ _ _ _ _ _ Hr _ Hx) as (c & Hc & Ho & Hs)];
        cbn in Hc, Hs; exact (acc_of _ (x, ty) c Hc Ho Hs).
    Qed.

    (* The theorem with the three hypotheses not yet discharged. DJ is
       the list of accepted values of u and v, as in pu_eq_with JP []. *)
    Theorem pun_eval_sound_cond :
      Spec.pi_fk_sound.pi_fk_sound -> fks_ok -> atts_ok -> tss_ok ->
      forall (u v : tmJ),
        DJ = Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
               (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig JC)) [u; v] ->
        Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u v ->
      exists a b, PEV u = Spec.pi_universal.pu_ok a /\ PEV v = Spec.pi_universal.pu_ok b /\
        Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
          Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          IP a b.
    Proof.
      intros Hfk Hf Ha Ht u v HD H.
      unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with in H.
      rewrite app_nil_l, <- HD in H.
      exact (eval_sound_conditional gens_of_hom sks_of_hom (objs_of_setting _ HD) syms_of_setting Hf Ha
               (ieqs_of_hom Hhom) (schs_of_fk Hfk) Ht u v H).
    Qed.

    (* Everything discharged: only pi_fk_sound is left as a hypothesis. *)
    Theorem pun_eval_sound_in :
      Spec.pi_fk_sound.pi_fk_sound ->
      forall (u v : tmJ),
        DJ = Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
               (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig JC)) [u; v] ->
        Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u v ->
      exists a b, PEV u = Spec.pi_universal.pu_ok a /\ PEV v = Spec.pi_universal.pu_ok b /\
        Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
          Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          IP a b.
    Proof.
      intros Hfk u v HD H.
      exact (pun_eval_sound_cond Hfk fks_of_setting atts_of_setting
               (tss_of_setting (part1 gens_of_hom sks_of_hom (objs_of_setting _ HD)
                  syms_of_setting fks_of_setting atts_of_setting))
               u v HD H).
    Qed.

  End Setting.

  (* The final statement: pi_fk_sound, the setting of pi_universal_nodup
     (pu_setting_pi, NoDup of both entity lists, pu_setting_J) and
     pun_hom_valid h; DJ is the list of accepted values of u and v. *)
  Theorem pun_eval_sound
      (cls_enum : Cls -> option (list Obj)) (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj) :
    Spec.pi_fk_sound.pi_fk_sound ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DO ->
    Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP h ->
    forall (u v : tmJ),
      DJ = Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
             (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig JC)) [u; v] ->
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u v ->
    exists a b, PEV u = Spec.pi_universal.pu_ok a /\ PEV v = Spec.pi_universal.pu_ok b /\
        Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
          Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          IP a b.
  Proof.
    intros Hfk Hset Hsrc Hdst HsJ Hhom u v HD H.
    destruct HsJ as (HJ & HwfJ & _).
    eapply (pun_eval_sound_in cls_enum fk_var dI dY fuel size M); eassumption.
  Qed.

End Gen.
