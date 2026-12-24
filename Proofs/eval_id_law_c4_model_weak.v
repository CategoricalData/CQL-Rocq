(* Helpers for piece eval-coeval-id-presents: conjunct (1)
   of the statement, the model property (parts 1 and 2 of
   eval_coeval_id_presents_core.v) for P = co-eval of J along the
   identity query. Statement: Spec/eval_coeval_id_presents.v.
   Part 2 per equation of P's collage: declared values (as part 1);
   schema and typeside equations (lifted: they are equations of J's own
   theory, so inst_model_is_model part 2 for J gives them); P's own
   equations (type algebra equations: an axiom of the type algebra
   theory; foreign key and attribute equations: by computation in J's
   tables). *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_schema Spec.eval_coeval_pres.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_decide_free Spec.base_decide_cong Spec.pi_inst Spec.base_typeside
  Spec.base_sig Spec.base_term_type Spec.talg_gens_exact Spec.eval_query_id.
From CqlCoq Require Import Spec.base_inst_model_sound Spec.eval_coeval_id_presents.
From CqlCoq Require Proofs.base_term Proofs.base_saturate
  Proofs.base_saturate_correct Proofs.base_talg Proofs.talg_gens_exact
  Proofs.delta_inst_provable Proofs.base_inst_model_sound_part1
  Proofs.base_inst_model_sound_core Proofs.eval_coeval_id_presents_two
  Proofs.eval_coeval_id_presents_core.
From CqlCoq Require Import Proofs.base_inst_model_sound_lookup.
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

Lemma one_kb_eq_objs {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (X : collage V Ty En Sym Fk Att Gen Sk Obj) c l r :
  In (c, l, r) (Spec.base_decide_free.kb_eqs (Spec.base_saturate_correct.col_theory X)) ->
  forall p, In p (term_objs l ++ term_objs r) -> In p (col_objs X).
Proof.
  intros H p Hp. cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
    col_to_kb] in H.
  apply in_map_iff in H as [e [E He]]. unfold col_eq_to_kb in E.
  injection E as E1 E2 E3. subst. unfold col_objs. apply in_flat_map.
  exists e. split; [exact He|exact Hp].
Qed.

Lemma one_existsb_in (j : nat) l : In j l -> existsb (Nat.eqb j) l = true.
Proof.
  intro H. apply existsb_exists. exists j. split; [exact H|]. apply Nat.eqb_eq. reflexivity.
Qed.

Section IdOne.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Variable v : V.
  Variable I : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.
  Variable P : inst_pres V Ty En Sym Fk Att (ce_gen V En) (ce_sk V En Sk Att) Obj.
  Variables js ms : list (Obj * Ty).

  Local Notation G := (ce_gen V En).
  Local Notation K := (ce_sk V En Sk Att).
  Local Notation GD := (ce_gen_eq_dec V_eq_dec En_eq_dec).
  Local Notation KD := (ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att_eq_dec).
  Local Notation tm := (term V Ty Sym Fk Att G K Obj).
  Local Notation itm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Notation stm := (term V Ty Sym Fk Att Empty_set Empty_set Obj).
  Local Notation ttm := (talg_term V Ty Sym Sk Att Obj).
  Local Notation val := (ims_value V Ty Sym Sk Att Obj).
  Local Notation S := (inst_sch I).

  Hypothesis Hsat : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T.
  Hypothesis Hatt_en : forall a en ty,
    In (a, (en, ty)) (sch_atts S) -> In en (sch_ens S).
  Hypothesis Hta : talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage I) T = ta_ok A.
  Hypothesis Hms : incl (js ++ ims_col_values P) ms.
  Hypothesis HP : coeval_pres V Ty Sym En Fk Att En Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec
    Att_eq_dec Sk_eq_dec Obj_eq_dec S T A (Spec.eval_query_id.query_id v S) = ce_ok P.

  Local Notation CU := (ce_up V Ty Sym Fk Att En Att Sk Obj).
  Local Notation LP := (col_sch_lift (Gen := G) (Sk := K)).
  Local Notation LI := (col_sch_lift (Gen := Gen) (Sk := Sk)).
  Local Notation DCP := (Spec.pi_inst.pi_dec_collage P js).
  Local Notation DCI := (Spec.pi_inst.pi_dec_collage I js).
  Local Notation TC := (Spec.pi_inst.pi_dec_collage (ims_talg_pres S A) ms).
  Local Notation th := (cip_theory P js).
  Local Notation ith := (ims_theory I js).
  Local Notation SO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec th).
  Local Notation ISO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec ith).
  Local Notation KSP := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec).
  Local Notation EV := (cip_eval En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec T A).
  Local Notation IEV := (ims_eval Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec T A).
  Local Notation CEL := (Proofs.eval_coeval_id_presents_core.ev_list V Ty En Sym
    Fk Att Gen Sk Obj Fk_eq_dec Att_eq_dec Sk_eq_dec En_eq_dec T A).
  Local Notation IEL := (Proofs.base_inst_model_sound_core.ev_list V Ty En Sym
    Fk Att Gen Sk Obj Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec T A).
  Local Notation SAME := (ims_same V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Att_eq_dec Sk_eq_dec Obj_eq_dec S T A ms).
  Local Notation HOLDS := (cip_holds V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec S T A ms).
  Local Notation VS := (cip_vals_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec S T A ms th).
  Local Notation CD := (Spec.base_decide_sound.ctx_declared th).
  Local Notation TTH := (ims_talg_theory S A ms).
  Local Notation TSO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec TTH).
  Local Notation TPA := (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec
    Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec TTH).

  (* ---------------- P's collage ---------------- *)

  Lemma sch_P : inst_sch P = S.
  Proof.
    exact (Proofs.eval_coeval_id_presents_two.idp_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ HP).
  Qed.

  Lemma dcp_sig : col_sig DCP = Spec.base_typeside.ts_sig (sch_ts S).
  Proof. destruct js; exact (f_equal (fun X => Spec.base_typeside.ts_sig (sch_ts X)) sch_P). Qed.
  Lemma dcp_atts : col_atts DCP = sch_atts S.
  Proof. destruct js; exact (f_equal (fun X => sch_atts X) sch_P). Qed.
  Lemma dcp_fks : col_fks DCP = sch_fks S.
  Proof. destruct js; exact (f_equal (fun X => sch_fks X) sch_P). Qed.
  Lemma dcp_gens : col_gens DCP = inst_gens P.
  Proof. destruct js; reflexivity. Qed.
  Lemma dcp_sks : col_sks DCP = ce_talg_sks _ _ _ _ _ _ _ A.
  Proof.
    rewrite <- (Proofs.eval_coeval_id_presents_two.idp_sks _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ HP).
    destruct js; reflexivity.
  Qed.
  Lemma dci_sig : col_sig DCI = Spec.base_typeside.ts_sig (sch_ts S).
  Proof. destruct js; reflexivity. Qed.
  Lemma dci_atts : col_atts DCI = sch_atts S.
  Proof. destruct js; reflexivity. Qed.
  Lemma dci_fks : col_fks DCI = sch_fks S.
  Proof. destruct js; reflexivity. Qed.

  Lemma tys_eq : Spec.base_decide_free.kb_tys th = Spec.base_decide_free.kb_tys ith.
  Proof.
    destruct js; exact (f_equal (fun X => map inl (Spec.base_sig.sig_sorts
      (Spec.base_typeside.ts_sig (sch_ts X))) ++ map inr (sch_ens X)) sch_P).
  Qed.

  Lemma tc_sks : col_sks TC = talg_sks A.
  Proof. destruct ms; reflexivity. Qed.
  Lemma tc_sig : col_sig TC = Spec.base_typeside.ts_sig (sch_ts S).
  Proof. destruct ms; reflexivity. Qed.

  Lemma kl_inr y : key_lookup KD (inr y) (ce_talg_sks _ _ _ _ _ _ _ A)
    = key_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) y (talg_sks A).
  Proof.
    unfold ce_talg_sks. induction (talg_sks A) as [|[z ty] l IH]; [reflexivity|].
    cbn [map key_lookup fst snd].
    destruct (KD (inr y) (inr z)) as [E|N];
      destruct (talg_gen_eq_dec Att_eq_dec Sk_eq_dec y z) as [E'|N'].
    - reflexivity.
    - exfalso. apply N'. congruence.
    - exfalso. apply N. congruence.
    - exact IH.
  Qed.

  Lemma kl_inl z : key_lookup KD (inl z) (ce_talg_sks _ _ _ _ _ _ _ A) = None.
  Proof.
    unfold ce_talg_sks. induction (talg_sks A) as [|[w ty] l IH]; [reflexivity|].
    cbn [map key_lookup fst snd].
    destruct (KD (inl z) (inr w)) as [E|N]; [discriminate|exact IH].
  Qed.

  Lemma tc_eq_in (u w : ttm) : In (u, w) (talg_eqs A) ->
    In (Build_col_eq [] u w) (col_eqs TC).
  Proof.
    intro H.
    assert (H1 : In (Build_col_eq [] u w) (col_eqs (inst_collage (ims_talg_pres S A)))).
    { unfold inst_collage. cbn [col_eqs]. apply in_or_app. right.
      unfold ims_talg_pres. cbn [inst_eqs]. rewrite map_map. apply in_map_iff.
      exists (u, w). split; [reflexivity|exact H]. }
    destruct ms; [exact H1|]. cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare
      col_eqs]. apply in_or_app. left. exact H1.
  Qed.

  Lemma tc_objs : forall p, In p ms -> In p (col_objs TC).
  Proof.
    intros p H. destruct ms as [|m ms'] eqn:Em; [destruct H|].
    unfold col_objs. cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare col_eqs].
    rewrite flat_map_app. apply in_app_iff. right.
    apply in_flat_map. exists (Build_col_eq [] (t_obj (fst p) (snd p)) (t_obj (fst p) (snd p))).
    split.
    - rewrite <- Em. apply in_map_iff. exists p. split; [reflexivity|]. rewrite Em. exact H.
    - cbn. left. destruct p; reflexivity.
  Qed.

  (* ---------------- ce_up ---------------- *)

  Lemma ce_up_sym f (args : list ttm) : CU (t_sym f args) = t_sym f (map CU args).
  Proof.
    unfold ce_up. cbn [ce_term_map]. f_equal.
  Qed.

  Lemma objs_ce_up : forall u : ttm, term_objs (CU u) = term_objs u.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
      (talg_gen Sk Att) Obj (fun u => term_objs (CU u) = term_objs u) _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF. rewrite ce_up_sym. cbn [term_objs].
      induction args as [|u us IH]; [reflexivity|].
      inversion HF as [|u0 us0 Hu Hus]; subst. cbn [map flat_map].
      rewrite Hu, (IH Hus). reflexivity.
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros s. reflexivity.
    - intros o ty. reflexivity.
  Qed.

  (* ---------------- the type algebra side ---------------- *)

  Lemma tctx_nil : Spec.base_decide_sound.ctx_declared TTH [].
  Proof. intros x s H. destruct H. Qed.

  Lemma talg_sk_sort : forall g ty,
    key_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) g (talg_sks A) = Some ty ->
    TSO [] (t_sk g) = Some (inl ty).
  Proof.
    intros g ty H. unfold Spec.base_decide_sound.sort_of.
    apply ks_sk_iff. cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
      col_to_kb ims_talg_theory]. rewrite sk_lk, tc_sks, H. reflexivity.
  Qed.

  Lemma same_sk : forall g ty,
    key_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) g (talg_sks A) = Some ty ->
    SAME (inl ty) (inr (t_sk g)) (inr (t_sk g)).
  Proof.
    intros g ty H. pose proof (talg_sk_sort g ty H) as Hs. cbn.
    unfold ims_talg_sort, ims_talg_provable. split; [exact Hs|]. split; [exact Hs|].
    eapply Spec.base_decide_sound.pv_refl; [exact tctx_nil|exact Hs].
  Qed.

  Lemma same_row : forall x en r,
    In (x, (en, r)) (sat_rows T) -> SAME (inr en) (inl x) (inl x).
  Proof.
    intros x en r H. cbn. split; [|reflexivity]. unfold sat_en.
    apply in_map_iff. exists (x, r). split; [reflexivity|].
    apply Proofs.base_saturate.rows_of_back. exact H.
  Qed.

  Lemma row_of_same : forall x en,
    SAME (inr en) (inl x) (inl x) -> exists r, In (x, (en, r)) (sat_rows T).
  Proof.
    intros x en [H _]. unfold sat_en in H. apply in_map_iff in H as [[x' r] [E H]].
    cbn in E. subst x'. exists r. eapply Proofs.base_saturate.rows_of_in. exact H.
  Qed.

  Lemma ce_up_ok : forall u : ttm, forall s, SO [] (CU u) = Some s ->
    (forall p, In p (term_objs u) -> In p (col_objs TC)) ->
    exists ty, s = inl ty /\ TSO [] u = Some (inl ty) /\
      forall rho, EV rho (CU u) = Some (inr u).
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
      (talg_gen Sk Att) Obj (fun u => forall s, SO [] (CU u) = Some s ->
        (forall p, In p (term_objs u) -> In p (col_objs TC)) ->
        exists ty, s = inl ty /\ TSO [] u = Some (inl ty) /\
          forall rho, EV rho (CU u) = Some (inr u)) _ _ _ _ _ _ _).
    - intros x s H. discriminate H.
    - intros f args HF s Hs HQ. rewrite ce_up_sym in Hs |- *.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_sym_iff in Hs as [ss [Hl Hargs]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb cip_theory] in Hl.
      rewrite sym_lk, dcp_sig in Hl.
      destruct (key_lookup Sym_eq_dec f
        (Spec.base_sig.sig_syms (Spec.base_typeside.ts_sig (sch_ts S))))
        as [[tys ty]|] eqn:Ef; [|discriminate].
      cbn in Hl. injection Hl as <- <-.
      assert (Gq : forall args' : list ttm, Forall (fun u => forall s, SO [] (CU u) = Some s ->
          (forall p, In p (term_objs u) -> In p (col_objs TC)) ->
          exists ty, s = inl ty /\ TSO [] u = Some (inl ty) /\
            forall rho, EV rho (CU u) = Some (inr u)) args' ->
        (forall p, In p (flat_map term_objs args') -> In p (col_objs TC)) ->
        forall tys', Forall2 (fun u s0 => KSP (Spec.base_decide_free.kb_syms th) [] u = Some s0)
          (map CU args') (map inl tys') ->
        Forall2 (fun w s0 => TSO [] w = Some s0) args' (map inl tys') /\
        forall rho, CEL rho (map CU args') = Some args').
      { induction args' as [|u us IH]; intros HF' HQ' tys' H2.
        - destruct tys'; [|inversion H2]. split; [constructor|]. intros rho. reflexivity.
        - destruct tys' as [|ty0 tys']; [inversion H2|].
          inversion H2 as [|u0 s0 us0 ss0 Hu Hus]; subst.
          inversion HF' as [|u1 us1 Hu' Hus']; subst.
          destruct (Hu' (inl ty0) Hu) as [ty1 [E1 [T1 V1]]].
          { intros p Hp. apply HQ'. cbn. apply in_app_iff. left. exact Hp. }
          injection E1 as <-.
          destruct (IH Hus' ltac:(intros p Hp; apply HQ'; cbn; apply in_app_iff; right; exact Hp)
            tys' Hus) as [F1 F2].
          split; [constructor; [exact T1|exact F1]|].
          intros rho. cbn [map Proofs.eval_coeval_id_presents_core.ev_list].
          rewrite V1, F2. reflexivity. }
      destruct (Gq args HF HQ tys Hargs) as [F1 F2].
      exists ty. split; [reflexivity|]. split.
      + unfold Spec.base_decide_sound.sort_of. apply ks_sym_iff.
        exists (map inl tys). split; [|exact F1].
        cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
          col_to_kb ims_talg_theory]. rewrite sym_lk, tc_sig, Ef. reflexivity.
      + intros rho. rewrite Proofs.eval_coeval_id_presents_core.ev_sym, F2. reflexivity.
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros y s Hs _. unfold ce_up in Hs. cbn [ce_term_map] in Hs.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_sk_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb cip_theory] in Hs.
      rewrite sk_lk, dcp_sks, kl_inr in Hs.
      destruct (key_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) y (talg_sks A))
        as [ty|] eqn:Ey; [|discriminate].
      cbn in Hs. injection Hs as <-. exists ty. split; [reflexivity|].
      split; [exact (talg_sk_sort y ty Ey)|].
      intros rho. unfold ce_up. cbn [ce_term_map cip_eval cip_sk_value].
      rewrite (Proofs.base_inst_model_sound_part1.gen_mem_in Att_eq_dec Sk_eq_dec y ty
        _ (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Ey)).
      reflexivity.
    - intros o ty s Hs HQ. unfold ce_up in Hs. cbn [ce_term_map] in Hs.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_obj_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb cip_theory] in Hs.
      apply obj_lk_some in Hs as [E _]. injection E as ->.
      exists ty. split; [reflexivity|]. split.
      + unfold Spec.base_decide_sound.sort_of. apply ks_obj_iff.
        cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
          col_to_kb ims_talg_theory].
        apply obj_lk_in. apply HQ. left. reflexivity.
      + intros rho. reflexivity.
  Qed.

  (* ---------------- lifted schema terms ---------------- *)

  Lemma ev_lift : forall (t : stm) rho, EV rho (LP t) = IEV rho (LI t).
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => forall rho, EV rho (LP t) = IEV rho (LI t)) _ _ _ _ _ _ _).
    - intros x rho. reflexivity.
    - intros f args HF rho. cbn [col_sch_lift].
      rewrite Proofs.eval_coeval_id_presents_core.ev_sym,
        Proofs.base_inst_model_sound_core.ev_sym.
      assert (E : CEL rho (map LP args) = IEL rho (map LI args)).
      { induction args as [|u us IH]; [reflexivity|].
        inversion HF as [|u0 us0 Hu Hus]; subst.
        cbn [map Proofs.eval_coeval_id_presents_core.ev_list
          Proofs.base_inst_model_sound_core.ev_list].
        rewrite (Hu rho), (IH Hus). reflexivity. }
      rewrite E. reflexivity.
    - intros a u IH rho. cbn [col_sch_lift cip_eval ims_eval]. rewrite (IH rho). reflexivity.
    - intros k u IH rho. cbn [col_sch_lift cip_eval ims_eval]. rewrite (IH rho). reflexivity.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty rho. reflexivity.
  Qed.

  Lemma so_lift : forall (t : stm) c s,
    (forall p, In p (term_objs t) -> In p (col_objs DCI)) ->
    SO c (LP t) = Some s -> ISO c (LI t) = Some s.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => forall c s, (forall p, In p (term_objs t) -> In p (col_objs DCI)) ->
         SO c (LP t) = Some s -> ISO c (LI t) = Some s) _ _ _ _ _ _ _).
    - intros x c s _ H. exact H.
    - intros f args HF c s HQ H. cbn [col_sch_lift] in H |- *.
      unfold Spec.base_decide_sound.sort_of in H |- *.
      apply ks_sym_iff in H as [ss [Hl Ha]]. apply ks_sym_iff. exists ss. split.
      + cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
          col_to_kb cip_theory ims_theory] in Hl |- *.
        rewrite sym_lk, dcp_sig in Hl. rewrite sym_lk, dci_sig. exact Hl.
      + clear Hl. cbn [term_objs] in HQ. revert ss Ha.
        induction args as [|u us IH]; intros ss Ha;
          inversion Ha as [|u0 s0 us0 ss0 Hu Hus]; subst.
        * constructor.
        * inversion HF as [|u1 us1 Hu' Hus']; subst. constructor.
          -- apply Hu'; [|exact Hu]. intros p Hp. apply HQ. cbn. apply in_app_iff.
             left. exact Hp.
          -- apply IH; [exact Hus'| |exact Hus]. intros p Hp. apply HQ. cbn.
             apply in_app_iff. right. exact Hp.
    - intros a u IH c s HQ H. cbn [col_sch_lift] in H |- *.
      unfold Spec.base_decide_sound.sort_of in H |- *.
      apply ks_att_inv in H as [s0 [Hl Hu]]. eapply ks_att_intro.
      + cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
          col_to_kb cip_theory ims_theory] in Hl |- *.
        rewrite att_lk, dcp_atts in Hl. rewrite att_lk, dci_atts. exact Hl.
      + exact (IH c s0 HQ Hu).
    - intros k u IH c s HQ H. cbn [col_sch_lift] in H |- *.
      unfold Spec.base_decide_sound.sort_of in H |- *.
      apply ks_fk_inv in H as [s0 [Hl Hu]]. eapply ks_fk_intro.
      + cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
          col_to_kb cip_theory ims_theory] in Hl |- *.
        rewrite fk_lk, dcp_fks in Hl. rewrite fk_lk, dci_fks. exact Hl.
      + exact (IH c s0 HQ Hu).
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty c s HQ H. cbn [col_sch_lift] in H |- *.
      unfold Spec.base_decide_sound.sort_of in H |- *.
      apply ks_obj_iff in H. apply ks_obj_iff.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb cip_theory ims_theory] in H |- *.
      apply obj_lk_some in H as [E _]. rewrite E. apply obj_lk_in.
      apply HQ. left. reflexivity.
  Qed.

  (* ---------------- the equations of P's collage ---------------- *)

  Lemma dcp_eqs_cases (ce : col_eq V Ty En Sym Fk Att G K Obj) :
    In ce (col_eqs DCP) ->
    (exists q, In q js /\
       ce = Build_col_eq [] (t_obj (fst q) (snd q)) (t_obj (fst q) (snd q))) \/
    (exists e, In e (sch_eqs S) /\ ce = sch_eq_to_col e) \/
    (exists e, In e (Spec.base_typeside.ts_eqs (sch_ts S)) /\ ce = ts_eq_to_col e) \/
    (exists e, In e (inst_eqs P) /\ ce = inst_eq_to_col e).
  Proof.
    intro H.
    assert (H' : In ce (col_eqs (inst_collage P)) \/ exists q, In q js /\
       ce = Build_col_eq [] (t_obj (fst q) (snd q)) (t_obj (fst q) (snd q))).
    { destruct js as [|j js']; [left; exact H|].
      cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare col_eqs] in H.
      apply in_app_iff in H as [H|H]; [left; exact H|right].
      apply in_map_iff in H as [q [<- Hq]]. exists q. split; [exact Hq|reflexivity]. }
    destruct H' as [H'|H']; [|left; exact H'].
    right. unfold inst_collage, sch_collage in H'. cbn [col_eqs] in H'.
    rewrite sch_P in H'.
    apply in_app_iff in H' as [H'|H']; [apply in_app_iff in H' as [H'|H']|].
    - left. apply in_map_iff in H' as [e [<- He]]. exists e. split; [exact He|reflexivity].
    - right; left. apply in_map_iff in H' as [e [<- He]]. exists e. split; [exact He|reflexivity].
    - right; right. apply in_map_iff in H' as [e [<- He]]. exists e. split; [exact He|reflexivity].
  Qed.

  Lemma dci_of_ic (ce : col_eq V Ty En Sym Fk Att Gen Sk Obj) :
    In ce (col_eqs (inst_collage I)) -> In ce (col_eqs DCI).
  Proof.
    intro H. destruct js; [exact H|].
    cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare col_eqs].
    apply in_or_app. left. exact H.
  Qed.

  Lemma ms_of_P (ce : col_eq V Ty En Sym Fk Att G K Obj) :
    In ce (col_eqs (inst_collage P)) ->
    forall p, In p (term_objs (ceq_lhs ce) ++ term_objs (ceq_rhs ce)) -> In p ms.
  Proof.
    intros H p Hp. apply Hms, in_or_app. right. unfold ims_col_values.
    apply in_flat_map. exists ce. split; [exact H|exact Hp].
  Qed.

  Lemma sch_in_P e : In e (sch_eqs S) ->
    In (sch_eq_to_col e) (col_eqs (inst_collage P)).
  Proof.
    intro He. unfold inst_collage, sch_collage. cbn [col_eqs]. rewrite sch_P.
    apply in_or_app. left. apply in_or_app. left. apply in_map. exact He.
  Qed.

  Lemma ts_in_P e : In e (Spec.base_typeside.ts_eqs (sch_ts S)) ->
    In (ts_eq_to_col e) (col_eqs (inst_collage P)).
  Proof.
    intro He. unfold inst_collage, sch_collage. cbn [col_eqs]. rewrite sch_P.
    apply in_or_app. left. apply in_or_app. right. apply in_map. exact He.
  Qed.

  Lemma objs_dcp : forall p, In p (col_objs DCP) -> In p (col_objs TC).
  Proof.
    intros p H. unfold col_objs in H. apply in_flat_map in H as [ce [Hce Hp]].
    destruct (dcp_eqs_cases ce Hce)
      as [[q [Hq ->]]|[[e [He ->]]|[[e [He ->]]|[e [He ->]]]]].
    - destruct q as [o ty]. cbn in Hp. apply tc_objs, Hms, in_or_app. left.
      destruct Hp as [<-|[<-|[]]]; exact Hq.
    - apply tc_objs. exact (ms_of_P _ (sch_in_P e He) p Hp).
    - apply tc_objs. exact (ms_of_P _ (ts_in_P e He) p Hp).
    - destruct (Proofs.eval_coeval_id_presents_two.idp_eqs_in _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ HP e He)
        as [Ht|[(t & j & k & t2 & j' & _ & _ & _ & ->)|(t & j & a & _ & _ & _ & ->)]].
      + unfold ce_talg_eqs in Ht. apply in_flat_map in Ht as [[u w] [Huw He']].
        unfold ce_eq_if in He'.
        match type of He' with In _ (if ?b then _ else _) => destruct b end;
          [destruct He'|].
        destruct He' as [<-|[]].
        cbn [inst_eq_to_col ceq_lhs ceq_rhs ieq_lhs ieq_rhs fst snd] in Hp.
        rewrite !objs_ce_up in Hp. unfold col_objs. apply in_flat_map.
        exists (Build_col_eq [] u w). split; [exact (tc_eq_in u w Huw)|exact Hp].
      + cbn in Hp. destruct Hp.
      + cbn in Hp. destruct Hp.
  Qed.

  (* ---------------- part (1) for P ---------------- *)

  Lemma part1_cip_gen : forall t : tm, forall c s rho rho',
    SO c t = Some s -> VS c rho rho' -> HOLDS s rho rho' t t.
  Proof.
    destruct Hsat as [_ [Hrep [Hnf [_ [Hfk Hgen]]]]].
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G K Obj
      (fun t => forall c s rho rho',
         SO c t = Some s -> VS c rho rho' -> HOLDS s rho rho' t t)
      _ _ _ _ _ _ _).
    - (* var *)
      intros x c s rho rho' Hs Hv. exists (rho x), (rho' x).
      split; [reflexivity|]. split; [reflexivity|]. exact (Hv x s Hs).
    - (* sym *)
      intros f args HF c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_sym_iff in Hs as [ss [Hl Hargs]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb cip_theory] in Hl.
      rewrite sym_lk, dcp_sig in Hl.
      destruct (key_lookup Sym_eq_dec f
        (Spec.base_sig.sig_syms (Spec.base_typeside.ts_sig (sch_ts S))))
        as [[tys ty]|] eqn:Ef; [|discriminate].
      cbn in Hl. injection Hl as <- <-.
      assert (Gq : forall args', Forall (fun t => forall c s rho rho',
                 SO c t = Some s -> VS c rho rho' -> HOLDS s rho rho' t t) args' ->
               forall tys', Forall2 (fun u s0 => KSP (Spec.base_decide_free.kb_syms th) c u = Some s0)
                 args' (map inl tys') ->
               exists ws ws', CEL rho args' = Some ws /\ CEL rho' args' = Some ws'
                 /\ Forall2 (fun w s0 => TSO [] w = Some s0) ws (map inl tys')
                 /\ Forall2 (fun w s0 => TSO [] w = Some s0) ws' (map inl tys')
                 /\ TPA [] ws ws').
      { induction args' as [|u us IH]; intros HF' tys' H2.
        - destruct tys'; [|inversion H2]. exists [], [].
          split; [reflexivity|]. split; [reflexivity|]. split; [constructor|].
          split; [constructor|]. apply Spec.base_decide_sound.pa_nil.
        - destruct tys' as [|ty0 tys']; [inversion H2|].
          inversion H2 as [|u0 s0 us0 ss0 Hu Hus]; subst.
          inversion HF' as [|u1 us1 Hu' Hus']; subst.
          destruct (Hu' c (inl ty0) rho rho' Hu Hv) as [v0 [v0' [E1 [E2 Sv]]]].
          destruct v0 as [?|w]; [destruct Sv|]. destruct v0' as [?|w']; [destruct Sv|].
          destruct Sv as [Sw [Sw' Pw]].
          destruct (IH Hus' tys' Hus) as [ws [ws' [F1 [F2 [F3 [F4 F5]]]]]].
          exists (w :: ws), (w' :: ws').
          cbn [Proofs.eval_coeval_id_presents_core.ev_list]. rewrite E1, E2, F1, F2.
          split; [reflexivity|]. split; [reflexivity|].
          split; [constructor; [exact Sw|exact F3]|].
          split; [constructor; [exact Sw'|exact F4]|].
          apply Spec.base_decide_sound.pa_cons; [exact Pw|exact F5]. }
      destruct (Gq args HF tys Hargs) as [ws [ws' [F1 [F2 [F3 [F4 F5]]]]]].
      assert (Tl : Spec.base_decide_cong.sym_lookup Ty Empty_set Sym Empty_set
          Empty_set Empty_set (talg_gen Sk Att) Obj Ty_eq_dec Sym_eq_dec
          Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
          Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
          Obj_eq_dec (h_sym Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att) Obj f)
          (Spec.base_decide_free.kb_syms TTH) = Some (map inl tys, inl ty)).
      { cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
          col_to_kb ims_talg_theory]. rewrite sym_lk, tc_sig, Ef. reflexivity. }
      assert (T1 : TSO [] (t_sym f ws) = Some (inl ty)).
      { unfold Spec.base_decide_sound.sort_of. apply ks_sym_iff.
        exists (map inl tys). split; [exact Tl|exact F3]. }
      assert (T2 : TSO [] (t_sym f ws') = Some (inl ty)).
      { unfold Spec.base_decide_sound.sort_of. apply ks_sym_iff.
        exists (map inl tys). split; [exact Tl|exact F4]. }
      exists (inr (t_sym f ws)), (inr (t_sym f ws')).
      rewrite !Proofs.eval_coeval_id_presents_core.ev_sym, F1, F2.
      split; [reflexivity|]. split; [reflexivity|].
      cbn. unfold ims_talg_sort, ims_talg_provable.
      split; [exact T1|]. split; [exact T2|].
      eapply Spec.base_decide_sound.pv_sym; [exact tctx_nil|exact F5|exact T1|exact T2].
    - (* att *)
      intros a u IH c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_att_inv in Hs as [s0 [Hl Hu]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb cip_theory] in Hl.
      rewrite att_lk, dcp_atts in Hl.
      destruct (key_lookup Att_eq_dec a (sch_atts S))
        as [[en ty]|] eqn:Ea; [|discriminate].
      cbn in Hl. injection Hl as <- <-.
      destruct (IH c (inr en) rho rho' Hu Hv) as [v0 [v0' [E1 [E2 Sv]]]].
      destruct v0 as [x|?]; [|destruct Sv]. destruct v0' as [y|?]; [|destruct Sv].
      pose proof Sv as Sv0. destruct Sv0 as [Hx <-].
      assert (Hg : In (inr (x, a), ty) (talg_sks A)).
      { eapply Proofs.base_talg.talg_of_att_gens_proof; [exact Hta| | exact Hx |].
        - eapply Hatt_en. eapply Proofs.base_saturate.key_lookup_in. exact Ea.
        - apply Proofs.base_saturate_correct.key_first. exact Ea. }
      assert (Hv1 : talg_att_value Att_eq_dec Sk_eq_dec A x a = Some (t_sk (inr (x, a)))).
      { apply Proofs.base_talg.talg_att_value_spec_proof. split; [reflexivity|].
        exists ty. exact Hg. }
      destruct (Proofs.talg_gens_exact.talg_of_gens_exact_proof _ _ _ _ _ _ _ _ _
        V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec S (inst_collage I) T A Hta) as [_ Hex].
      destruct (Hex (inr (x, a)) (in_map fst _ _ Hg)) as [ty0 [Hl0 Hd0]].
      destruct Hd0 as [en0 [_ [_ [_ Hk]]]]. rewrite Ea in Hk. injection Hk as <- <-.
      rewrite Proofs.base_inst_model_sound_part1.assoc_key in Hl0.
      exists (inr (t_sk (inr (x, a)))), (inr (t_sk (inr (x, a)))).
      cbn [cip_eval]. rewrite E1, E2, Hv1.
      split; [reflexivity|]. split; [reflexivity|]. exact (same_sk _ _ Hl0).
    - (* fk *)
      intros k u IH c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_fk_inv in Hs as [s0 [Hl Hu]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb cip_theory] in Hl.
      rewrite fk_lk, dcp_fks in Hl.
      destruct (key_lookup Fk_eq_dec k (sch_fks S))
        as [[e1 e2]|] eqn:Ek; [|discriminate].
      cbn in Hl. injection Hl as <- <-.
      destruct (IH c (inr e1) rho rho' Hu Hv) as [v0 [v0' [E1 [E2 Sv]]]].
      destruct v0 as [x|?]; [|destruct Sv]. destruct v0' as [y|?]; [|destruct Sv].
      pose proof Sv as Sv0. destruct Sv0 as [_ <-].
      destruct (row_of_same x e1 Sv) as [r Hr].
      assert (Hte : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
          I e2 (t_fk k r)).
      { unfold Spec.base_saturate_correct.pres_en_term,
          Spec.base_decide_sound.sort_of.
        cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
          col_to_kb].
        eapply ks_fk_intro.
        - rewrite fk_lk. change (col_fks (inst_collage I)) with (sch_fks S).
          rewrite Ek. reflexivity.
        - exact (Hrep x e1 r Hr). }
      destruct (Hfk x e1 e2 r k Hr Hte) as [y [r' [Hy [Hr' _]]]].
      exists (inl y), (inl y). cbn [cip_eval]. rewrite E1, E2, Hy.
      split; [reflexivity|]. split; [reflexivity|]. exact (same_row y e2 r' Hr').
    - (* gen *)
      intros g c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_gen_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb cip_theory] in Hs.
      rewrite gen_lk, dcp_gens in Hs.
      destruct (key_lookup GD g (inst_gens P)) as [en|] eqn:Eg; [|discriminate].
      cbn in Hs. injection Hs as <-.
      pose proof (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Eg) as Hin.
      destruct (Proofs.eval_coeval_id_presents_two.idp_gens_in _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ HP g en Hin) as [j [-> [_ Hj]]].
      exists (inl j), (inl j). cbn [cip_eval cip_gen_value].
      rewrite (one_existsb_in j _ Hj).
      split; [reflexivity|]. split; [reflexivity|]. cbn. split; [exact Hj|reflexivity].
    - (* sk *)
      intros g c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_sk_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb cip_theory] in Hs.
      rewrite sk_lk, dcp_sks in Hs.
      destruct g as [z|y].
      + rewrite kl_inl in Hs. discriminate.
      + rewrite kl_inr in Hs.
        destruct (key_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) y (talg_sks A))
          as [ty|] eqn:Ey; [|discriminate].
        cbn in Hs. injection Hs as <-.
        exists (inr (t_sk y)), (inr (t_sk y)). cbn [cip_eval cip_sk_value].
        rewrite (Proofs.base_inst_model_sound_part1.gen_mem_in Att_eq_dec Sk_eq_dec y ty
          _ (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Ey)).
        split; [reflexivity|]. split; [reflexivity|]. exact (same_sk y ty Ey).
    - (* obj *)
      intros o ty c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_obj_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb cip_theory] in Hs.
      apply obj_lk_some in Hs as [E Hin]. injection E as ->.
      pose proof (objs_dcp _ Hin) as Hin'.
      assert (Ts : TSO [] (t_obj o ty) = Some (inl ty)).
      { unfold Spec.base_decide_sound.sort_of. apply ks_obj_iff.
        cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
          col_to_kb ims_talg_theory].
        apply obj_lk_in. exact Hin'. }
      exists (inr (t_obj o ty)), (inr (t_obj o ty)).
      split; [reflexivity|]. split; [reflexivity|].
      cbn. unfold ims_talg_sort, ims_talg_provable.
      split; [exact Ts|]. split; [exact Ts|].
      eapply Spec.base_decide_sound.pv_refl; [exact tctx_nil|exact Ts].
  Qed.

  (* ---------------- part (2) for P ---------------- *)

  Hypothesis HP2 : forall c (l r : itm) s rho rho',
    In (c, l, r) (Spec.base_decide_free.kb_eqs ith) ->
    (forall p, In p (term_objs l ++ term_objs r) -> In p ms) ->
    Spec.base_decide_sound.ctx_declared ith c ->
    ISO c l = Some s -> ISO c r = Some s ->
    ims_vals_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec I T A js ms c rho rho' ->
    ims_holds V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec I T A ms s rho rho' l r.

  Lemma lifted_case (t1 t2 : stm) c s rho rho' :
    In (c, LI t1, LI t2) (Spec.base_decide_free.kb_eqs ith) ->
    (forall p, In p (term_objs t1 ++ term_objs t2) -> In p ms) -> CD c ->
    SO c (LP t1) = Some s -> SO c (LP t2) = Some s -> VS c rho rho' ->
    HOLDS s rho rho' (LP t1) (LP t2).
  Proof.
    intros Hin HM Hc H1 H2 Hv.
    assert (HQ1 : forall p, In p (term_objs t1) -> In p (col_objs DCI)).
    { intros p Hp. apply (one_kb_eq_objs DCI c (LI t1) (LI t2) Hin). apply in_or_app.
      left. rewrite Proofs.delta_inst_provable.lift_objs. exact Hp. }
    assert (HQ2 : forall p, In p (term_objs t2) -> In p (col_objs DCI)).
    { intros p Hp. apply (one_kb_eq_objs DCI c (LI t1) (LI t2) Hin). apply in_or_app.
      right. rewrite Proofs.delta_inst_provable.lift_objs. exact Hp. }
    assert (Hc' : Spec.base_decide_sound.ctx_declared ith c).
    { intros x s0 H. rewrite <- tys_eq. exact (Hc x s0 H). }
    assert (Hiv : ims_vals_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T A js ms c rho rho').
    { intros x s0 H. apply Hv. exact H. }
    assert (HM' : forall p, In p (term_objs (LI t1) ++ term_objs (LI t2)) -> In p ms).
    { intros p Hp. apply HM. rewrite !Proofs.delta_inst_provable.lift_objs in Hp. exact Hp. }
    destruct (HP2 c (LI t1) (LI t2) s rho rho' Hin HM' Hc' (so_lift t1 c s HQ1 H1)
      (so_lift t2 c s HQ2 H2) Hiv) as [w [w' [E1 [E2 Sw]]]].
    exists w, w'. rewrite !ev_lift. split; [exact E1|]. split; [exact E2|exact Sw].
  Qed.

  Lemma part1_cip : forall c (t : tm) s rho rho', CD c -> SO c t = Some s ->
    VS c rho rho' -> HOLDS s rho rho' t t.
  Proof. intros c t s rho rho' _. apply part1_cip_gen. Qed.

  Lemma part2_cip : forall c (l r : tm) s rho rho',
    In (c, l, r) (Spec.base_decide_free.kb_eqs th) -> CD c ->
    SO c l = Some s -> SO c r = Some s -> VS c rho rho' ->
    HOLDS s rho rho' l r.
  Proof.
    intros c l r s rho rho' Hin Hc Hl Hr Hv.
    cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
      col_to_kb cip_theory] in Hin.
    apply in_map_iff in Hin as [ce [E Hce]].
    destruct (dcp_eqs_cases ce Hce)
      as [[q [Hq ->]]|[[e [He ->]]|[[e [He ->]]|[e [He ->]]]]];
      cbn [col_eq_to_kb sch_eq_to_col ts_eq_to_col inst_eq_to_col
        ceq_ctx ceq_lhs ceq_rhs] in E;
      injection E as E1 E2 E3; subst c l r.
    - exact (part1_cip_gen _ _ s rho rho' Hl Hv).
    - eapply lifted_case; [| |exact Hc|exact Hl|exact Hr|exact Hv].
      2: { pose proof (ms_of_P _ (sch_in_P e He)) as HH. cbn [ceq_lhs ceq_rhs sch_eq_to_col] in HH.
           rewrite !Proofs.delta_inst_provable.lift_objs in HH. exact HH. }
      cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
        col_to_kb ims_theory].
      apply in_map_iff. exists (sch_eq_to_col (Gen := Gen) (Sk := Sk) e).
      split; [reflexivity|]. apply dci_of_ic.
      unfold inst_collage, sch_collage. cbn [col_eqs]. apply in_or_app. left.
      apply in_or_app. left. apply in_map. exact He.
    - rewrite <- (Proofs.delta_inst_provable.lift_ts_lift V Ty Sym Fk Att G K Obj
        (Spec.base_typeside.ts_eq_lhs e)) in Hl |- *.
      rewrite <- (Proofs.delta_inst_provable.lift_ts_lift V Ty Sym Fk Att G K Obj
        (Spec.base_typeside.ts_eq_rhs e)) in Hr |- *.
      eapply lifted_case; [| |exact Hc|exact Hl|exact Hr|exact Hv].
      2: { pose proof (ms_of_P _ (ts_in_P e He)) as HH.
           cbn [ceq_lhs ceq_rhs ts_eq_to_col] in HH.
           rewrite (Proofs.delta_inst_provable.ts_lift_objs V Ty Sym Fk Att G K Obj
             (Spec.base_typeside.ts_eq_lhs e)) in HH.
           rewrite (Proofs.delta_inst_provable.ts_lift_objs V Ty Sym Fk Att G K Obj
             (Spec.base_typeside.ts_eq_rhs e)) in HH. exact HH. }
      rewrite (Proofs.delta_inst_provable.lift_ts_lift V Ty Sym Fk Att Gen Sk Obj
        (Spec.base_typeside.ts_eq_lhs e)).
      rewrite (Proofs.delta_inst_provable.lift_ts_lift V Ty Sym Fk Att Gen Sk Obj
        (Spec.base_typeside.ts_eq_rhs e)).
      cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
        col_to_kb ims_theory].
      apply in_map_iff.
      exists (ts_eq_to_col (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) e).
      split; [reflexivity|]. apply dci_of_ic.
      unfold inst_collage, sch_collage. cbn [col_eqs]. apply in_or_app. left.
      apply in_or_app. right. apply in_map. exact He.
    - destruct (Proofs.eval_coeval_id_presents_two.idp_eqs_in _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ HP e He)
        as [Ht|[(t & j & k & t2 & j' & _ & Hj & Hk & ->)
               |(t & j & a & _ & Hj & [ty Hty] & ->)]].
      + unfold ce_talg_eqs in Ht. apply in_flat_map in Ht as [[u w] [Huw He']].
        unfold ce_eq_if in He'.
        match type of He' with In _ (if ?b then _ else _) => destruct b end;
          [destruct He'|].
        destruct He' as [<-|[]].
        cbn [ieq_lhs ieq_rhs fst snd] in Hl, Hr, Hce |- *.
        assert (HQu : forall p, In p (term_objs u) -> In p (col_objs TC)).
        { intros p Hp. apply objs_dcp. unfold col_objs. apply in_flat_map.
          eexists. split; [exact Hce|].
          cbn [inst_eq_to_col ceq_lhs ceq_rhs ieq_lhs ieq_rhs fst snd].
          rewrite !objs_ce_up. apply in_or_app. left. exact Hp. }
        assert (HQw : forall p, In p (term_objs w) -> In p (col_objs TC)).
        { intros p Hp. apply objs_dcp. unfold col_objs. apply in_flat_map.
          eexists. split; [exact Hce|].
          cbn [inst_eq_to_col ceq_lhs ceq_rhs ieq_lhs ieq_rhs fst snd].
          rewrite !objs_ce_up. apply in_or_app. right. exact Hp. }
        destruct (ce_up_ok u s Hl HQu) as [ty [-> [Tu Eu]]].
        destruct (ce_up_ok w (inl ty) Hr HQw) as [ty' [E' [Tw Ew]]].
        injection E' as <-.
        exists (inr u), (inr w). rewrite Eu, Ew.
        split; [reflexivity|]. split; [reflexivity|].
        cbn. unfold ims_talg_sort, ims_talg_provable.
        split; [exact Tu|]. split; [exact Tw|].
        eapply Spec.base_decide_sound.pv_ax; [|exact tctx_nil|exact Tu|exact Tw].
        cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
          col_to_kb ims_talg_theory].
        apply in_map_iff. exists (Build_col_eq [] u w).
        split; [reflexivity|exact (tc_eq_in u w Huw)].
      + cbn [ieq_lhs ieq_rhs] in Hl, Hr |- *.
        destruct (part1_cip_gen _ _ s rho rho' Hl Hv) as [w [w' [E1 [E2 Sw]]]].
        exists w, w'. split; [exact E1|]. split; [|exact Sw].
        cbn [cip_eval cip_gen_value] in E2 |- *.
        rewrite (one_existsb_in j _ Hj). cbv beta iota. rewrite Hk.
        destruct (existsb (Nat.eqb j') (sat_en En_eq_dec T t2)); [|discriminate].
        exact E2.
      + cbn [ieq_lhs ieq_rhs] in Hl, Hr |- *.
        destruct (part1_cip_gen _ _ s rho rho' Hl Hv) as [w [w' [E1 [E2 Sw]]]].
        exists w, w'. split; [exact E1|]. split; [|exact Sw].
        assert (Hv1 : talg_att_value Att_eq_dec Sk_eq_dec A j a
          = Some (t_sk (inr (j, a)))).
        { apply Proofs.base_talg.talg_att_value_spec_proof. split; [reflexivity|].
          exists ty. exact Hty. }
        cbn [cip_eval cip_gen_value cip_sk_value] in E2 |- *.
        rewrite (one_existsb_in j _ Hj). cbv beta iota. rewrite Hv1.
        match type of E2 with (if ?b then _ else _) = _ => destruct b end;
          [|discriminate].
        exact E2.
  Qed.

  Local Notation PV := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec th).

  Lemma one_sound : forall c (l r : tm), PV c l r ->
    forall s rho rho', SO c l = Some s -> VS c rho rho' -> HOLDS s rho rho' l r.
  Proof.
    apply Proofs.eval_coeval_id_presents_core.sound_of_model;
      [exact part1_cip|exact part2_cip].
  Qed.

  (* The foreign key rows of J land in the target entity (for idp_two). *)
  Lemma one_fkrow : forall t j k t2 j', In t (sch_ens S) ->
    In j (sat_en En_eq_dec T t) ->
    key_lookup Fk_eq_dec k (sch_fks S) = Some (t, t2) ->
    sat_fk Fk_eq_dec T k j = Some j' -> In j' (sat_en En_eq_dec T t2).
  Proof.
    destruct Hsat as [_ [Hrep [Hnf [_ [Hfk Hgen]]]]].
    intros t j k t2 j' _ Hj Ek Hj'.
    destruct (row_of_same j t (conj Hj eq_refl)) as [r Hr].
    assert (Hte : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        I t2 (t_fk k r)).
    { unfold Spec.base_saturate_correct.pres_en_term,
        Spec.base_decide_sound.sort_of.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb].
      eapply ks_fk_intro.
      - rewrite fk_lk. change (col_fks (inst_collage I)) with (sch_fks S).
        rewrite Ek. reflexivity.
      - exact (Hrep j t r Hr). }
    destruct (Hfk j t t2 r k Hr Hte) as [y [r' [Hy [Hr' _]]]].
    rewrite Hj' in Hy. injection Hy as Hy. subst y.
    exact (proj1 (same_row j' t2 r' Hr')).
  Qed.

End IdOne.

(* ------------------------------------------------------------------ *)
(* c4_model_weak_of, instantiated as in eval_coeval_id_presents.v.      *)
(* ------------------------------------------------------------------ *)

From CqlCoq Require Proofs.eval_id_law_c4 Proofs.eval_coeval Spec.eval_coeval_check.

Lemma c4_model_weak_of_proof : Proofs.eval_id_law_c4.c4_model_weak_of.
Proof.
  unfold Proofs.eval_id_law_c4.c4_model_weak_of, Proofs.eval_id_law_c4.c4_model_weak.
  intros Hij. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
    o d fuel order reduction require fast XJ XQ out
    HwfS HwfI [ZJ [qz [HZ [Hq Har]]]] HT HA Hcv Hd.
  pose proof (Proofs.eval_coeval.coeval_tables_ok_iff_proof TE IM OK OV NM RT OX
    V Ty Sym En Fk Att En Fk Att Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
    Obj_eq_dec o d fuel order reduction require fast XJ XQ (inst_sch IJ) JT JA
    (Spec.eval_query_id.query_id v (inst_sch IJ)) out) as Hok.
  cbv zeta in Hok.
  destruct (proj1 Hok Hcv) as (P & C & T & A & R & Hout & HCHK & _).
  clear Hok.
  unfold Spec.eval_coeval_check.coeval_checked in HCHK.
  repeat match type of HCHK with
    | context [if ?b then _ else _] => destruct b; try discriminate HCHK
    end.
  injection HCHK as HP.
  subst out. cbn [Spec.eval_coeval.cv_out_pres].
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof V Ty En Sym Fk
    Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En_eq_dec dJ fuelJ IJ ZJ qz JT HZ Hq Har HT) as Hsat.
  assert (Hatt_en : forall a en ty,
    In (a, (en, ty)) (Spec.base_schema.sch_atts (inst_sch IJ)) ->
    In en (Spec.base_schema.sch_ens (inst_sch IJ))).
  { intros a en ty H. destruct HwfS as [_ [_ [_ [Hat _]]]].
    exact (proj2 (Hat a en ty H)). }
  intros js ms c l r s rho rho' Hms Hpv Hso Hv.
  eapply one_sound; try eassumption.
  intros c0 l0 r0 s0 rho0 rho0' Hin HM Hc Hl0 Hr0 Hv0.
  eapply (Hij V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    En_eq_dec dJ fuelJ IJ ZJ qz JT JA js ms HwfS HwfI HZ Hq Har HT HA);
    try eassumption.
  intros p Hp. apply Hms, in_or_app. left. exact Hp.
Qed.

Print Assumptions c4_model_weak_of_proof.
