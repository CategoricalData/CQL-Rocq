(* Sub-step sbc2_talg_sound of piece sigma-by-chase.
   Part A: a copy of the model argument of base_inst_model_sound_part1,
   generalised so that talg_of may run over any collage C whose
   skolems are the instance's and which holds the instance equations
   (inst_collage I and sigma_collage I both qualify).
   Part B: the transfer from ims-model soundness to sbc_talg_eq. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
From CqlCoq Require Spec.base_schema Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_decide_free Spec.base_decide_cong
  Spec.pi_inst Spec.base_term_type Spec.talg_gens_exact Spec.base_sig Spec.base_typeside.
From CqlCoq Require Import Spec.base_inst_model_sound.
From CqlCoq Require Proofs.base_term Proofs.base_saturate
  Proofs.base_saturate_correct Proofs.base_talg Proofs.talg_gens_exact.
From CqlCoq Require Proofs.base_consistency Proofs.delta_pres_obs_eqs.
From CqlCoq Require Import Proofs.base_inst_model_sound_lookup
  Proofs.base_inst_model_sound_core.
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


Lemma assoc_key {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  Spec.base_term_type.assoc_lookup dec k l = key_lookup dec k l.
Proof.
  induction l as [|[k' v] l IH]; [reflexivity|]. cbn.
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

Lemma gen_mem_in {Ty Att Sk : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (z : talg_gen Sk Att) (ty : Ty) l :
  In (z, ty) l -> talg_gen_mem Att_eq_dec Sk_eq_dec z l = true.
Proof.
  induction l as [|[z' ty'] l IH]; [intros []|]. intros [E|H]; cbn.
  - injection E as E1 E2. subst. destruct (talg_gen_eq_dec Att_eq_dec Sk_eq_dec z z);
      [reflexivity|congruence].
  - destruct (talg_gen_eq_dec Att_eq_dec Sk_eq_dec z z'); [reflexivity|exact (IH H)].
Qed.

Section Ext.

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

  Local Notation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Notation SL := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation KS := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma ks_ext (s1 s2 : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))))
      (Q : Obj * Ty -> Prop) :
    (forall h, (forall o ty, h <> h_obj Ty Sym Fk Att Gen Sk Obj o ty) ->
       forall e, SL h s1 = Some e -> SL h s2 = Some e) ->
    (forall o ty, Q (o, ty) -> forall e,
       SL (h_obj Ty Sym Fk Att Gen Sk Obj o ty) s1 = Some e ->
       SL (h_obj Ty Sym Fk Att Gen Sk Obj o ty) s2 = Some e) ->
    forall t : tm, (forall p, In p (term_objs t) -> Q p) ->
    forall c s, KS s1 c t = Some s -> KS s2 c t = Some s.
  Proof.
    intros Hn Ho.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => (forall p, In p (term_objs t) -> Q p) ->
         forall c s, KS s1 c t = Some s -> KS s2 c t = Some s) _ _ _ _ _ _ _).
    - intros x _ c s H. exact H.
    - intros f args HF HQ c s H. apply ks_sym_iff in H as [ss [Hl Ha]].
      apply ks_sym_iff. exists ss. split; [apply Hn; [congruence|exact Hl]|].
      clear Hl. cbn [term_objs] in HQ. revert ss Ha.
      induction args as [|u us IH]; intros ss Ha; inversion Ha as [|u0 s0 us0 ss0 Hu Hus]; subst.
      + constructor.
      + inversion HF as [|u1 us1 Hu' Hus']; subst. constructor.
        * apply Hu'; [|exact Hu]. intros p Hp. apply HQ. cbn. apply in_app_iff. left. exact Hp.
        * apply IH; [exact Hus'| |exact Hus]. intros p Hp. apply HQ. cbn.
          apply in_app_iff. right. exact Hp.
    - intros a u IH HQ c s H. apply ks_att_inv in H as [s0 [Hl Hu]].
      eapply ks_att_intro; [apply Hn; [congruence|exact Hl]|].
      exact (IH HQ c s0 Hu).
    - intros k u IH HQ c s H. apply ks_fk_inv in H as [s0 [Hl Hu]].
      eapply ks_fk_intro; [apply Hn; [congruence|exact Hl]|].
      exact (IH HQ c s0 Hu).
    - intros g _ c s H. apply ks_gen_iff in H. apply ks_gen_iff.
      apply Hn; [congruence|exact H].
    - intros g _ c s H. apply ks_sk_iff in H. apply ks_sk_iff.
      apply Hn; [congruence|exact H].
    - intros o ty HQ c s H. apply ks_obj_iff in H. apply ks_obj_iff.
      apply Ho; [apply HQ; left; reflexivity|exact H].
  Qed.

  Lemma ctx_ts (ctx : list (V * Ty)) x :
    Spec.base_decide_cong.ctx_lookup V Ty En V_eq_dec x (ts_ctx_to_col ctx)
    = option_map inl (key_lookup V_eq_dec x ctx).
  Proof.
    induction ctx as [|[y ty] ctx IH]; [reflexivity|]. cbn.
    destruct (V_eq_dec x y); [reflexivity|exact IH].
  Qed.

  Lemma key_nodup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
      (k : K) (v : X) l :
    NoDup (map fst l) -> In (k, v) l -> key_lookup dec k l = Some v.
  Proof.
    induction l as [|[k' v'] l IH]; [intros _ []|]. intros Hd Hi. cbn.
    inversion Hd as [|a b Hn Hd']; subst.
    destruct (dec k k') as [<-|N].
    - destruct Hi as [E|Hi]; [congruence|].
      exfalso. apply Hn. exact (in_map fst _ _ Hi).
    - destruct Hi as [E|Hi]; [congruence|exact (IH Hd' Hi)].
  Qed.

End Ext.

Section Part1G.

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

  Variable I : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.
  Variables js ms : list (Obj * Ty).
  Variable C : collage V Ty En Sym Fk Att Gen Sk Obj.
  Hypothesis HCs : col_sks C = inst_sks I.
  Hypothesis HCe : forall e, In e (inst_eqs I) ->
    In (Build_col_eq [] (ieq_lhs e) (ieq_rhs e)) (col_eqs C).

  Hypothesis Hsat : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T.
  Hypothesis Hatt_en : forall a en ty,
    In (a, (en, ty)) (Spec.base_schema.sch_atts (inst_sch I)) ->
    In en (Spec.base_schema.sch_ens (inst_sch I)).
  Hypothesis Hta : talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch I) C T
    = ta_ok A.
  Hypothesis Hms : ims_declares_enough I js ms.

  Local Notation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Notation val := (ims_value V Ty Sym Sk Att Obj).
  Local Notation S := (inst_sch I).
  Local Notation DC := (Spec.pi_inst.pi_dec_collage I js).
  Local Notation TC := (Spec.pi_inst.pi_dec_collage (ims_talg_pres S A) ms).
  Local Notation th := (ims_theory I js).
  Local Notation SO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th).
  Local Notation KS := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation SAME := (ims_same V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Att_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch I) T A ms).
  Local Notation EV := (ims_eval Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec T A).
  Local Notation HOLDS := (ims_holds V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T A ms).
  Local Notation VS := (ims_vals_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T A js ms).
  Local Notation TTH := (ims_talg_theory (inst_sch I) A ms).
  Local Notation TPV := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec TTH).
  Local Notation TPA := (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec
    Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec TTH).
  Local Notation TSO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec TTH).
  Local Notation TKS := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec).

  (* ---------------- the collages' lists ---------------- *)

  Lemma dc_fks : col_fks DC = Spec.base_schema.sch_fks S.
  Proof. destruct js; reflexivity. Qed.
  Lemma dc_atts : col_atts DC = Spec.base_schema.sch_atts S.
  Proof. destruct js; reflexivity. Qed.
  Lemma dc_gens : col_gens DC = inst_gens I.
  Proof. destruct js; reflexivity. Qed.
  Lemma dc_sks : col_sks DC = inst_sks I.
  Proof. destruct js; reflexivity. Qed.
  Lemma dc_sig : col_sig DC = Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S).
  Proof. destruct js; reflexivity. Qed.
  Lemma ic_fks : col_fks (inst_collage I) = Spec.base_schema.sch_fks S.
  Proof. reflexivity. Qed.
  Lemma ic_gens : col_gens (inst_collage I) = inst_gens I.
  Proof. reflexivity. Qed.
  Lemma tc_sks : col_sks TC = talg_sks A.
  Proof. destruct ms; reflexivity. Qed.
  Lemma tc_sig : col_sig TC = Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S).
  Proof. destruct ms; reflexivity. Qed.

  Lemma dc_objs : forall p, In p (col_objs DC) -> In p ms.
  Proof.
    intros p H. apply Hms. destruct js as [|j js'] eqn:Ej.
    - exact H.
    - unfold col_objs in H. cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare
        col_eqs] in H.
      rewrite flat_map_app in H. apply in_app_iff in H as [H|H].
      + apply in_app_iff. right. exact H.
      + apply in_app_iff. left. rewrite <- Ej.
        apply in_flat_map in H as [e [He Hp]]. apply in_map_iff in He as [q [<- Hq]].
        cbn in Hp. destruct q as [o0 t0]. rewrite Ej. destruct Hp as [<-|[<-|[]]]; exact Hq.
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

  (* ---------------- the type side ---------------- *)

  Lemma tctx_nil : Spec.base_decide_sound.ctx_declared TTH [].
  Proof. intros x s H. destruct H. Qed.

  Lemma talg_sk_sort : forall g ty,
    Spec.base_term_type.assoc_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) g
      (talg_sks A) = Some ty ->
    TSO [] (t_sk g) = Some (inl ty).
  Proof.
    intros g ty H. unfold Spec.base_decide_sound.sort_of.
    apply ks_sk_iff. cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
      col_to_kb ims_talg_theory]. rewrite sk_lk, tc_sks, <- assoc_key, H. reflexivity.
  Qed.

  Lemma same_sk : forall g ty,
    Spec.base_term_type.assoc_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) g
      (talg_sks A) = Some ty ->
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

  Lemma ic_sort_eq :
    forall t, Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) [] t
    = KS (kb_syms_of (inst_collage I)) [] t.
  Proof. reflexivity. Qed.

  (* ---------------- part (1) ---------------- *)

  Lemma part1_gen : forall t : tm, forall c s rho rho',
    SO c t = Some s -> VS c rho rho' -> HOLDS s rho rho' t t.
  Proof.
    destruct Hsat as [_ [Hrep [Hnf [_ [Hfk Hgen]]]]].
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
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
        col_to_kb ims_theory] in Hl.
      rewrite sym_lk, dc_sig in Hl.
      destruct (key_lookup Sym_eq_dec f
        (Spec.base_sig.sig_syms (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S))))
        as [[tys ty]|] eqn:Ef; [|discriminate].
      cbn in Hl. injection Hl as <- <-.
      assert (G : forall args', Forall (fun t => forall c s rho rho',
                 SO c t = Some s -> VS c rho rho' -> HOLDS s rho rho' t t) args' ->
               forall tys', Forall2 (fun u s0 => KS (Spec.base_decide_free.kb_syms th) c u = Some s0)
                 args' (map inl tys') ->
               exists ws ws', ev_list V Ty En Sym Fk Att Gen Sk Obj Fk_eq_dec Att_eq_dec
                   Gen_eq_dec Sk_eq_dec T A rho args' = Some ws
                 /\ ev_list V Ty En Sym Fk Att Gen Sk Obj Fk_eq_dec Att_eq_dec
                   Gen_eq_dec Sk_eq_dec T A rho' args' = Some ws'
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
          destruct (Hu' c (inl ty0) rho rho' Hu Hv) as [v [v' [E1 [E2 Sv]]]].
          destruct v as [?|w]; [destruct Sv|]. destruct v' as [?|w']; [destruct Sv|].
          destruct Sv as [Sw [Sw' Pw]].
          destruct (IH Hus' tys' Hus) as [ws [ws' [F1 [F2 [F3 [F4 F5]]]]]].
          exists (w :: ws), (w' :: ws'). cbn [ev_list]. rewrite E1, E2, F1, F2.
          split; [reflexivity|]. split; [reflexivity|].
          split; [constructor; [exact Sw|exact F3]|].
          split; [constructor; [exact Sw'|exact F4]|].
          apply Spec.base_decide_sound.pa_cons; [exact Pw|exact F5]. }
      destruct (G args HF tys Hargs) as [ws [ws' [F1 [F2 [F3 [F4 F5]]]]]].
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
      rewrite !ev_sym, F1, F2. split; [reflexivity|]. split; [reflexivity|].
      cbn. unfold ims_talg_sort, ims_talg_provable.
      split; [exact T1|]. split; [exact T2|].
      eapply Spec.base_decide_sound.pv_sym; [exact tctx_nil|exact F5|exact T1|exact T2].
    - (* att *)
      intros a u IH c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_att_inv in Hs as [s0 [Hl Hu]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb ims_theory] in Hl.
      rewrite att_lk, dc_atts in Hl.
      destruct (key_lookup Att_eq_dec a (Spec.base_schema.sch_atts S))
        as [[en ty]|] eqn:Ea; [|discriminate].
      cbn in Hl. injection Hl as <- <-.
      destruct (IH c (inr en) rho rho' Hu Hv) as [v [v' [E1 [E2 Sv]]]].
      destruct v as [x|?]; [|destruct Sv]. destruct v' as [y|?]; [|destruct Sv].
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
        Sk_eq_dec Obj_eq_dec S C T A Hta) as [_ Hex].
      destruct (Hex (inr (x, a)) (in_map fst _ _ Hg)) as [ty0 [Hl0 Hd0]].
      destruct Hd0 as [en0 [_ [_ [_ Hk]]]]. rewrite Ea in Hk. injection Hk as <- <-.
      exists (inr (t_sk (inr (x, a)))), (inr (t_sk (inr (x, a)))).
      cbn [ims_eval]. rewrite E1, E2, Hv1.
      split; [reflexivity|]. split; [reflexivity|]. exact (same_sk _ _ Hl0).
    - (* fk *)
      intros k u IH c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_fk_inv in Hs as [s0 [Hl Hu]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb ims_theory] in Hl.
      rewrite fk_lk, dc_fks in Hl.
      destruct (key_lookup Fk_eq_dec k (Spec.base_schema.sch_fks S))
        as [[e1 e2]|] eqn:Ek; [|discriminate].
      cbn in Hl. injection Hl as <- <-.
      destruct (IH c (inr e1) rho rho' Hu Hv) as [v [v' [E1 [E2 Sv]]]].
      destruct v as [x|?]; [|destruct Sv]. destruct v' as [y|?]; [|destruct Sv].
      pose proof Sv as Sv0. destruct Sv0 as [_ <-].
      destruct (row_of_same x e1 Sv) as [r Hr].
      assert (Hte : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
          I e2 (t_fk k r)).
      { unfold Spec.base_saturate_correct.pres_en_term. rewrite ic_sort_eq.
        eapply ks_fk_intro.
        - rewrite fk_lk, ic_fks, Ek. reflexivity.
        - exact (Hrep x e1 r Hr). }
      destruct (Hfk x e1 e2 r k Hr Hte) as [y [r' [Hy [Hr' _]]]].
      exists (inl y), (inl y). cbn [ims_eval]. rewrite E1, E2, Hy.
      split; [reflexivity|]. split; [reflexivity|]. exact (same_row y e2 r' Hr').
    - (* gen *)
      intros g c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_gen_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb ims_theory] in Hs.
      rewrite gen_lk, dc_gens in Hs.
      destruct (key_lookup Gen_eq_dec g (inst_gens I)) as [en|] eqn:Eg; [|discriminate].
      cbn in Hs. injection Hs as <-.
      assert (Hte : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
          I en (t_gen g)).
      { unfold Spec.base_saturate_correct.pres_en_term. rewrite ic_sort_eq.
        apply ks_gen_iff. rewrite gen_lk, ic_gens, Eg. reflexivity. }
      destruct (Hgen g en Hte) as [x [r [Hx [Hr _]]]].
      exists (inl x), (inl x). cbn [ims_eval]. rewrite Hx.
      split; [reflexivity|]. split; [reflexivity|]. exact (same_row x en r Hr).
    - (* sk *)
      intros g c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_sk_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb ims_theory] in Hs.
      rewrite sk_lk, dc_sks in Hs.
      destruct (key_lookup Sk_eq_dec g (inst_sks I)) as [ty|] eqn:Eg; [|discriminate].
      cbn in Hs. injection Hs as <-.
      assert (Hg : In (inl g, ty) (talg_sks A)).
      { eapply Proofs.base_talg.talg_of_null_gens_proof; [exact Hta|].
        rewrite HCs. apply Proofs.base_saturate_correct.key_first. exact Eg. }
      destruct (Proofs.talg_gens_exact.talg_of_gens_exact_proof _ _ _ _ _ _ _ _ _
        V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec S C T A Hta) as [_ Hex].
      destruct (Hex (inl g) (in_map fst _ _ Hg)) as [ty0 [Hl0 Hd0]].
      destruct Hd0 as [_ Hk]. rewrite HCs in Hk.
      rewrite Eg in Hk. injection Hk as <-.
      exists (inr (t_sk (inl g))), (inr (t_sk (inl g))).
      cbn [ims_eval]. unfold talg_sk_value.
      rewrite (gen_mem_in Att_eq_dec Sk_eq_dec (inl g) _ _ Hg).
      split; [reflexivity|]. split; [reflexivity|]. exact (same_sk _ _ Hl0).
    - (* obj *)
      intros o ty c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_obj_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb ims_theory] in Hs.
      apply obj_lk_some in Hs as [E Hin]. injection E as ->.
      pose proof (tc_objs _ (dc_objs _ Hin)) as Hin'.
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

  (* ================= part (2): the entity side ================= *)

  Local Notation IC := (inst_collage I).
  Local Notation ITH := (Spec.base_saturate_correct.col_theory IC).
  Local Notation SOI := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec ITH).
  Local Notation PPI := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec ITH).
  Local Notation SL := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma cd_dc_ic : forall c, Spec.base_decide_sound.ctx_declared th c ->
    Spec.base_decide_sound.ctx_declared ITH c.
  Proof. intros c H x s Hx. specialize (H x s Hx). destruct js; exact H. Qed.

  Lemma ic_objs_dc : forall p, In p (col_objs IC) -> In p (col_objs DC).
  Proof.
    intros p H. destruct js as [|j js'] eqn:Ej; [exact H|].
    unfold col_objs. cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare col_eqs].
    rewrite flat_map_app. apply in_app_iff. left. exact H.
  Qed.

  Lemma sl_dc_ic : forall h, (forall o ty, h <> h_obj Ty Sym Fk Att Gen Sk Obj o ty) ->
    SL h (kb_syms_of DC) = SL h (kb_syms_of IC).
  Proof.
    intros h Hh. destruct h as [f|k|a|g|g|o ty].
    - rewrite !sym_lk, dc_sig. reflexivity.
    - rewrite !fk_lk, dc_fks. reflexivity.
    - rewrite !att_lk, dc_atts. reflexivity.
    - rewrite !gen_lk, dc_gens. reflexivity.
    - rewrite !sk_lk, dc_sks. reflexivity.
    - exfalso. exact (Hh o ty eq_refl).
  Qed.

  Lemma sort_dc_ic : forall (t : tm) c s,
    (forall p, In p (term_objs t) -> In p (col_objs IC)) ->
    SO c t = Some s -> SOI c t = Some s.
  Proof.
    intros t c s HQ H.
    refine (ks_ext V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (kb_syms_of DC) (kb_syms_of IC) (fun p => In p (col_objs IC)) _ _ t HQ c s H).
    - intros h Hh e He. rewrite <- (sl_dc_ic h Hh). exact He.
    - intros o ty Hq e He. apply obj_lk_some in He as [-> _]. apply obj_lk_in. exact Hq.
  Qed.

  Lemma sort_ic_dc : forall (t : tm) c s, SOI c t = Some s -> SO c t = Some s.
  Proof.
    intros t c s H.
    refine (ks_ext V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (kb_syms_of IC) (kb_syms_of DC) (fun _ => True) _ _ t (fun _ _ => Logic.I) c s H).
    - intros h Hh e He. rewrite (sl_dc_ic h Hh). exact He.
    - intros o ty _ e He. apply obj_lk_some in He as [-> Hq]. apply obj_lk_in.
      exact (ic_objs_dc _ Hq).
  Qed.

  Lemma ev_nf : forall (t : tm) x rho,
    Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec T t = Some x ->
    EV rho t = Some (inl x).
  Proof.
    induction t as [v0|f0 a0|a0 t IHt|k0 t IHt|g0|s0|o0 ty0]; intros x rho H; cbn in H |- *; try discriminate.
    - destruct (Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec T t) as [y|] eqn:E;
        [|discriminate].
      rewrite (IHt y rho eq_refl). rewrite H. reflexivity.
    - rewrite H. reflexivity.
  Qed.

  Lemma ev_tnf : forall (t : tm) x rho,
    talg_nf Fk_eq_dec Gen_eq_dec T t = Some x -> EV rho t = Some (inl x).
  Proof.
    induction t as [v0|f0 a0|a0 t IHt|k0 t IHt|g0|s0|o0 ty0]; intros x rho H; cbn in H |- *; try discriminate.
    - destruct (talg_nf Fk_eq_dec Gen_eq_dec T t) as [y|] eqn:E; [|discriminate].
      rewrite (IHt y rho eq_refl). rewrite H. reflexivity.
    - rewrite H. reflexivity.
  Qed.

  Lemma nf_row : forall x en r, In (x, (en, r)) (sat_rows T) ->
    Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec T r = Some x.
  Proof.
    destruct Hsat as [_ [Hrep [Hnf [Heq _]]]].
    intros x en r H. destruct (Hnf en r (Hrep x en r H)) as [x' [r' [N [H' P]]]].
    rewrite (Heq x x' en en r r' H H' P). exact N.
  Qed.

  Lemma row_repr : forall x en r, In (x, (en, r)) (sat_rows T) ->
    sat_repr T x = Some r.
  Proof.
    intros x en r H. unfold sat_repr.
    rewrite (key_nodup Nat.eq_dec x (en, r) _ (proj1 Hsat) H). reflexivity.
  Qed.

  (* the substitution sending each entity variable to the representative
     of its row *)
  Definition rep_sub (rho : V -> val) (x : V) : tm :=
    match rho x with
    | inl y => match sat_repr T y with Some q => q | None => t_var x end
    | inr _ => t_var x
    end.

  Lemma rep_sub_ev : forall rho x en, SAME (inr en) (rho x) (rho x) ->
    forall rho0, EV rho0 (rep_sub rho x) = Some (rho x) /\
      SOI [] (rep_sub rho x) = Some (inr en).
  Proof.
    destruct Hsat as [_ [Hrep _]].
    intros rho x en Hs rho0. unfold rep_sub.
    destruct (rho x) as [y|w] eqn:E; [|destruct Hs].
    destruct (row_of_same y en Hs) as [q Hq]. rewrite (row_repr _ _ _ Hq).
    split; [exact (ev_nf q y rho0 (nf_row _ _ _ Hq))|exact (Hrep _ _ _ Hq)].
  Qed.

  Lemma ent_eq : forall theta (l r : tm) e rho,
    In (theta, l, r) (Spec.base_decide_free.kb_eqs ITH) ->
    Spec.base_decide_sound.ctx_declared ITH theta ->
    (forall x s, SO theta (t_var x) = Some s -> exists en, s = inr en) ->
    (forall x s, SO theta (t_var x) = Some s -> SAME s (rho x) (rho x)) ->
    SO theta l = Some (inr e) -> SO theta r = Some (inr e) ->
    SOI theta l = Some (inr e) -> SOI theta r = Some (inr e) ->
    HOLDS (inr e) rho rho l r.
  Proof.
    destruct Hsat as [_ [_ [Hnf [Heq _]]]].
    intros theta l r e rho Hin Hcd Hent Hv Hl Hr Hl' Hr'.
    set (sigma := rep_sub rho).
    assert (Hm : Spec.base_decide_sound.ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec ITH [] theta sigma).
    { intros x s Hx. assert (Hx' : SO theta (t_var x) = Some s) by exact Hx.
      destruct (Hent x s Hx') as [en ->].
      exact (proj2 (rep_sub_ev rho x en (Hv x _ Hx') rho)). }
    assert (Hsg : forall x s, SO theta (t_var x) = Some s ->
               EV rho (sigma x) = Some (rho x)).
    { intros x s Hx. destruct (Hent x s Hx) as [en ->].
      exact (proj1 (rep_sub_ev rho x en (Hv x _ Hx) rho)). }
    assert (Pv : PPI [] (Spec.base_decide_sound.tm_subst sigma l)
                         (Spec.base_decide_sound.tm_subst sigma r)).
    { eapply Spec.base_decide_sound.pv_subst; [|intros x s0 []|exact Hm].
      eapply Spec.base_decide_sound.pv_ax; [exact Hin|exact Hcd|exact Hl'|exact Hr']. }
    assert (Su : SOI [] (Spec.base_decide_sound.tm_subst sigma l) = Some (inr e)).
    { rewrite (Proofs.base_decide_sound.sort_subst _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        ITH [] theta sigma Hm l); [exact Hl'|congruence]. }
    assert (Su' : SOI [] (Spec.base_decide_sound.tm_subst sigma r) = Some (inr e)).
    { rewrite (Proofs.base_decide_sound.sort_subst _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        ITH [] theta sigma Hm r); [exact Hr'|congruence]. }
    destruct (Hnf e _ Su) as [y [ry [N1 [R1 P1]]]].
    destruct (Hnf e _ Su') as [y' [ry' [N2 [R2 P2]]]].
    assert (Hy : y = y').
    { apply (Heq y y' e e ry ry' R1 R2).
      eapply Spec.base_decide_sound.pv_trans; [apply Spec.base_decide_sound.pv_symm; exact P1|].
      eapply Spec.base_decide_sound.pv_trans; [exact Pv|exact P2]. }
    subst y'.
    exists (inl y), (inl y).
    rewrite <- (ev_subst V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T A js
      sigma theta rho rho Hsg l ltac:(congruence)).
    rewrite <- (ev_subst V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T A js
      sigma theta rho rho Hsg r ltac:(congruence)).
    split; [exact (ev_nf _ _ rho N1)|]. split; [exact (ev_nf _ _ rho N2)|].
    exact (same_row y e ry R1).
  Qed.

  (* ================= part (2): the type side ================= *)

  Local Notation ttm := (talg_term V Ty Sym Sk Att Obj).
  Local Notation TX := (trans_x Fk_eq_dec Gen_eq_dec T).
  Local Notation TEQ := (trans_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T).

  Fixpoint tr_list (ts : list tm) : ta_run V Ty En Sym Fk Att Gen Sk Obj (list ttm) :=
    match ts with
    | [] => ta_ok []
    | u :: us =>
        match TX u with
        | ta_stop w => ta_stop w
        | ta_ok u' =>
            match tr_list us with
            | ta_stop w => ta_stop w
            | ta_ok us' => ta_ok (u' :: us')
            end
        end
    end.

  Lemma tr_sym : forall f (args : list tm),
    TX (t_sym f args) =
    match tr_list args with ta_stop w => ta_stop w | ta_ok a => ta_ok (t_sym f a) end.
  Proof.
    intros f args. cbn [trans_x].
    match goal with |- match ?a with _ => _ end = match ?b with _ => _ end =>
      assert (Hab : a = b); [|rewrite Hab; reflexivity] end.
    induction args as [|u us IH]; [reflexivity|].
    cbn [tr_list]. rewrite <- IH. reflexivity.
  Qed.

  Lemma ev_trans : forall t : tm, SO [] t <> None ->
    forall w', TX t = ta_ok w' -> forall rho w, EV rho t = Some (inr w) -> w = w'.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => SO [] t <> None ->
         forall w', TX t = ta_ok w' -> forall rho w, EV rho t = Some (inr w) -> w = w')
      _ _ _ _ _ _ _).
    - intros x H. exfalso. apply H. reflexivity.
    - intros f args HF H w' Ht rho w He. rewrite tr_sym in Ht. rewrite ev_sym in He.
      pose proof (so_sym_args V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I js [] f args H) as Ha.
      destruct (tr_list args) as [a|z] eqn:Ea; [|discriminate]. injection Ht as <-.
      destruct (ev_list V Ty En Sym Fk Att Gen Sk Obj Fk_eq_dec Att_eq_dec Gen_eq_dec
        Sk_eq_dec T A rho args) as [ws|] eqn:Ew; [|discriminate].
      injection He as <-. f_equal. clear H.
      revert a ws Ea Ew. induction args as [|u us IH]; intros a ws Ea Ew.
      + cbn in Ea, Ew. injection Ea as <-. injection Ew as <-. reflexivity.
      + inversion HF as [|u0 us0 Hu Hus]; subst. cbn [tr_list] in Ea. cbn [ev_list] in Ew.
        destruct (TX u) as [u'|z] eqn:Eu; [|discriminate].
        destruct (tr_list us) as [us'|z] eqn:Eus; [|discriminate]. injection Ea as <-.
        destruct (EV rho u) as [[?|wu]|] eqn:Evu; try discriminate.
        destruct (ev_list V Ty En Sym Fk Att Gen Sk Obj Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec T A rho us) as [wus|] eqn:Evus; [|discriminate].
        injection Ew as <-.
        rewrite (Hu (Ha u (or_introl eq_refl)) u' eq_refl rho wu Evu).
        rewrite (IH Hus (fun w Hw => Ha w (or_intror Hw)) us' wus eq_refl eq_refl).
        reflexivity.
    - intros a u IH H w' Ht rho w He. cbn [trans_x] in Ht. cbn [ims_eval] in He.
      destruct (talg_nf Fk_eq_dec Gen_eq_dec T u) as [x|] eqn:Enf; [|discriminate].
      injection Ht as <-. rewrite (ev_tnf u x rho Enf) in He.
      unfold talg_att_value in He.
      destruct (talg_gen_mem Att_eq_dec Sk_eq_dec (inr (x, a)) (talg_sks A));
        [|discriminate].
      injection He as <-. reflexivity.
    - intros k u IH H w' Ht. discriminate.
    - intros g H w' Ht. discriminate.
    - intros g H w' Ht rho w He. cbn [trans_x] in Ht. injection Ht as <-.
      cbn [ims_eval] in He. unfold talg_sk_value in He.
      destruct (talg_gen_mem Att_eq_dec Sk_eq_dec (inl g) (talg_sks A)); [|discriminate].
      injection He as <-. reflexivity.
    - intros o ty H w' Ht rho w He. cbn in Ht, He. injection Ht as <-.
      injection He as <-. reflexivity.
  Qed.

  Lemma tth_pv : forall (l' r' : ttm) ty,
    (l' = r' \/ In (l', r') (talg_eqs A)) ->
    TSO [] l' = Some (inl ty) -> TSO [] r' = Some (inl ty) -> TPV [] l' r'.
  Proof.
    intros l' r' ty [<-|Hi] Hl Hr.
    - eapply Spec.base_decide_sound.pv_refl; [exact tctx_nil|exact Hl].
    - assert (Hin : In ([], l', r') (Spec.base_decide_free.kb_eqs TTH)).
      { cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
          col_to_kb ims_talg_theory].
        apply in_map_iff. exists (Build_col_eq [] l' r'). split; [reflexivity|].
        assert (H0 : In (Build_col_eq [] l' r') (col_eqs (inst_collage (ims_talg_pres S A)))).
        { cbn [inst_collage col_eqs ims_talg_pres inst_eqs]. apply in_app_iff. right.
          apply in_map_iff. exists (Build_inst_eq l' r'). split; [reflexivity|].
          apply in_map_iff. exists (l', r'). split; [reflexivity|exact Hi]. }
        destruct ms; [exact H0|]. cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare
          col_eqs]. apply in_app_iff. left. exact H0. }
      eapply Spec.base_decide_sound.pv_ax; [exact Hin|exact tctx_nil|exact Hl|exact Hr].
  Qed.

  Lemma htt : forall (t : tm) ty, SO [] t = Some (inl ty) -> has_type_type t = Some true.
  Proof.
    intros t ty H. destruct t as [x|f args|a u|k u|g|g|o ty0]; try reflexivity.
    - discriminate H.
    - unfold Spec.base_decide_sound.sort_of in H. apply ks_fk_inv in H as [s0 [Hl _]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb ims_theory] in Hl. rewrite fk_lk in Hl.
      destruct (key_lookup Fk_eq_dec k (col_fks DC)); discriminate.
    - unfold Spec.base_decide_sound.sort_of in H. apply ks_gen_iff in H.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb ims_theory] in H. rewrite gen_lk in H.
      destruct (key_lookup Gen_eq_dec g (col_gens DC)); discriminate.
  Qed.

  Lemma ta_split : exists e1 e2,
    talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec T (col_eqs C) = ta_ok e1 /\
    talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (Spec.base_schema.sch_eqs S) = ta_ok e2 /\
    talg_eqs A = e1 ++ e2.
  Proof.
    pose proof Hta as H. unfold talg_of in H.
    destruct (talg_col_eqs _ _ _ _ _ _ _ _ T (col_eqs C)) as [e1|w]; [|discriminate].
    destruct (talg_sch_eqs _ _ _ _ _ _ _ _ _ T _) as [e2|w]; [|discriminate].
    injection H as <-. exists e1, e2. auto.
  Qed.

  Lemma col_cover : forall es k,
    talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec T es = ta_ok k ->
    forall ce, In ce es -> ceq_ctx ce = [] -> has_type_type (ceq_lhs ce) = Some true ->
    exists k', TEQ (ceq_lhs ce) (ceq_rhs ce) = ta_ok k' /\ incl k' k.
  Proof.
    induction es as [|ce0 es IH]; intros k E ce Hi Hc Hh; [destruct Hi|].
    cbn [talg_col_eqs] in E. destruct Hi as [->|Hi].
    - rewrite Hc, Hh in E.
      destruct (TEQ (ceq_lhs ce) (ceq_rhs ce)) as [k1|w]; [|discriminate].
      destruct (talg_col_eqs _ _ _ _ _ _ _ _ T es) as [k2|w]; [|discriminate].
      injection E as <-. exists k1. split; [reflexivity|]. intros p Hp.
      apply in_app_iff. left. exact Hp.
    - destruct (ceq_ctx ce0) as [|c0 cs].
      + destruct (has_type_type (ceq_lhs ce0)) as [[|]|]; [| |discriminate].
        * destruct (TEQ (ceq_lhs ce0) (ceq_rhs ce0)) as [k1|w]; [|discriminate].
          destruct (talg_col_eqs _ _ _ _ _ _ _ _ T es) as [k2|w]; [|discriminate].
          injection E as <-. destruct (IH k2 eq_refl ce Hi Hc Hh) as [k' [H1 H2]].
          exists k'. split; [exact H1|]. intros p Hp. apply in_app_iff. right. exact (H2 p Hp).
        * exact (IH k E ce Hi Hc Hh).
      + exact (IH k E ce Hi Hc Hh).
  Qed.

  Lemma teq_ok : forall (l r : tm) k, TEQ l r = ta_ok k ->
    exists l' r', TX l = ta_ok l' /\ TX r = ta_ok r' /\ (l' = r' \/ In (l', r') k).
  Proof.
    intros l r k E. pose proof E as E0. unfold trans_eq in E0.
    destruct (TX l) as [l'|w] eqn:El; [|discriminate].
    destruct (TX r) as [r'|w] eqn:Er; [|discriminate].
    exists l', r'. split; [reflexivity|]. split; [reflexivity|].
    exact (Proofs.delta_pres_obs_eqs.dpo_teq_cover V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T l r k l' r' E El Er).
  Qed.

  (* a closed term of a type: its value is its translation *)
  Lemma closed_ty : forall (u : tm) ty rho u', SO [] u = Some (inl ty) ->
    TX u = ta_ok u' -> forall rho',
    EV rho u = Some (inr u') /\ TSO [] u' = Some (inl ty) /\
    EV rho' u = Some (inr u').
  Proof.
    intros u ty rho u' Hs Ht rho'.
    assert (Hv : forall r1 r2, VS [] r1 r2) by (intros r1 r2 x s0 H; discriminate H).
    destruct (part1_gen u [] (inl ty) rho rho Hs (Hv rho rho)) as [v [v' [E1 [_ Sv]]]].
    destruct (part1_gen u [] (inl ty) rho' rho' Hs (Hv rho' rho')) as [z [z' [E3 [_ Sz]]]].
    destruct v as [?|w]; [destruct Sv|]. destruct z as [?|w2]; [destruct Sz|].
    destruct v' as [?|w']; [destruct Sv|].
    pose proof (ev_trans u ltac:(congruence) u' Ht rho w E1) as Q1. subst w.
    pose proof (ev_trans u ltac:(congruence) u' Ht rho' w2 E3) as Q2. subst w2.
    split; [exact E1|]. split; [exact (proj1 Sv)|exact E3].
  Qed.

  Lemma ground_ty : forall ce ty rho,
    In ce (col_eqs C) -> ceq_ctx ce = [] ->
    SO [] (ceq_lhs ce) = Some (inl ty) -> SO [] (ceq_rhs ce) = Some (inl ty) ->
    HOLDS (inl ty) rho rho (ceq_lhs ce) (ceq_rhs ce).
  Proof.
    intros ce ty rho Hi Hc Hl Hr.
    destruct ta_split as [e1 [e2 [E1 [E2 E3]]]].
    destruct (col_cover _ _ E1 ce Hi Hc (htt _ _ Hl)) as [k [Hk Hinc]].
    destruct (teq_ok _ _ _ Hk) as [l' [r' [Tl [Tr Hc']]]].
    destruct (closed_ty _ _ rho _ Hl Tl rho) as [Vl [Sl _]].
    destruct (closed_ty _ _ rho _ Hr Tr rho) as [Vr [Sr _]].
    exists (inr l'), (inr r'). split; [exact Vl|]. split; [exact Vr|].
    cbn. unfold ims_talg_sort, ims_talg_provable. split; [exact Sl|]. split; [exact Sr|].
    apply (tth_pv l' r' ty); [|exact Sl|exact Sr].
    destruct Hc' as [<-|Hc']; [left; reflexivity|right]. rewrite E3.
    apply in_app_iff. left. exact (Hinc _ Hc').
  Qed.

  Lemma subst1_eq : forall (sigma : V -> tm) v s0 (t : tm),
    SO [(v, s0)] t <> None ->
    Spec.base_decide_sound.tm_subst sigma t = subst1 V_eq_dec v (sigma v) t.
  Proof.
    intros sigma v s0.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => SO [(v, s0)] t <> None ->
         Spec.base_decide_sound.tm_subst sigma t = subst1 V_eq_dec v (sigma v) t)
      _ _ _ _ _ _ _).
    - intros x H. unfold Spec.base_decide_sound.sort_of in H. cbn in H |- *.
      destruct (V_eq_dec x v) as [->|N]; [reflexivity|congruence].
    - intros f args HF H. rewrite tm_subst_sym'. cbn [subst1]. f_equal.
      pose proof (so_sym_args V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I js _ f args H) as Ha.
      apply map_ext_in. intros u Hu. rewrite Forall_forall in HF. exact (HF u Hu (Ha u Hu)).
    - intros a u IH H. cbn [Spec.base_decide_sound.tm_subst subst1]. f_equal. apply IH.
      exact (proj1 (so_un_arg V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I js _ (t_att a u))
        a u eq_refl H).
    - intros k u IH H. cbn [Spec.base_decide_sound.tm_subst subst1]. f_equal. apply IH.
      exact (proj2 (so_un_arg V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I js _ (t_fk k u))
        k u eq_refl H).
    - intros g _. reflexivity.
    - intros g _. reflexivity.
    - intros o ty _. reflexivity.
  Qed.

  Lemma so_one_var : forall v s0 y s, SO [(v, s0)] (t_var y) = Some s -> y = v /\ s = s0.
  Proof.
    intros v s0 y s H. unfold Spec.base_decide_sound.sort_of in H. cbn in H.
    destruct (V_eq_dec y v) as [->|N]; [|discriminate]. injection H as <-. auto.
  Qed.

  Lemma so_the_var : forall v s0, SO [(v, s0)] (t_var v) = Some s0.
  Proof.
    intros v s0. unfold Spec.base_decide_sound.sort_of. cbn.
    destruct (V_eq_dec v v); [reflexivity|congruence].
  Qed.

  Lemma sie_false : forall (t : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) v en ty,
    SO [(v, inr en)] (col_sch_lift t) = Some (inl ty) -> sch_side_is_entity t = false.
  Proof.
    intros t v en ty H. destruct t as [x|f args|a u|k u|g|g|o ty0]; try reflexivity.
    - cbn [col_sch_lift] in H. apply so_one_var in H as [_ H]. discriminate.
    - cbn [col_sch_lift] in H.
      unfold Spec.base_decide_sound.sort_of in H. apply ks_fk_inv in H as [s0 [Hl _]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb ims_theory] in Hl. rewrite fk_lk in Hl.
      destruct (key_lookup Fk_eq_dec k (col_fks DC)); discriminate.
  Qed.

  Lemma sch_ty : forall e ty rho,
    In e (Spec.base_schema.sch_eqs S) ->
    SO [(Spec.base_schema.sch_eq_var e, inr (Spec.base_schema.sch_eq_en e))]
      (col_sch_lift (Spec.base_schema.sch_eq_lhs e)) = Some (inl ty) ->
    SO [(Spec.base_schema.sch_eq_var e, inr (Spec.base_schema.sch_eq_en e))]
      (col_sch_lift (Spec.base_schema.sch_eq_rhs e)) = Some (inl ty) ->
    VS [(Spec.base_schema.sch_eq_var e, inr (Spec.base_schema.sch_eq_en e))] rho rho ->
    HOLDS (inl ty) rho rho (col_sch_lift (Spec.base_schema.sch_eq_lhs e))
      (col_sch_lift (Spec.base_schema.sch_eq_rhs e)).
  Proof.
    intros e ty rho Hin Hl Hr Hvs.
    set (v := Spec.base_schema.sch_eq_var e) in *.
    set (en := Spec.base_schema.sch_eq_en e) in *.
    set (L := col_sch_lift (Spec.base_schema.sch_eq_lhs e)) in *.
    set (R := col_sch_lift (Spec.base_schema.sch_eq_rhs e)) in *.
    pose proof (Hvs v (inr en) (so_the_var v (inr en))) as Hv0.
    pose proof Hv0 as Hv1.
    destruct (rho v) as [x|w] eqn:Ex; [|destruct Hv1].
    destruct Hv1 as [Hx _].
    destruct ta_split as [e1 [e2 [E1 [E2 E3]]]].
    destruct (proj2 (Proofs.delta_pres_obs_eqs.dpo_sch_eqs_in V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T _ e2 E2)
      e x Hin (sie_false _ _ _ _ Hl) Hx) as [q [k [Hq [Hk Hinc]]]].
    destruct (teq_ok _ _ _ Hk) as [l' [r' [Tl [Tr Hc']]]].
    set (sigma := rep_sub rho).
    assert (Hsv : sigma v = q) by (unfold sigma, rep_sub; rewrite Ex, Hq; reflexivity).
    assert (Hm : Spec.base_decide_sound.ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th []
        [(v, inr en)] sigma).
    { intros y s Hy. apply so_one_var in Hy as [-> ->].
      apply sort_ic_dc. rewrite <- Ex in Hv0.
      exact (proj2 (rep_sub_ev rho v en Hv0 rho)). }
    assert (Hsg : forall y s, SO [(v, inr en)] (t_var y) = Some s ->
               EV rho (sigma y) = Some (rho y)).
    { intros y s Hy. apply so_one_var in Hy as [-> ->]. rewrite <- Ex in Hv0.
      exact (proj1 (rep_sub_ev rho v en Hv0 rho)). }
    assert (Gl : forall t, SO [(v, inr en)] t = Some (inl ty) ->
        TX (subst1 V_eq_dec v q t) = ta_ok l' \/ TX (subst1 V_eq_dec v q t) = ta_ok r' ->
        forall z, TX (subst1 V_eq_dec v q t) = ta_ok z ->
        EV rho t = Some (inr z) /\ TSO [] z = Some (inl ty)).
    { intros t Ht _ z Tz.
      assert (Su : SO [] (subst1 V_eq_dec v q t) = Some (inl ty)).
      { rewrite <- Hsv, <- (subst1_eq sigma v (inr en) t ltac:(congruence)).
        rewrite (Proofs.base_decide_sound.sort_subst _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
          th [] _ sigma Hm t); [exact Ht|congruence]. }
      destruct (closed_ty _ _ rho _ Su Tz rho) as [Vz [Sz _]].
      split; [|exact Sz].
      rewrite <- (ev_subst V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T A js
        sigma _ rho rho Hsg t ltac:(congruence)).
      rewrite (subst1_eq sigma v (inr en) t ltac:(congruence)), Hsv. exact Vz. }
    destruct (Gl L Hl (or_introl Tl) l' Tl) as [Vl Sl].
    destruct (Gl R Hr (or_intror Tr) r' Tr) as [Vr Sr].
    exists (inr l'), (inr r'). split; [exact Vl|]. split; [exact Vr|].
    cbn. unfold ims_talg_sort, ims_talg_provable. split; [exact Sl|]. split; [exact Sr|].
    apply (tth_pv l' r' ty); [|exact Sl|exact Sr].
    destruct Hc' as [<-|Hc']; [left; reflexivity|right]. rewrite E3.
    apply in_app_iff. right. exact (Hinc _ Hc').
  Qed.

  (* ================= part (2): the typeside equations ================= *)

  Local Notation TL := (@col_ts_lift V Ty Sym Empty_set Empty_set Empty_set
    (talg_gen Sk Att) Obj).
  Local Notation tst := (Spec.base_typeside.ts_term V Ty Sym Obj).

  Lemma f2_map {X Y Z W W' B : Type} (F : X -> Y) (G : X -> Z) (h1 : B -> W) (h2 : B -> W')
      (R1 : Y -> W -> Prop) (R2 : Z -> W' -> Prop) :
    (forall b b', h1 b = h1 b' -> b = b') ->
    forall (args : list X),
    Forall (fun u => forall z, R1 (F u) z -> exists b, z = h1 b /\ R2 (G u) (h2 b)) args ->
    forall bs, Forall2 R1 (map F args) (map h1 bs) -> Forall2 R2 (map G args) (map h2 bs).
  Proof.
    intros Hinj args HF. induction HF as [|u us Pu _ IH]; intros [|b bs] H;
      cbn in H |- *; inversion H as [|u0 s1 us0 ss0 Hu Hus]; subst.
    - constructor.
    - destruct (Pu _ Hu) as [b' [E1 E2]]. apply Hinj in E1. subst b'.
      constructor; [exact E2|]. exact (IH bs Hus).
  Qed.

  Lemma lift_sym : forall f (args : list tst),
    (col_ts_lift (t_sym f args) : tm) = t_sym f (map col_ts_lift args).
  Proof. reflexivity. Qed.
  Lemma lift_sym' : forall f (args : list tst),
    TL (t_sym f args) = t_sym f (map TL args).
  Proof. reflexivity. Qed.

  Lemma ts_sort : forall (ctx : Spec.base_typeside.ts_ctx V Ty) (L : tst) s,
    SO (ts_ctx_to_col ctx) (col_ts_lift L) = Some s ->
    exists ty, s = inl ty /\ TSO (ts_ctx_to_col ctx) (TL L) = Some (inl ty).
  Proof.
    intros ctx.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
      Empty_set Empty_set Obj
      (fun L => forall s, SO (ts_ctx_to_col ctx) (col_ts_lift L) = Some s ->
         exists ty, s = inl ty /\ TSO (ts_ctx_to_col ctx) (TL L) = Some (inl ty))
      _ _ _ _ _ _ _).
    - intros x s H. unfold Spec.base_decide_sound.sort_of in H |- *.
      cbn [col_ts_lift Spec.base_decide_cong.kb_sort] in H |- *.
      rewrite ctx_ts in H |- *.
      destruct (key_lookup V_eq_dec x ctx) as [ty|]; cbn in H; [|discriminate].
      injection H as <-. exists ty. auto.
    - intros f args HF s H. rewrite lift_sym in H. rewrite lift_sym'.
      unfold Spec.base_decide_sound.sort_of in H |- *.
      apply ks_sym_iff in H as [ss [Hl Hf]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb ims_theory] in Hl. rewrite sym_lk, dc_sig in Hl.
      destruct (key_lookup Sym_eq_dec f (Spec.base_sig.sig_syms
        (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S)))) as [[as0 r]|] eqn:Ef;
        cbn in Hl; [|discriminate].
      injection Hl as <- <-. exists r. split; [reflexivity|].
      apply ks_sym_iff. exists (map inl as0). split.
      + cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
          col_to_kb ims_talg_theory]. rewrite sym_lk, tc_sig, Ef. reflexivity.
      + refine (f2_map col_ts_lift TL inl inl _ _ _ args _ as0 Hf).
        * intros b b' E. injection E as E. exact E.
        * rewrite Forall_forall in HF |- *. intros u Hu z Hz. exact (HF u Hu z Hz).
    - intros a. destruct a.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros o ty s H. cbn [col_ts_lift] in H |- *.
      unfold Spec.base_decide_sound.sort_of in H |- *.
      apply ks_obj_iff in H.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb ims_theory] in H.
      apply obj_lk_some in H as [E Hin]. injection E as E. subst s.
      exists ty. split; [reflexivity|].
      apply ks_obj_iff.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb ims_talg_theory].
      apply obj_lk_in. apply tc_objs, dc_objs, Hin.
  Qed.

  Definition tsig (rho : V -> val) (x : V) : ttm :=
    match rho x with inr w => w | inl _ => t_var x end.

  Lemma ts_ev : forall (ctx : Spec.base_typeside.ts_ctx V Ty) rho,
    (forall x ty, key_lookup V_eq_dec x ctx = Some ty -> exists w, rho x = inr w) ->
    forall L : tst, SO (ts_ctx_to_col ctx) (col_ts_lift L) <> None ->
    EV rho (col_ts_lift L) =
      Some (inr (Spec.base_decide_sound.tm_subst (tsig rho) (TL L))).
  Proof.
    intros ctx rho Hr.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
      Empty_set Empty_set Obj
      (fun L => SO (ts_ctx_to_col ctx) (col_ts_lift L) <> None ->
         EV rho (col_ts_lift L) =
           Some (inr (Spec.base_decide_sound.tm_subst (tsig rho) (TL L))))
      _ _ _ _ _ _ _).
    - intros x H. unfold Spec.base_decide_sound.sort_of in H.
      cbn [col_ts_lift Spec.base_decide_cong.kb_sort] in H. rewrite ctx_ts in H.
      destruct (key_lookup V_eq_dec x ctx) as [ty|] eqn:E; cbn in H; [|congruence].
      destruct (Hr x ty E) as [w Ew]. cbn [col_ts_lift ims_eval
        Spec.base_decide_sound.tm_subst]. unfold tsig. rewrite Ew. reflexivity.
    - intros f args HF H. rewrite lift_sym in H |- *. rewrite lift_sym'.
      rewrite ev_sym, tm_subst_sym'.
      pose proof (so_sym_args V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I js _ f _ H) as Ha.
      clear H.
      assert (E : ev_list V Ty En Sym Fk Att Gen Sk Obj Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec T A rho (map col_ts_lift args)
        = Some (map (Spec.base_decide_sound.tm_subst (tsig rho)) (map TL args))).
      { revert Ha. induction HF as [|u us Pu _ IH]; intros Ha; [reflexivity|].
        cbn [map ev_list]. rewrite (Pu (Ha _ (or_introl eq_refl))).
        rewrite IH; [reflexivity|]. intros u0 Hu0. apply Ha. right. exact Hu0. }
      rewrite E. rewrite map_map. reflexivity.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros o ty _. reflexivity.
  Qed.

  Lemma ts_tys : forall ctx : Spec.base_typeside.ts_ctx V Ty,
    Spec.base_decide_sound.ctx_declared th (ts_ctx_to_col ctx) ->
    Spec.base_decide_sound.ctx_declared TTH (ts_ctx_to_col ctx).
  Proof.
    intros ctx H x s Hin. unfold ts_ctx_to_col in Hin.
    apply in_map_iff in Hin as [[y ty] [E Hin]]. cbn in E. injection E as E1 E2.
    subst x s.
    assert (H1 : In (y, inl ty) (ts_ctx_to_col ctx : dp_ctx V Ty En)).
    { unfold ts_ctx_to_col. apply in_map_iff. exists (y, ty). auto. }
    specialize (H y _ H1).
    assert (Ht : forall s0, In s0 (Spec.base_decide_free.kb_tys th) ->
      In s0 (map inl (Spec.base_sig.sig_sorts (Spec.base_typeside.ts_sig
        (Spec.base_schema.sch_ts S))) ++ map inr (Spec.base_schema.sch_ens S)))
      by (intros s0 Hs0; destruct js; exact Hs0).
    assert (G : forall s0, In s0 (map inl (Spec.base_sig.sig_sorts
        (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S)))) ->
        In s0 (Spec.base_decide_free.kb_tys TTH))
      by (intros s0 Hs0; destruct ms; apply in_app_iff; left; exact Hs0).
    apply Ht in H. apply in_app_iff in H as [H|H].
    - apply G. apply in_map_iff in H as [ty' [E H]].
      injection E as ->. apply in_map. exact H.
    - apply in_map_iff in H as [en [E _]]. discriminate.
  Qed.

  Lemma ts_case : forall e ty rho,
    In e (Spec.base_typeside.ts_eqs (Spec.base_schema.sch_ts S)) ->
    Spec.base_decide_sound.ctx_declared th (ts_ctx_to_col (Spec.base_typeside.ts_eq_ctx e)) ->
    SO (ts_ctx_to_col (Spec.base_typeside.ts_eq_ctx e))
      (col_ts_lift (Spec.base_typeside.ts_eq_lhs e)) = Some (inl ty) ->
    SO (ts_ctx_to_col (Spec.base_typeside.ts_eq_ctx e))
      (col_ts_lift (Spec.base_typeside.ts_eq_rhs e)) = Some (inl ty) ->
    VS (ts_ctx_to_col (Spec.base_typeside.ts_eq_ctx e)) rho rho ->
    HOLDS (inl ty) rho rho (col_ts_lift (Spec.base_typeside.ts_eq_lhs e))
      (col_ts_lift (Spec.base_typeside.ts_eq_rhs e)).
  Proof.
    intros e ty rho Hin Hcd Hl Hr Hvs.
    set (ctx := Spec.base_typeside.ts_eq_ctx e) in *.
    set (L := Spec.base_typeside.ts_eq_lhs e) in *.
    set (R := Spec.base_typeside.ts_eq_rhs e) in *.
    assert (Hx : forall x ty0, key_lookup V_eq_dec x ctx = Some ty0 ->
      exists w, rho x = inr w /\ TSO [] w = Some (inl ty0)).
    { intros x ty0 E.
      assert (Sx : SO (ts_ctx_to_col ctx) (t_var x) = Some (inl ty0)).
      { unfold Spec.base_decide_sound.sort_of.
        cbn [Spec.base_decide_cong.kb_sort]. rewrite ctx_ts, E. reflexivity. }
      pose proof (Hvs x _ Sx) as Hs. destruct (rho x) as [?|w]; [destruct Hs|].
      exists w. split; [reflexivity|exact (proj1 Hs)]. }
    assert (Hx' : forall x ty0, key_lookup V_eq_dec x ctx = Some ty0 ->
      exists w, rho x = inr w).
    { intros x ty0 E. destruct (Hx x ty0 E) as [w [Ew _]]. exists w. exact Ew. }
    assert (Hm : Spec.base_decide_sound.ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec
        Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
        Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
        Obj_eq_dec Spec.base_talg.empty_set_eq_dec TTH [] (ts_ctx_to_col ctx) (tsig rho)).
    { intros x s Hs. unfold Spec.base_decide_sound.sort_of in Hs.
      cbn [Spec.base_decide_cong.kb_sort] in Hs. rewrite ctx_ts in Hs.
      destruct (key_lookup V_eq_dec x ctx) as [ty0|] eqn:E; cbn in Hs; [|discriminate].
      injection Hs as <-. destruct (Hx x ty0 E) as [w [Ew Sw]].
      unfold tsig. rewrite Ew. exact Sw. }
    destruct (ts_sort ctx L _ Hl) as [ty1 [E1 Tl]]. injection E1 as <-.
    destruct (ts_sort ctx R _ Hr) as [ty1 [E1 Tr]]. injection E1 as <-.
    assert (Sl : TSO [] (Spec.base_decide_sound.tm_subst (tsig rho) (TL L)) = Some (inl ty)).
    { rewrite (Proofs.base_decide_sound.sort_subst _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
        Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
        Obj_eq_dec Spec.base_talg.empty_set_eq_dec
        TTH [] _ (tsig rho) Hm (TL L)); [exact Tl|congruence]. }
    assert (Sr : TSO [] (Spec.base_decide_sound.tm_subst (tsig rho) (TL R)) = Some (inl ty)).
    { rewrite (Proofs.base_decide_sound.sort_subst _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
        Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
        Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
        Obj_eq_dec Spec.base_talg.empty_set_eq_dec
        TTH [] _ (tsig rho) Hm (TL R)); [exact Tr|congruence]. }
    exists (inr (Spec.base_decide_sound.tm_subst (tsig rho) (TL L))),
           (inr (Spec.base_decide_sound.tm_subst (tsig rho) (TL R))).
    split; [exact (ts_ev ctx rho Hx' L ltac:(congruence))|].
    split; [exact (ts_ev ctx rho Hx' R ltac:(congruence))|].
    cbn. unfold ims_talg_sort, ims_talg_provable. split; [exact Sl|]. split; [exact Sr|].
    assert (Hin' : In (ts_ctx_to_col ctx, TL L, TL R) (Spec.base_decide_free.kb_eqs TTH)).
    { cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
        col_to_kb ims_talg_theory].
      apply in_map_iff. exists (ts_eq_to_col e). split; [reflexivity|].
      assert (H0 : In (ts_eq_to_col e) (col_eqs (inst_collage (ims_talg_pres S A)))).
      { cbn [inst_collage col_eqs sch_collage ims_talg_pres inst_sch].
        apply in_app_iff. left. apply in_app_iff. right. apply in_map. exact Hin. }
      destruct ms; [exact H0|]. cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare
        col_eqs]. apply in_app_iff. left. exact H0. }
    eapply Spec.base_decide_sound.pv_subst with (theta := ts_ctx_to_col ctx);
      [|exact tctx_nil|exact Hm].
    eapply Spec.base_decide_sound.pv_ax; [exact Hin'|exact (ts_tys ctx Hcd)|exact Tl|exact Tr].
  Qed.

  (* ================= part (2): assembly ================= *)

  Lemma dc_eqs_cases : forall ce, In ce (col_eqs DC) ->
    In ce (col_eqs IC) \/ (ceq_ctx ce = [] /\ ceq_lhs ce = ceq_rhs ce).
  Proof.
    intros ce H. destruct js as [|j js'] eqn:Ej; [left; exact H|].
    cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare col_eqs] in H.
    apply in_app_iff in H as [H|H]; [left; exact H|right].
    apply in_map_iff in H as [p [E _]]. subst ce. cbn. auto.
  Qed.

  Lemma ent_ic : forall c (l r : tm) e rho,
    In (Build_col_eq c l r) (col_eqs IC) ->
    Spec.base_decide_sound.ctx_declared th c ->
    (forall x s, SO c (t_var x) = Some s -> exists en, s = inr en) ->
    VS c rho rho -> SO c l = Some (inr e) -> SO c r = Some (inr e) ->
    HOLDS (inr e) rho rho l r.
  Proof.
    intros c l r e rho H Hcd Hent Hv Hl Hr.
    assert (Ho : forall t, (In (Build_col_eq c l r) (col_eqs IC)) ->
      t = l \/ t = r -> forall p, In p (term_objs t) -> In p (col_objs IC)).
    { intros t H0 Ht p Hp. unfold col_objs. apply in_flat_map.
      exists (Build_col_eq c l r). split; [exact H0|]. cbn. apply in_app_iff.
      destruct Ht as [->| ->]; [left|right]; exact Hp. }
    apply (ent_eq c l r e rho).
    - cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory col_to_kb].
      apply in_map_iff. exists (Build_col_eq c l r). split; [reflexivity|exact H].
    - exact (cd_dc_ic c Hcd).
    - exact Hent.
    - exact Hv.
    - exact Hl.
    - exact Hr.
    - exact (sort_dc_ic l c _ (Ho l H (or_introl eq_refl)) Hl).
    - exact (sort_dc_ic r c _ (Ho r H (or_intror eq_refl)) Hr).
  Qed.

  Lemma part2_gen : forall c (l r : tm) s rho rho',
      In (c, l, r) (Spec.base_decide_free.kb_eqs th) ->
      Spec.base_decide_sound.ctx_declared th c ->
      SO c l = Some s -> SO c r = Some s -> VS c rho rho' ->
      HOLDS s rho rho' l r.
  Proof.
    intros c l r s rho rho' Hin Hcd Hl Hr Hv.
    assert (Hv0 : VS c rho rho) by (eapply vs_l; exact Hv).
    assert (H0 : HOLDS s rho rho l r).
    { cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory
        col_to_kb ims_theory] in Hin.
      apply in_map_iff in Hin as [[c0 l0 r0] [Ece Hce]].
      unfold col_eq_to_kb in Ece. cbn in Ece. injection Ece as E1 E2 E3. subst c0 l0 r0.
      destruct (dc_eqs_cases _ Hce) as [Hic|[Ec El]]; cbn in *.
      2:{ subst c r. exact (part1_gen l [] s rho rho Hl Hv0). }
      pose proof Hic as Hic0.
      cbn [inst_collage col_eqs sch_collage] in Hic.
      rewrite !in_app_iff in Hic. destruct Hic as [[Hs|Ht]|Hi].
      - apply in_map_iff in Hs as [e [Ee He]]. unfold sch_eq_to_col in Ee.
        injection Ee as E1 E2 E3. subst c l r.
        destruct s as [ty|en].
        + exact (sch_ty e ty rho He Hl Hr Hv0).
        + refine (ent_ic _ _ _ en rho Hic0 Hcd _ Hv0 Hl Hr).
          intros x s Hx. apply so_one_var in Hx as [_ ->]. eexists; reflexivity.
      - apply in_map_iff in Ht as [e [Ee He]]. unfold ts_eq_to_col in Ee.
        injection Ee as E1 E2 E3. subst c l r.
        destruct (ts_sort _ _ _ Hl) as [ty [-> _]].
        exact (ts_case e ty rho He Hcd Hl Hr Hv0).
      - apply in_map_iff in Hi as [e [Ee He]]. unfold inst_eq_to_col in Ee.
        injection Ee as E1 E2 E3. subst c l r.
        destruct s as [ty|en].
        + exact (ground_ty _ ty rho (HCe e He) eq_refl Hl Hr).
        + refine (ent_ic _ _ _ en rho Hic0 Hcd _ Hv0 Hl Hr).
          intros x s Hx. discriminate Hx. }
    destruct H0 as [v [v' [E1 [E2 S1]]]].
    destruct (part1_gen r c s rho rho' Hr Hv) as [w [w' [E3 [E4 S2]]]].
    rewrite E2 in E3. injection E3 as <-.
    exists v, w'. split; [exact E1|]. split; [exact E4|].
    eapply same_trans; [exact S1|exact S2].
  Qed.

End Part1G.
(* ================================================================== *)
(* Part B: from the model to sbc_talg_eq.                             *)
(* ================================================================== *)

From CqlCoq Require Spec.sigma_pointwise Spec.base_schema_check
  Spec.base_instance_check Spec.lit_bridge Spec.sigma_tables.
From CqlCoq Require Import Spec.base_schema Spec.sigma_by_chase
  Proofs.sigma_by_chase_iface.
From CqlCoq Require Proofs.sigma_by_chase_iface2 Proofs.lit_bridge_b1
  Proofs.lit_bridge_b2 Proofs.eval_id_law_c4_lits Proofs.base_schema_check
  Proofs.base_instance_check.

Scheme sb_pv_mut := Induction for Spec.base_decide_sound.provable Sort Prop
  with sb_pa_mut := Induction for Spec.base_decide_sound.provable_args Sort Prop.

(* ---------------- provable does not depend on the deciders ---------------- *)

Lemma sw_if {X : Type} (d e : forall x y : X, {x = y} + {x <> y}) (x y : X) :
  (if d x y then true else false) = (if e x y then true else false).
Proof. destruct (d x y), (e x y); congruence. Qed.

(* The argument check of kb_sort's symbol case, as a function. *)
Definition sw_aok {X S : Type} (eqs : S -> S -> bool) (sf : X -> option S)
    : list X -> list S -> bool :=
  fix go (ts : list X) (ss : list S) {struct ts} : bool :=
  match ts, ss with
  | [], [] => true
  | u :: ts', s :: ss' =>
      match sf u with
      | Some s' => andb (eqs s s') (go ts' ss')
      | None => false
      end
  | _, _ => false
  end.

Lemma sw_aok_cons {X S : Type} (eqs : S -> S -> bool) (sf : X -> option S)
    u ts s ss :
  sw_aok eqs sf (u :: ts) (s :: ss) =
  match sf u with
  | Some s' => andb (eqs s s') (sw_aok eqs sf ts ss)
  | None => false
  end.
Proof. reflexivity. Qed.

Section Swap.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variables (dV eV : forall x y : V, {x = y} + {x <> y})
            (dTy eTy : forall x y : Ty, {x = y} + {x <> y})
            (dSym eSym : forall x y : Sym, {x = y} + {x <> y})
            (dFk eFk : forall x y : Fk, {x = y} + {x <> y})
            (dAtt eAtt : forall x y : Att, {x = y} + {x <> y})
            (dGen eGen : forall x y : Gen, {x = y} + {x <> y})
            (dSk eSk : forall x y : Sk, {x = y} + {x <> y})
            (dObj eObj : forall x y : Obj, {x = y} + {x <> y})
            (dEn eEn : forall x y : En, {x = y} + {x <> y}).

  Local Notation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Notation KSd := (Spec.base_decide_cong.kb_sort dV dTy dSym dFk dAtt
    dGen dSk dObj dEn).
  Local Notation KSe := (Spec.base_decide_cong.kb_sort eV eTy eSym eFk eAtt
    eGen eSk eObj eEn).

  Lemma sw_head (h1 h2 : head Ty Sym Fk Att Gen Sk Obj) :
    Spec.base_decide_cong.head_eqb _ _ _ _ _ _ _ dTy dSym dFk dAtt dGen dSk dObj h1 h2
    = Spec.base_decide_cong.head_eqb _ _ _ _ _ _ _ eTy eSym eFk eAtt eGen eSk eObj h1 h2.
  Proof.
    destruct h1, h2; cbn; try reflexivity; try apply sw_if.
    match goal with |- context [dTy ?a ?b] => destruct (dTy a b) end;
    match goal with |- context [eTy ?a ?b] => destruct (eTy a b) end;
    try congruence. apply sw_if.
  Qed.

  Lemma sw_srt (s1 s2 : Ty + En) :
    Spec.base_decide_cong.srt_eqb dTy dEn s1 s2
    = Spec.base_decide_cong.srt_eqb eTy eEn s1 s2.
  Proof. destruct s1, s2; cbn; try reflexivity; apply sw_if. Qed.

  Lemma sw_look h (l : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))) :
    Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj dTy dSym dFk dAtt dGen dSk dObj h l
    = Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj eTy eSym eFk eAtt eGen eSk eObj h l.
  Proof.
    induction l as [|[h' e] l IH]; [reflexivity|].
    cbn [Spec.base_decide_cong.sym_lookup]. rewrite sw_head, IH. reflexivity.
  Qed.

  Lemma sw_ctx x (c : dp_ctx V Ty En) :
    Spec.base_decide_cong.ctx_lookup _ _ _ dV x c
    = Spec.base_decide_cong.ctx_lookup _ _ _ eV x c.
  Proof.
    induction c as [|[y s] c IH]; [reflexivity|].
    cbn [Spec.base_decide_cong.ctx_lookup].
    destruct (dV x y), (eV x y); congruence.
  Qed.

  Lemma sw_ks_sym syms c f (args : list tm) :
    KSd syms c (t_sym f args)
    = match Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj dTy dSym dFk dAtt
              dGen dSk dObj (h_sym f) syms with
      | Some (ss, r) =>
          if sw_aok (Spec.base_decide_cong.srt_eqb dTy dEn) (KSd syms c) args ss
          then Some r else None
      | None => None
      end.
  Proof. reflexivity. Qed.

  Lemma sw_ks_sym' syms c f (args : list tm) :
    KSe syms c (t_sym f args)
    = match Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj eTy eSym eFk eAtt
              eGen eSk eObj (h_sym f) syms with
      | Some (ss, r) =>
          if sw_aok (Spec.base_decide_cong.srt_eqb eTy eEn) (KSe syms c) args ss
          then Some r else None
      | None => None
      end.
  Proof. reflexivity. Qed.

  Lemma sw_ks syms c : forall t : tm, KSd syms c t = KSe syms c t.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => KSd syms c t = KSe syms c t) _ _ _ _ _ _ _).
    - intros x. cbn [Spec.base_decide_cong.kb_sort]. apply sw_ctx.
    - intros f args HF. rewrite sw_ks_sym, sw_ks_sym', sw_look.
      destruct (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj eTy eSym eFk eAtt
              eGen eSk eObj (h_sym f) syms) as [[ss r]|]; [|reflexivity].
      assert (E : forall ss,
        sw_aok (Spec.base_decide_cong.srt_eqb dTy dEn) (KSd syms c) args ss
        = sw_aok (Spec.base_decide_cong.srt_eqb eTy eEn) (KSe syms c) args ss).
      { induction HF as [|u us Hu Hus IH]; intros ss0.
        - destruct ss0; reflexivity.
        - destruct ss0 as [|s0 ss0]; [reflexivity|].
          rewrite !sw_aok_cons, Hu.
          destruct (KSe syms c u); [|reflexivity].
          rewrite sw_srt, IH. reflexivity. }
      rewrite E. reflexivity.
    - intros a u IH. cbn [Spec.base_decide_cong.kb_sort].
      rewrite sw_look, IH.
      destruct (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj eTy eSym eFk eAtt
              eGen eSk eObj (h_att a) syms) as [[[|s0 [|]] r]|]; try reflexivity.
      destruct (KSe syms c u); [|reflexivity]. rewrite sw_srt. reflexivity.
    - intros k u IH. cbn [Spec.base_decide_cong.kb_sort].
      rewrite sw_look, IH.
      destruct (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj eTy eSym eFk eAtt
              eGen eSk eObj (h_fk k) syms) as [[[|s0 [|]] r]|]; try reflexivity.
      destruct (KSe syms c u); [|reflexivity]. rewrite sw_srt. reflexivity.
    - intros g. cbn [Spec.base_decide_cong.kb_sort]. rewrite sw_look. reflexivity.
    - intros g. cbn [Spec.base_decide_cong.kb_sort]. rewrite sw_look. reflexivity.
    - intros o ty. cbn [Spec.base_decide_cong.kb_sort]. rewrite sw_look. reflexivity.
  Qed.

  Local Notation SOd := (Spec.base_decide_sound.sort_of dV dTy dSym dFk dAtt
    dGen dSk dObj dEn).
  Local Notation SOe := (Spec.base_decide_sound.sort_of eV eTy eSym eFk eAtt
    eGen eSk eObj eEn).
  Local Notation PVd := (Spec.base_decide_sound.provable dV dTy dSym dFk dAtt
    dGen dSk dObj dEn).
  Local Notation PVe := (Spec.base_decide_sound.provable eV eTy eSym eFk eAtt
    eGen eSk eObj eEn).
  Local Notation PAe := (Spec.base_decide_sound.provable_args eV eTy eSym eFk eAtt
    eGen eSk eObj eEn).

  Lemma sw_so th c (t : tm) : SOd th c t = SOe th c t.
  Proof. unfold Spec.base_decide_sound.sort_of. apply sw_ks. Qed.

  Lemma sw_pv th c (t u : tm) : PVd th c t u -> PVe th c t u.
  Proof.
    intro H. revert c t u H.
    refine (sb_pv_mut V Ty En Sym Fk Att Gen Sk Obj dV dTy dSym dFk dAtt dGen
      dSk dObj dEn th
      (fun c t u _ => PVe th c t u) (fun c ts us _ => PAe th c ts us)
      _ _ _ _ _ _ _ _ _ _).
    - intros c0 t0 s0 Hd Hs. eapply Spec.base_decide_sound.pv_refl with (s := s0);
        [exact Hd | rewrite <- sw_so; exact Hs].
    - intros c0 t0 t1 _ IH. apply Spec.base_decide_sound.pv_symm. exact IH.
    - intros c0 t0 t1 t2 _ IH1 _ IH2. eapply Spec.base_decide_sound.pv_trans; eauto.
    - intros c0 l r s0 Hin Hd Hl Hr.
      eapply Spec.base_decide_sound.pv_ax with (s := s0).
      + exact Hin.
      + exact Hd.
      + rewrite <- sw_so. exact Hl.
      + rewrite <- sw_so. exact Hr.
    - intros c0 f ts us s0 Hd _ IH Hl Hr.
      eapply Spec.base_decide_sound.pv_sym with (s := s0).
      + exact Hd.
      + exact IH.
      + rewrite <- sw_so. exact Hl.
      + rewrite <- sw_so. exact Hr.
    - intros c0 a u0 u' s0 _ IH Hl Hr.
      eapply Spec.base_decide_sound.pv_att with (s := s0).
      + exact IH.
      + rewrite <- sw_so. exact Hl.
      + rewrite <- sw_so. exact Hr.
    - intros c0 k u0 u' s0 _ IH Hl Hr.
      eapply Spec.base_decide_sound.pv_fk with (s := s0).
      + exact IH.
      + rewrite <- sw_so. exact Hl.
      + rewrite <- sw_so. exact Hr.
    - intros gam theta t0 t1 sigma _ IH Hd Hm.
      eapply Spec.base_decide_sound.pv_subst.
      + exact IH.
      + exact Hd.
      + intros x s0 Hx. rewrite <- sw_so. apply Hm. rewrite sw_so. exact Hx.
    - intro c0. apply Spec.base_decide_sound.pa_nil.
    - intros c0 t0 u0 ts us _ IH1 _ IH2. apply Spec.base_decide_sound.pa_cons; assumption.
  Qed.

End Swap.

(* ---------------- the type algebra's two collages ---------------- *)

Lemma sb_ts_lift {V Ty Sym Sk Obj : Type} :
  forall t : term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj,
  @col_ts_lift V Ty Sym Empty_set Empty_set Empty_set Sk Obj t
  = sbc_sk_map (fun z : Empty_set => match z with end) t.
Proof.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
    Empty_set Empty_set Obj _ _ _ _ _ _ _ _).
  - intros x. reflexivity.
  - intros f args HF. cbn [col_ts_lift sbc_sk_map]. f_equal.
    apply map_ext_in. intros a Ha. rewrite Forall_forall in HF. exact (HF a Ha).
  - intros a u _. destruct a.
  - intros k u _. destruct k.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty. reflexivity.
Qed.

Lemma sb_talg_col {V Ty En Sym Fk Att Sk Obj : Type}
    (S : schema V Ty En Sym Fk Att Obj) (A : talg V Ty Sym Sk Att Obj) :
  inst_collage (ims_talg_pres S A) = sbc_talg_col (sch_ts S) A.
Proof.
  unfold inst_collage, sch_collage, ims_talg_pres, sbc_talg_col. cbn.
  f_equal. f_equal.
  - apply map_ext. intros e. unfold ts_eq_to_col, ts_ctx_to_col.
    rewrite !sb_ts_lift. reflexivity.
  - rewrite map_map. apply map_ext. intros p. reflexivity.
Qed.

(* ---------------- the full view's reading is the model's value ---------------- *)

Definition sb_rho {V Ty Sym Sk Att Obj : Type} (x : V)
    : ims_value V Ty Sym Sk Att Obj :=
  inr (t_var x).

Section Ev.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.

  Local Notation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Notation ttm := (talg_term V Ty Sym Sk Att Obj).
  Local Notation VW := (Proofs.sigma_by_chase_iface2.sbc2_full_view En_eq_dec
    Fk_eq_dec T A).
  Local Notation GR := (sat_gen Fk_eq_dec Gen_eq_dec T).
  Local Notation EV := (ims_eval Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec T A).
  Local Notation TR := (sbc_tr VW GR (@Some Sk)).

  Lemma sb_ev : forall (e : tm) y, sbc_ev VW GR e = Some y ->
    forall rho, EV rho e = Some (inl y).
  Proof.
    induction e; intros y H rho; try discriminate H.
    - cbn [sbc_ev] in H. destruct (sbc_ev VW GR e) as [z|] eqn:Ez; [|discriminate H].
      cbn [ims_eval]. rewrite (IHe z eq_refl rho).
      cbn [Proofs.sigma_by_chase_iface2.sbc2_full_view sv_fk] in H. rewrite H.
      reflexivity.
    - cbn [sbc_ev] in H. cbn [ims_eval]. rewrite H. reflexivity.
  Qed.

  Fixpoint sb_list (ts : list tm) : option (list ttm) :=
    match ts with
    | [] => Some []
    | a :: l' =>
        match TR a, sb_list l' with
        | Some a', Some r => Some (a' :: r)
        | _, _ => None
        end
    end.

  Lemma sb_sym f (args : list tm) :
    TR (t_sym f args) = option_map (t_sym f) (sb_list args).
  Proof. reflexivity.
  Qed.

  Lemma sb_tr : forall (t : tm) t', TR t = Some t' ->
    forall v, EV sb_rho t = Some v -> v = inr t'.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall t', TR t = Some t' ->
         forall v, EV sb_rho t = Some v -> v = inr t') _ _ _ _ _ _ _).
    - intros x t' H v Ev. cbn [sbc_tr] in H. injection H as <-.
      cbn [ims_eval] in Ev. injection Ev as <-. reflexivity.
    - intros f args HF t' H v Ev. rewrite sb_sym in H. rewrite ev_sym in Ev.
      destruct (sb_list args) as [a|] eqn:Ea; [|discriminate H].
      injection H as <-.
      destruct (ev_list V Ty En Sym Fk Att Gen Sk Obj Fk_eq_dec Att_eq_dec Gen_eq_dec
        Sk_eq_dec T A sb_rho args) as [ws|] eqn:Ew; [|discriminate Ev].
      injection Ev as <-.
      enough (Hw : ws = a) by (rewrite Hw; reflexivity).
      revert a ws Ea Ew. induction HF as [|u us Hu Hus IH]; intros a ws Ea Ew.
      + cbn in Ea, Ew. injection Ea as <-. injection Ew as <-. reflexivity.
      + cbn [sb_list] in Ea. cbn [ev_list] in Ew.
        destruct (TR u) as [u'|] eqn:Eu; [|discriminate Ea].
        destruct (sb_list us) as [us'|] eqn:Eus; [|discriminate Ea].
        injection Ea as <-.
        destruct (EV sb_rho u) as [[?|wu]|] eqn:Evu; try discriminate Ew.
        destruct (ev_list V Ty En Sym Fk Att Gen Sk Obj Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec T A sb_rho us) as [wus|] eqn:Evus; [|discriminate Ew].
        injection Ew as <-.
        pose proof (Hu u' eq_refl _ eq_refl) as E1. injection E1 as E1. subst wu.
        rewrite (IH us' wus eq_refl eq_refl). reflexivity.
    - intros a e IH t' H v Ev. cbn [sbc_tr] in H.
      destruct (sbc_ev VW GR e) as [y|] eqn:Ey; [|discriminate H].
      injection H as <-.
      cbn [ims_eval] in Ev. rewrite (sb_ev e y Ey sb_rho) in Ev.
      unfold talg_att_value in Ev.
      match type of Ev with context [if ?b then _ else _] => destruct b end;
        [|discriminate Ev].
      injection Ev as <-. reflexivity.
    - intros k e IH t' H. discriminate H.
    - intros g t' H. discriminate H.
    - intros s t' H v Ev. cbn [sbc_tr] in H. injection H as <-.
      cbn [ims_eval] in Ev. unfold talg_sk_value in Ev.
      match type of Ev with context [if ?b then _ else _] => destruct b end;
        [|discriminate Ev].
      injection Ev as <-. reflexivity.
    - intros o ty t' H v Ev. cbn [sbc_tr] in H. injection H as <-.
      cbn [ims_eval] in Ev. injection Ev as <-. reflexivity.
  Qed.

End Ev.

(* ---------------- the sub-step ---------------- *)

Theorem sbc2_talg_sound_proof : Proofs.sigma_by_chase_iface2.sbc2_talg_sound.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    Q T A Cq Hsat t u t' u' Ht Hu Hlp.
  destruct Hsat as [Hsch [Hinst [Hpres [_ [Hta HC]]]]].
  pose proof (proj1 (Proofs.base_schema_check.sch_check_correct_proof
    V Ty En Sym Fk Att Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec (inst_sch Q)) Hsch) as Hwf.
  pose proof (proj1 (Proofs.base_instance_check.inst_check_correct_proof
    V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Q) Hinst) as Hiwf.
  assert (Hatt_en : forall a en ty,
    In (a, (en, ty)) (Spec.base_schema.sch_atts (inst_sch Q)) ->
    In en (Spec.base_schema.sch_ens (inst_sch Q))).
  { intros a en ty H. destruct Hwf as [_ [_ [_ [Hat _]]]]. exact (proj2 (Hat a en ty H)). }
  destruct Hlp as [L [HL Hpv]].
  pose proof (proj2 (Proofs.lit_bridge_b1.lit_bridge_dec_collage_provable_proof
    V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q L [] t u) Hpv) as Hpv2.
  clear Hpv.
  assert (Hms : ims_declares_enough Q L (L ++ ims_col_values Q))
    by (unfold ims_declares_enough; apply incl_refl).
  assert (HCs : col_sks Cq = inst_sks Q) by (destruct HC as [-> | ->]; reflexivity).
  assert (HCe : forall e, In e (inst_eqs Q) ->
    In (Build_col_eq [] (ieq_lhs e) (ieq_rhs e)) (col_eqs Cq)).
  { intros e He. destruct HC as [-> | ->].
    - exact (in_or_app _ _ _ (or_intror
        (in_map (fun e0 => Build_col_eq [] (ieq_lhs e0) (ieq_rhs e0)) _ e He))).
    - exact (in_map (fun e0 => Build_col_eq [] (ieq_lhs e0) (ieq_rhs e0)) _ e He). }
  destruct (Proofs.base_decide_sound.provable_well_sorted_proof _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En_eq_dec _ _ _ _ Hpv2) as [_ [s [Hs _]]].
  assert (HH : ims_holds V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q T A (L ++ ims_col_values Q) s
    sb_rho sb_rho t u).
  { eapply sound_of_model with (js := L).
    - intros c t0 s0 rho rho' _ Hs0 Hv. eapply part1_gen; eassumption.
    - intros c l r s0 rho rho' Hin Hcd Hl Hr Hv. eapply part2_gen; eassumption.
    - exact Hpv2.
    - exact Hs.
    - intros x s0 Hx. discriminate Hx. }
  destruct HH as [v [v' [Ev1 [Ev2 Hsame]]]].
  pose proof (sb_tr V Ty En Sym Fk Att Gen Sk Obj Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec En_eq_dec T A t t' Ht v Ev1) as E1.
  pose proof (sb_tr V Ty En Sym Fk Att Gen Sk Obj Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec En_eq_dec T A u u' Hu v' Ev2) as E2.
  subst v v'.
  destruct s as [ty|en]; [|destruct Hsame].
  destruct Hsame as [_ [_ Hprov]].
  unfold ims_talg_provable, ims_talg_theory in Hprov.
  pose proof (proj1 (Proofs.lit_bridge_b1.lit_bridge_dec_collage_provable_proof
    V Ty Empty_set Sym Empty_set Empty_set Empty_set (talg_gen Sk Att) Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec
    Spec.base_talg.empty_set_eq_dec (ims_talg_pres (inst_sch Q) A)
    (L ++ ims_col_values Q) [] t' u') Hprov) as Hp2.
  rewrite sb_talg_col in Hp2.
  unfold sbc_talg_eq, Spec.sigma_pointwise.lit_provable.
  exists (L ++ ims_col_values Q). split.
  - apply Forall_app. split; [exact HL|].
    apply Forall_forall. intros p Hp.
    unfold ims_col_values in Hp. apply in_flat_map in Hp as [e [He Hp]].
    apply in_app_or in Hp.
    apply (proj2 (Proofs.lit_bridge_b2.lit_bridge_lit_ok_iff_proof
      V Ty En Sym Fk Att Obj Cls java_tys obj_test Ty_eq_dec (inst_sch Q) p)).
    exact (Proofs.eval_id_law_c4_lits.col_lits V Ty En Sym Fk Att Gen Sk Obj Cls
      Ty_eq_dec java_tys obj_test Q Hwf Hiwf e He p Hp).
  - eapply sw_pv. exact Hp2.
Qed.

Print Assumptions sbc2_talg_sound_proof.
