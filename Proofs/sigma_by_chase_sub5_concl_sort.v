(* sbc5_concl_sort (piece sigma-by-chase).
   The rules' conclusions, frozen at x and renamed, are typed in Q.

   The statement needs decidable equality on G2 (as sbc5_rename_sort
   has), and Proofs.sigma_by_chase_iface5.sbc5_concl_sort binds it.
   From only keys_agree (inst_gens Q) and In (fg x, inl s) (inst_gens Q)
   one cannot get maps_to (inst_gens Q) (fg x) (inl s), which hs_gen
   needs, without deciding equality of G2 (gens [(a, inl s); (b, inl s)]
   with fg x = b: maps_to there means a = b or a <> b).
   Proved here, closed:
     - sbc5_concl_sort_gdec_proof: the statement with
       (G2_dec: forall a b: G2, a = b \/ a <> b) added after G2 S2;
     - sbc5_concl_sort_proof: Proofs.sigma_by_chase_iface5.sbc5_concl_sort,
       from the above with the EqDec on G2. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_saturate_correct Spec.base_instance_check
  Spec.base_schema_check Spec.base_decide_sound Spec.sigma_pointwise
  Spec.base_translate Spec.base_mapping_check Proofs.base_term
  Proofs.sigma_by_chase_iface3
  Proofs.sigma_by_chase_sub_input_stage_tr
  Proofs.sigma_by_chase_sub_input_stage_wf
  Proofs.sigma_by_chase_sub_input_stage
  Proofs.sigma_by_chase_sub_rnt_map_fk Proofs.sigma_by_chase_sub_rnt_map_att
  Proofs.sigma_by_chase_rnt_assembly
  Proofs.sigma_by_chase_iface5.
Import Proofs.sigma_by_chase_iface3.

Local Abbreviation EqDec X := (forall x y : X, {x = y} + {x <> y}).
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Lists.                                                              *)
(* ------------------------------------------------------------------ *)

Lemma s5c_maps_in {K X : Type} (l : list (K * X)) k v :
  maps_to l k v -> In (k, v) l.
Proof.
  intros (l1 & l2 & E & _). rewrite E. apply in_or_app. right. left. reflexivity.
Qed.

(* With equality of keys decidable (in Prop), In gives maps_to. *)
Lemma s5c_mt_ka {K X : Type} (Kd : forall a b : K, a = b \/ a <> b)
    (l : list (K * X)) k v :
  keys_agree l -> In (k, v) l -> maps_to l k v.
Proof.
  induction l as [|[k' v'] l IH]; intros Hka Hin; [destruct Hin|].
  destruct (Kd k' k) as [<-|Hne].
  - assert (v' = v) as <-.
    { apply (Hka k'); [left; reflexivity|exact Hin]. }
    exists [], l. split; [reflexivity|intros w []].
  - destruct Hin as [Heq|Hin]; [injection Heq as E _; contradiction|].
    destruct IH as (l1 & l2 & E & Hn).
    + intros k0 v1 v2 H1 H2. apply (Hka k0); right; assumption.
    + exact Hin.
    + exists ((k', v') :: l1), l2. split; [cbn; rewrite E; reflexivity|].
      intros w [Hw|Hw]; [injection Hw as E' _; contradiction|exact (Hn w Hw)].
Qed.

(* ------------------------------------------------------------------ *)
(* has_sort, any declarations.                                         *)
(* ------------------------------------------------------------------ *)

Section Generic.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att Gen Sk Cls.
  Variable V_eq_dec : EqDec V.

  Lemma s5c_decl ct ce (w : term V Ty Sym Fk Att Gen Sk Obj) srt :
    has_sort obj_test D ct ce w srt -> sort_declared D srt.
  Proof. intros H. destruct H; assumption. Qed.

  Lemma s5c_var (x : V) en :
    In en (td_ens D) ->
    has_sort obj_test D [] [(x, en)]
      (t_var (Ty := Ty) (Sym := Sym) (Fk := Fk) (Att := Att) (Gen := Gen)
         (Sk := Sk) (Obj := Obj) x) (s_en en).
  Proof.
    intros H. apply hs_var_en;
      [exists [], []; split; [reflexivity|intros w []]|intros w []|exact H].
  Qed.

  (* Putting u, of entity en in ce, for v in a term typed in v: en. *)
  Lemma s5c_subst (v : V) (u : term V Ty Sym Fk Att Gen Sk Obj) ce en :
    has_sort obj_test D [] ce u (s_en en) ->
    forall w srt, has_sort obj_test D [] [(v, en)] w srt ->
    has_sort obj_test D [] ce (Spec.base_translate.term_subst1 V_eq_dec v u w) srt.
  Proof.
    intros Hu.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
              _ _ _ _ _ _ _ _).
    - intros y srt H. inversion H; subst;
        match goal with
        | Hm : maps_to [] _ _ |- _ => apply s5c_maps_in in Hm; destruct Hm
        | Hm : maps_to [(_, _)] _ _ |- _ =>
            apply s5c_maps_in in Hm; destruct Hm as [Hm|[]];
            injection Hm as E1 E2; subst
        end.
      cbn [Spec.base_translate.term_subst1].
      destruct (V_eq_dec _ _) as [_|Hn]; [exact Hu|contradiction Hn; reflexivity].
    - intros f args IH srt H. inversion H; subst.
      cbn [Spec.base_translate.term_subst1].
      eapply hs_sym; [eassumption| |eassumption].
      match goal with HF : Forall2 _ args ?d |- _ => clear H; revert HF; generalize d end.
      induction IH as [|a0 l0 Ha Hl IHl]; intros d0 HF;
        inversion HF; subst; cbn [map]; constructor.
      + apply Ha. assumption.
      + apply IHl. assumption.
    - intros a arg IH srt H. inversion H; subst.
      cbn [Spec.base_translate.term_subst1].
      eapply hs_att; [eassumption|apply IH; eassumption|eassumption].
    - intros k arg IH srt H. inversion H; subst.
      cbn [Spec.base_translate.term_subst1].
      eapply hs_fk; [eassumption|apply IH; eassumption|eassumption].
    - intros g srt H. inversion H; subst. cbn [Spec.base_translate.term_subst1].
      eapply hs_gen; eassumption.
    - intros s0 srt H. inversion H; subst. cbn [Spec.base_translate.term_subst1].
      eapply hs_sk; eassumption.
    - intros o ty srt H. inversion H; subst. cbn [Spec.base_translate.term_subst1].
      eapply hs_obj; eassumption.
  Qed.
End Generic.

(* ------------------------------------------------------------------ *)
(* Freezing at x and renaming.                                         *)
(* ------------------------------------------------------------------ *)

Section Freeze.
  Context {V Ty En Sym Fk Att G2 S2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec : EqDec V.
  Variable Q : inst_pres V Ty En Sym Fk Att G2 S2 Obj.
  Variables (fg : V -> G2) (fs : V -> S2) (x : V) (enx : En).

  Local Abbreviation fz := (ch_freeze_term V_eq_dec [(x, @s_en Ty En enx)]).
  Local Abbreviation rn := (ch_rename (V := V) (Ty := Ty) (Sym := Sym) (Fk := Fk)
                              (Att := Att) (Obj := Obj) fg fs).

  Lemma s5c_fr :
    maps_to (inst_gens Q) (fg x) enx ->
    forall w srt,
    has_sort obj_test (Spec.base_schema_check.sch_decls java_tys (inst_sch Q))
      [] [(x, enx)] w srt ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test Q (rn (fz w)) srt.
  Proof.
    intros Hmt.
    unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls,
      Spec.base_schema_check.sch_decls.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att
              Empty_set Empty_set Obj _ _ _ _ _ _ _ _).
    - intros y srt H. inversion H; subst;
        match goal with
        | Hm : maps_to [] _ _ |- _ => apply s5c_maps_in in Hm; destruct Hm
        | Hm : maps_to [(_, _)] _ _ |- _ =>
            apply s5c_maps_in in Hm; destruct Hm as [Hm|[]];
            injection Hm as E1 E2; subst
        end.
      unfold ch_rename, ch_freeze_term. cbn [term_fold assoc_lookup].
      destruct (V_eq_dec _ _) as [_|Hn]; [|contradiction Hn; reflexivity].
      cbn [term_fold]. apply hs_gen; [exact Hmt|assumption].
    - intros f args IH srt H. inversion H; subst.
      change (rn (fz (t_sym f args))) with (t_sym f (map rn (map fz args))).
      eapply hs_sym; [eassumption| |eassumption].
      match goal with HF : Forall2 _ args ?d |- _ => clear H; revert HF; generalize d end.
      induction IH as [|a0 l0 Ha Hl IHl]; intros d0 HF;
        inversion HF; subst; cbn [map]; constructor.
      + apply Ha. assumption.
      + apply IHl. assumption.
    - intros a arg IH srt H. inversion H; subst.
      change (rn (fz (t_att a arg))) with (t_att a (rn (fz arg))).
      eapply hs_att; [eassumption|apply IH; eassumption|eassumption].
    - intros k arg IH srt H. inversion H; subst.
      change (rn (fz (t_fk k arg))) with (t_fk k (rn (fz arg))).
      eapply hs_fk; [eassumption|apply IH; eassumption|eassumption].
    - intros [].
    - intros [].
    - intros o ty srt H. inversion H; subst.
      change (rn (fz (t_obj o ty))) with (t_obj (Fk := Fk) (Att := Att) (Gen := G2)
                                              (Sk := S2) (V := V) (Sym := Sym) o ty).
      eapply hs_obj; eassumption.
  Qed.
End Freeze.

(* ------------------------------------------------------------------ *)
(* The statement with G2's equality decidable, and its proof.          *)
(* ------------------------------------------------------------------ *)

Definition sbc5_concl_sort_gdec : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    forall (G2 S2 : Type) (G2_dec : forall a b : G2, a = b \/ a <> b)
           (Q : inst_pres V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G2 S2 Obj)
           (fg : V -> G2) (fs : V -> S2) s e0 l r,
      inst_sch Q = C -> keys_agree (inst_gens Q) ->
      In (fg x, inl s) (inst_gens Q) ->
      In e0 (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) -> sbc_ed_en e0 = Some s -> In (l, r) (ed_ewh e0) ->
      exists srt,
        Spec.base_instance_check.ic_has_sort java_tys obj_test Q
          (ch_rename fg fs (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] l)) srt /\
        Spec.base_instance_check.ic_has_sort java_tys obj_test Q
          (ch_rename fg fs (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] r)) srt.

Theorem sbc5_concl_sort_gdec_proof : sbc5_concl_sort_gdec.
Proof.
  unfold sbc5_concl_sort_gdec.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx G2 S2 G2_dec Q fg fs s e0 l r HQ Hka Hgin He0 Hs Hlr.
  pose proof (s5c_mt_ka G2_dec _ _ _ Hka Hgin) as Hmt.
  destruct Hctx as (_ & _ & Hst & _).
  unfold Proofs.sigma_by_chase_iface2.sbc2_stage_pre in Hst. cbv zeta in Hst.
  destruct Hst as (Hh & HC & Heds & _).
  pose proof Hh as Hh0. unfold Proofs.sigma_by_chase_iface.sbc_hyps in Hh0.
  cbv zeta in Hh0.
  destruct Hh0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmc & _).
  pose proof (Proofs.sigma_by_chase_sub_input_stage.sbis_ctx java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po
    d_s fuel_s M I out Hh) as Hb.
  cbv zeta in Hb. destruct Hb as (HSwf & HTwf & Hwf & _).
  (* The rule e0 on s and the rule e' of eds0 that gave (l, r). *)
  unfold sbc_rules in He0. apply in_flat_map in He0. destruct He0 as (s' & _ & He0).
  match type of He0 with
  | In e0 (match ?L0 with [] => _ | _ :: _ => _ end) =>
      destruct L0 as [|a0 l0] eqn:EL; [destruct He0|]
  end.
  destruct He0 as [<-|[]]. cbn in Hs. injection Hs as ->.
  cbn [ed_ewh] in Hlr. rewrite <- EL in Hlr. clear EL.
  apply in_flat_map in Hlr. destruct Hlr as (e' & He' & Hlr).
  apply filter_In in He'. destruct He' as [He' Hf].
  destruct (sbc_ed_en e') as [s''|] eqn:Ee'; [|discriminate Hf].
  destruct (En1_eq_dec s s'') as [<-|_]; [|discriminate Hf]. clear Hf.
  (* Facts about C. *)
  pose proof (Proofs.sigma_by_chase_sub_input_stage_wf.sbiw_C_ens_src
                En1_eq_dec M C HC) as CEs.
  pose proof (Proofs.sigma_by_chase_sub_input_stage_wf.sbiw_C_ens_dst
                En1_eq_dec M C HC) as CEd.
  pose proof (Proofs.sigma_by_chase_sub_input_stage_wf.sbiw_img_ens
                java_tys obj_test En1_eq_dec x M Hwf) as CIm.
  pose proof (Proofs.sigma_by_chase_sub_input_stage_wf.sbiw_C_link
                java_tys obj_test En1_eq_dec Fk1_eq_dec Fk2_eq_dec M C HSwf HTwf HC)
    as CLk.
  pose proof (Proofs.sigma_by_chase_sub_input_stage_wf.sbiw_tr_sch_dst
                java_tys obj_test En1_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec
                Att2_eq_dec M C HSwf HTwf HC) as CTr.
  assert (Hx : In s (sch_ens (map_src M)) ->
                has_sort obj_test (Spec.base_schema_check.sch_decls java_tys C)
                 [] [(x, inl s)] (t_var x) (s_en (inl s))).
  { intros H. apply s5c_var. exact (CEs _ H). }
  pose proof Heds as Hd. unfold sbc_eds in Hd. revert Hd.
  destruct (sbc_all (sbc_fk_ed Fk1_eq_dec x M)
              (dedup_keys Fk1_eq_dec (sch_fks (map_src M)))) as [e1|er] eqn:E1;
    [|intro Hd; discriminate Hd].
  destruct (sbc_all (sbc_att_ed V_eq_dec Att1_eq_dec x M)
              (dedup_keys Att1_eq_dec (sch_atts (map_src M)))) as [e2|er] eqn:E2;
    intro Hd; [|discriminate Hd].
  injection Hd as Hd. rewrite <- Hd in He'. apply in_app_iff in He'.
  destruct He' as [He'|He'].
  - (* a foreign-key rule *)
    destruct (proj1 (Proofs.sigma_by_chase_sub_input_stage_wf.sbiw_all_inl _ _ _ E1) _ He')
      as ([k [s1 s2]] & Hk & Ef).
    unfold sbc_fk_ed in Ef. cbv zeta in Ef. cbn [fst snd] in Ef.
    destruct (map_fk_img Fk1_eq_dec M k) as [[st path]|] eqn:Ek; [|discriminate Ef].
    injection Ef as <-. unfold sbc_ed in Ee', Hlr. cbn in Ee'. injection Ee' as ->.
    cbn [ed_ewh In] in Hlr. destruct Hlr as [Hlr|[]]. injection Hlr as <- <-.
    destruct (Proofs.sigma_by_chase_sub_rnt_map_fk.rnt_map_fk_proof
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test x V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec M k s s2 st path Hmc Hk Ek)
      as (Hst & Hs1 & f2 & He2 & Hs2 & Hp).
    pose proof (Proofs.sigma_by_chase_sub_rnt_map_att.rnta_dedup_first
                  _ _ Fk1_eq_dec _ _ _ Hk) as Hkm.
    pose proof (Proofs.sigma_by_chase_sub_input_stage_wf.sbiw_C_fk_src
                  java_tys obj_test En1_eq_dec Fk1_eq_dec Fk2_eq_dec M C HSwf HTwf HC
                  k s s2 Hkm) as Fsrc.
    pose proof (CTr [] [(x, st)] _ _ Hp) as Hp'.
    cbn [map fst snd Proofs.sigma_by_chase_sub_input_stage_tr.sbit_sort] in Hp'.
    assert (Hw : has_sort obj_test (Spec.base_schema_check.sch_decls java_tys C)
                   [] [(x, inl s)] (t_fk (sbcf_link s) (t_var x)) (s_en (inr st))).
    { eapply hs_fk; [exact (CLk s st Hs1 Hst)|exact (Hx Hs1)|exact (CEd _ (CIm _ _ Hst))]. }
    exists (s_en (inr f2)). split.
    + apply (s5c_fr java_tys obj_test V_eq_dec Q fg fs x (inl s) Hmt).
      rewrite HQ. eapply hs_fk; [exact (CLk s2 f2 Hs2 He2)| |exact (CEd _ (CIm _ _ He2))].
      eapply hs_fk; [exact Fsrc|exact (Hx Hs1)|exact (CEs _ Hs2)].
    + apply (s5c_fr java_tys obj_test V_eq_dec Q fg fs x (inl s) Hmt).
      rewrite HQ.
      rewrite (Proofs.sigma_by_chase_rnt_assembly.rnta_path_subst V_eq_dec x).
      eapply s5c_subst; [exact Hw|exact Hp'].
  - (* an attribute rule *)
    destruct (proj1 (Proofs.sigma_by_chase_sub_input_stage_wf.sbiw_all_inl _ _ _ E2) _ He')
      as ([a [s1 ty]] & Ha & Ef).
    unfold sbc_att_ed in Ef. cbv zeta in Ef. cbn [fst snd] in Ef.
    destruct (map_att_img Att1_eq_dec M a) as [i|] eqn:Ei; [|discriminate Ef].
    injection Ef as <-. unfold sbc_ed in Ee', Hlr. cbn in Ee'. injection Ee' as ->.
    cbn [ed_ewh In] in Hlr. destruct Hlr as [Hlr|[]]. injection Hlr as <- <-.
    destruct (Proofs.sigma_by_chase_sub_rnt_map_att.rnt_map_att_proof
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test x V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec M a s ty i Hmc Ha Ei) as (Hsi & Hs1 & Ht).
    pose proof (Proofs.sigma_by_chase_sub_rnt_map_att.rnta_dedup_first
                  _ _ Att1_eq_dec _ _ _ Ha) as Ham.
    pose proof (Proofs.sigma_by_chase_sub_input_stage_wf.sbiw_C_att_src
                  java_tys obj_test En1_eq_dec Att1_eq_dec Att2_eq_dec M C HSwf HTwf HC
                  a s ty Ham) as Asrc.
    pose proof (CTr [] [(ai_var i, ai_en i)] _ _ Ht) as Ht'.
    cbn [map fst snd Proofs.sigma_by_chase_sub_input_stage_tr.sbit_sort] in Ht'.
    assert (Hw : has_sort obj_test (Spec.base_schema_check.sch_decls java_tys C)
                   [] [(x, inl s)] (t_fk (sbcf_link s) (t_var x))
                   (s_en (inr (ai_en i)))).
    { eapply hs_fk; [exact (CLk s _ Hs1 Hsi)|exact (Hx Hs1)|exact (CEd _ (CIm _ _ Hsi))]. }
    exists (s_ty ty). split.
    + apply (s5c_fr java_tys obj_test V_eq_dec Q fg fs x (inl s) Hmt).
      rewrite HQ. eapply hs_att; [exact Asrc|exact (Hx Hs1)|exact (s5c_decl _ _ _ _ _ _ Ht')].
    + apply (s5c_fr java_tys obj_test V_eq_dec Q fg fs x (inl s) Hmt).
      rewrite HQ. eapply s5c_subst; [exact Hw|exact Ht'].
Qed.
Print Assumptions sbc5_concl_sort_gdec_proof.

(* An EqDec gives the Prop-level premise of sbc5_concl_sort_gdec. *)
Lemma s5c_dec_of_eqdec {T : Type} (T_eq_dec : EqDec T) :
  forall a b : T, a = b \/ a <> b.
Proof. intros a b. destruct (T_eq_dec a b); [left|right]; assumption. Qed.

(* The piece itself. iface5's sbc5_concl_sort binds
   (G2_eq_dec: EqDec G2), which s5c_dec_of_eqdec turns into the premise
   of sbc5_concl_sort_gdec. *)
Theorem sbc5_concl_sort_proof : Proofs.sigma_by_chase_iface5.sbc5_concl_sort.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_concl_sort.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx G2 S2 G2_eq_dec.
  exact (sbc5_concl_sort_gdec_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S
    Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx G2 S2 (s5c_dec_of_eqdec G2_eq_dec)).
Qed.
Print Assumptions sbc5_concl_sort_proof.
