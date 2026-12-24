(* Proof of Proofs.sigma_by_chase_iface4.sbc4_back_hom (piece sigma-by-chase).
   Route: the generic transfer Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_main
   instantiated with
     th1  = J's collage theory with the literal list L of the LQ witness,
     th2  = P's collage theory (P = sgt_out_pres out),
     lok  = literals accepted on P's schema,
     eb   = sbc2_en_back, back = sbc2_back.
   The local facts HD HS HAX HSYM HATT HFK HSUB are proved below. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.sigma_pointwise Spec.base_decide_free.
From CqlCoq Require Proofs.sigma_by_chase_iface4 Proofs.base_mapping_check Spec.base_sig Spec.base_typeside
  Proofs.sigma_tables Proofs.sigma_pres
  Spec.base_mapping_check
  Proofs.sigma_by_chase_sub4_back_hom_gen Proofs.sigma_by_chase_sub4_back_hom_cong
  Proofs.lit_bridge Proofs.lit_bridge_b3 Spec.base_translate
  Proofs.sigma_by_chase_sub4_back_hom_srt Proofs.sigma_by_chase_sub_read_r1
  Proofs.sigma_by_chase_sub_read_r3 Proofs.sigma_by_chase_sub_rnt_subst_sort
  Proofs.sigma_by_chase_rnt_iface Proofs.declare_conservative_inhabited
  Proofs.sort_with_check_agree Proofs.base_term_type Proofs.base_schema_check
  Proofs.base_instance_check Spec.base_schema_check Spec.base_instance_check
  Proofs.delta_inst_provable Spec.base_mapping_eqs Spec.map_respects_lits
  Spec.base_decide_cong Proofs.check_sort_to_sort_of Spec.lit_bridge.
Set Warnings "-register-all,-notation-for-abbreviation".

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* ---------------- beta, one constructor at a time ---------------- *)

Definition hb_go {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    : list (term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) ->
      option (list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) :=
  fix go (l : list (term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj))
      : option (list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) :=
    match l with
    | [] => Some []
    | a :: l' =>
        match sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb a, go l' with
        | Some a', Some r => Some (a' :: r)
        | _, _ => None
        end
    end.

Section BackEqs.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}.
  Variables (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj)).
  Local Abbreviation bk := (sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb).
  Local Abbreviation go := (hb_go V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb).

  Lemma hb_sym f args : bk (t_sym f args) = option_map (t_sym f) (go args).
  Proof. reflexivity. Qed.

  Lemma hb_go_F2 qs ls : Forall2 (fun q l => bk q = Some l) qs ls -> go qs = Some ls.
  Proof.
    intro H. induction H as [|q l qs ls Hq _ IH]; [reflexivity|].
    cbn. rewrite Hq. rewrite IH. reflexivity.
  Qed.

  Lemma hb_go_inv qs ls : go qs = Some ls -> Forall2 (fun q l => bk q = Some l) qs ls.
  Proof.
    revert ls. induction qs as [|q qs IH]; intros ls H; cbn in H.
    - injection H as <-. constructor.
    - destruct (bk q) as [l|] eqn:Eq; [|discriminate].
      destruct (go qs) as [r|] eqn:Er; [|discriminate].
      injection H as <-. constructor; [exact Eq | exact (IH _ eq_refl)].
  Qed.

  Lemma hb_att_inl a u : bk (t_att (inl a) u) =
    match bk u, map_att_img Att1_eq_dec M a with
    | Some p, Some i =>
        Some (Spec.base_translate.term_subst1 V_eq_dec (ai_var i) p
                (Spec.base_translate.sch_term_lift (ai_term i)))
    | _, _ => None
    end.
  Proof. reflexivity. Qed.

  Lemma hb_att_inr a u : bk (t_att (inr a) u) = option_map (t_att a) (bk u).
  Proof. reflexivity. Qed.

  Lemma hb_fk_src k u : bk (t_fk (sbcf_src k) u) =
    match bk u, map_fk_img Fk1_eq_dec M k with
    | Some p, Some (_, path) => Some (Spec.base_translate.apply_path path p)
    | _, _ => None
    end.
  Proof. reflexivity. Qed.

  Lemma hb_fk_dst k u : bk (t_fk (sbcf_dst k) u) = option_map (t_fk k) (bk u).
  Proof. reflexivity. Qed.

  Lemma hb_fk_link e u : bk (t_fk (sbcf_link e) u) = bk u.
  Proof. reflexivity. Qed.
End BackEqs.

Lemma ci_assoc_in {K X : Type} (d : forall a b : K, {a = b} + {a <> b}) k
    (l : list (K * X)) v :
  Spec.base_term_type.assoc_lookup d k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (d k k') as [<-|_].
  - intro H. injection H as <-. left. reflexivity.
  - intro H. right. exact (IH H).
Qed.

(* ---------------- lifting lemmas for the axiom case ---------------- *)

Lemma ci_csl_subst1 {V Ty Sym Fk Att Gen Sk Obj : Type} (Vd : EqDec V) v
    (r t : sch_term V Ty Sym Fk Att Obj) :
  col_sch_lift (Gen := Gen) (Sk := Sk) (Spec.base_translate.term_subst1 Vd v r t) =
  Spec.base_translate.term_subst1 Vd v (col_sch_lift r) (col_sch_lift t).
Proof.
  induction t as [y|f args IH|a u IH|k u IH|g|s|o ty]
    using Proofs.lit_bridge_b3.lb3_term_ind.
  - cbn. destruct (Vd v y); reflexivity.
  - cbn [Spec.base_translate.term_subst1 col_sch_lift]. f_equal.
    rewrite !map_map. apply map_ext_in. intros a Ha.
    rewrite Forall_forall in IH. exact (IH a Ha).
  - cbn [Spec.base_translate.term_subst1 col_sch_lift]. f_equal. exact IH.
  - cbn [Spec.base_translate.term_subst1 col_sch_lift]. f_equal. exact IH.
  - destruct g.
  - destruct s.
  - reflexivity.
Qed.

Lemma ci_csl_tsl {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : sch_term V Ty Sym Fk Att Obj) :
  col_sch_lift (Gen := Gen) (Sk := Sk)
    (Spec.base_translate.sch_term_lift (Gen := Empty_set) (Sk := Empty_set) t) =
  Spec.base_translate.sch_term_lift t.
Proof.
  induction t as [y|f args IH|a u IH|k u IH|g|s|o ty]
    using Proofs.lit_bridge_b3.lb3_term_ind.
  - reflexivity.
  - cbn [Spec.base_translate.sch_term_lift col_sch_lift]. f_equal.
    rewrite !map_map. apply map_ext_in. intros a Ha.
    rewrite Forall_forall in IH. exact (IH a Ha).
  - cbn [Spec.base_translate.sch_term_lift col_sch_lift]. f_equal. exact IH.
  - cbn [Spec.base_translate.sch_term_lift col_sch_lift]. f_equal. exact IH.
  - destruct g.
  - destruct s.
  - reflexivity.
Qed.

Lemma ci_F2_map {A B C : Type} (R : B -> C -> Prop) (f : A -> B) (g : A -> C) l :
  Forall (fun a => R (f a) (g a)) l -> Forall2 R (map f l) (map g l).
Proof.
  intro H. induction H as [|a l Ha _ IH]; [constructor|]. cbn. constructor; assumption.
Qed.

Section Inst.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variables (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S).
  Variables (x : V) (o_s : diverge_opts)
    (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
    (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
    (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
             (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuel_s : nat)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
    (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj).

  Local Abbreviation En_eq_dec := (sbc_sum_eq_dec En1_eq_dec En2_eq_dec).
  Local Abbreviation Fk_eq_dec := (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec).
  Local Abbreviation Att_eq_dec := (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec).
  Local Abbreviation P := (sgt_out_pres out).
  Local Abbreviation Q := (chi_pres J).
  Local Abbreviation th2 := (Spec.base_saturate_correct.col_theory (inst_collage P)).
  Local Abbreviation thQ := (Spec.base_saturate_correct.col_theory (inst_collage Q)).
  Local Abbreviation lokP := (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch P)).
  Local Abbreviation lokQ := (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch Q)).
  Local Abbreviation back := (sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb).
  Local Abbreviation eb := (sbc2_en_back En1_eq_dec M).

  Hypothesis Hok : sbc2_stage_ok java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
    C eds0 igb isb J t.

  Variable L : list (Obj * Ty).
  Hypothesis HL : Forall lokQ L.

  Local Abbreviation th1 := (Spec.sigma_pointwise.with_lits thQ L).
  Local Abbreviation SO1 := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation LS2 := (Spec.sigma_pointwise.lit_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec).
  Local Abbreviation LP2 := (Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec).
  Local Abbreviation sb := (Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_sb
    Ty (En1 + En2) En2 eb).
  Local Abbreviation cb := (Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_cb
    V Ty (En1 + En2) En2 eb).
  Local Abbreviation rel := (Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_rel
    V Ty Sym Obj (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S
    En2 Fk2 Att2 Gen Sk V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec th2 lokP back).

  (* ---------------- HD: sorts read back ---------------- *)

  Lemma ci_mapwf : Spec.base_mapping_check.map_wf java_tys obj_test x M.
  Proof using Hok.
    destruct Hok as [[Hh _] _]. unfold sbc_hyps in Hh. cbv zeta in Hh.
    destruct Hh as (_&_&_&_&_&_&_&_&_&_&Hmc&_).
    exact (proj1 (Proofs.base_mapping_check.map_check_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M) Hmc).
  Qed.

  Lemma ci_PT : inst_sch P = map_dst M.
  Proof using Hok.
    destruct Hok as [[Hh _] _]. unfold sbc_hyps in Hh. cbv zeta in Hh.
    destruct Hh as (_&_&_&_&_&_&_&_&_&_&_&Htab).
    destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Htab)
      as [Hsp _].
    exact (proj1 (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsp)).
  Qed.

  Lemma ci_QC : inst_sch Q = C.
  Proof using Hok.
    destruct Hok as [[_ [_ [_ [Hs _]]]] _].
    unfold sbc2_shape in Hs. cbv zeta in Hs. exact (proj1 Hs).
  Qed.

  Lemma ci_C : sch_ts C = sch_ts (map_dst M) /\
    (forall e, In e (sch_ens C) ->
       match e with
       | inl e1 => In e1 (sch_ens (map_src M))
       | inr e2 => In e2 (sch_ens (map_dst M))
       end).
  Proof using Hok.
    destruct Hok as [[_ [HC _]] _].
    unfold sbc_schema in HC.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err]; [|discriminate].
    injection HC as <-. split; [reflexivity|].
    cbn [sch_ens]. intro e. rewrite in_app_iff, !in_map_iff.
    intros [(e' & <- & Hin)|(e' & <- & Hin)]; exact Hin.
  Qed.

  Lemma ci_en_img e1 : In e1 (sch_ens (map_src M)) ->
    exists e2, map_en_img En1_eq_dec M e1 = Some e2 /\ In e2 (sch_ens (map_dst M)).
  Proof using Hok.
    intro He. destruct ci_mapwf as (_&_&_&Hens&_&_&Hkey&_).
    destruct (Hkey e1 He) as [v Hv].
    unfold map_en_img.
    assert (Hl : forall l : list (En1 * En2), In (e1, v) l -> (forall a b, In (a, b) l -> In (a, b) (map_ens M)) ->
      exists e2, Spec.base_term_type.assoc_lookup En1_eq_dec e1 l = Some e2 /\
        In (e1, e2) (map_ens M)).
    { induction l as [|[a b] l IH]; intros Hin Hsub; [destruct Hin|].
      cbn. destruct (En1_eq_dec e1 a) as [<-|ne].
      - exists b. split; [reflexivity|]. apply Hsub. left. reflexivity.
      - destruct Hin as [Heq|Hin]; [injection Heq as -> _; destruct (ne eq_refl)|].
        apply IH; [exact Hin|]. intros a' b' H. apply Hsub. right. exact H. }
    destruct (Hl (map_ens M) Hv (fun a b H => H)) as (e2 & E & Hin).
    exists e2. split; [exact E|]. exact (proj1 (Hens _ _ Hin)).
  Qed.

  Lemma ci_HD : forall s, In s (Spec.base_decide_free.kb_tys th1) ->
    exists s', sb s = Some s' /\ In s' (Spec.base_decide_free.kb_tys th2).
  Proof using Hok.
    intros s Hs.
    change (In s (kb_tys_of (inst_collage Q))) in Hs.
    assert (HP : forall s', In s' (map inl (Spec.base_sig.sig_sorts (Spec.base_typeside.ts_sig (sch_ts (map_dst M))))
                              ++ map inr (sch_ens (map_dst M))) ->
                 In s' (Spec.base_decide_free.kb_tys th2)).
    { intros s' H. change (In s' (kb_tys_of (inst_collage P))).
      unfold kb_tys_of. cbn [col_sig col_ens inst_collage sch_collage].
      rewrite ci_PT. exact H. }
    unfold kb_tys_of in Hs.
    cbn [col_sig col_ens inst_collage sch_collage] in Hs.
    rewrite ci_QC in Hs.
    destruct ci_C as [Hts Hens].
    rewrite in_app_iff, !in_map_iff in Hs.
    destruct Hs as [(ty & <- & Hty)|(e & <- & He)].
    - exists (inl ty). split; [reflexivity|]. apply HP.
      apply in_app_iff. left. apply in_map. rewrite <- Hts. exact Hty.
    - specialize (Hens e He). destruct e as [e1|e2].
      + destruct (ci_en_img e1 Hens) as (e2 & Em & He2).
        exists (inr e2). split.
        * cbn. rewrite Em. reflexivity.
        * apply HP. apply in_app_iff. right. apply in_map. exact He2.
      + exists (inr e2). split; [reflexivity|]. apply HP.
        apply in_app_iff. right. apply in_map. exact Hens.
  Qed.

  (* Part 1: beta keeps sorts. Proved below as ci_HS. *)
  Definition ci_HS_prop : Prop := forall c c' tm s,
    Spec.base_decide_sound.ctx_declared th1 c -> cb c = Some c' -> SO1 th1 c tm = Some s ->
    exists p s', back tm = Some p /\ sb s = Some s' /\ LS2 th2 lokP c' p s'.

  (* Part 2: beta of each axiom of J's collage is P-provable. Proved below as ci_HAX. *)
  Definition ci_HAX_prop : Prop := forall c l r s,
    In (c, l, r) (Spec.base_decide_free.kb_eqs th1) ->
    Spec.base_decide_sound.ctx_declared th1 c ->
    SO1 th1 c l = Some s -> SO1 th1 c r = Some s ->
    forall c', cb c = Some c' -> rel c' l r.

  Definition ci_open : Prop := ci_HAX_prop.

  Lemma ci_decl c c' : Spec.base_decide_sound.ctx_declared th1 c -> cb c = Some c' ->
    Spec.base_decide_sound.ctx_declared th2 c'.
  Proof.
    intros Hd Hc.
    eapply Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_cb_decl;
      [exact ci_HD | exact Hd | exact Hc].
  Qed.

  Lemma ci_rel_F2 c' ts us : Forall2 (rel c') ts us ->
    exists ls rs, Forall2 (fun q l => back q = Some l) ts ls /\
      Forall2 (fun q l => back q = Some l) us rs /\ Forall2 (LP2 th2 lokP c') ls rs.
  Proof.
    intro H. induction H as [|t1 u1 ts us [l [r [El [Er HLP]]]] _ [ls [rs [H1 [H2 H3]]]]].
    - exists [], []. split; [constructor|]. split; constructor.
    - exists (l :: ls), (r :: rs). split; [constructor; assumption|].
      split; constructor; assumption.
  Qed.

  Lemma ci_HSYM (ci_HS : ci_HS_prop) : forall c c' f ts us s,
    Spec.base_decide_sound.ctx_declared th1 c -> cb c = Some c' ->
    SO1 th1 c (t_sym f ts) = Some s ->
    SO1 th1 c (t_sym f us) = Some s ->
    Forall2 (rel c') ts us ->
    rel c' (t_sym f ts) (t_sym f us).
  Proof.
    intros c c' f ts us s Hd Hc Hs1 _ HF.
    destruct (ci_HS c c' (t_sym f ts) s Hd Hc Hs1) as [p [s' [Ep [_ Hls]]]].
    destruct (ci_rel_F2 c' ts us HF) as [ls [rs [H1 [H2 H3]]]].
    rewrite hb_sym, (hb_go_F2 _ _ _ _ _ _ _ _ H1) in Ep. cbn in Ep. injection Ep as <-.
    exists (t_sym f ls), (t_sym f rs).
    rewrite !hb_sym, (hb_go_F2 _ _ _ _ _ _ _ _ H1), (hb_go_F2 _ _ _ _ _ _ _ _ H2).
    split; [reflexivity|]. split; [reflexivity|].
    exact (Proofs.lit_bridge.lit_provable_cong_sym_proof _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En2_eq_dec th2 lokP c' f ls rs s' (ci_decl c c' Hd Hc) H3 Hls).
  Qed.

  Lemma ci_HATT (ci_HS : ci_HS_prop) : forall c c' a u u' s,
    Spec.base_decide_sound.ctx_declared th1 c -> cb c = Some c' ->
    SO1 th1 c (t_att a u) = Some s ->
    SO1 th1 c (t_att a u') = Some s ->
    rel c' u u' -> rel c' (t_att a u) (t_att a u').
  Proof.
    intros c c' a u u' s Hd Hc Hs1 _ [l [r [El [Er HLP]]]].
    destruct (ci_HS c c' (t_att a u) s Hd Hc Hs1) as [p [s' [Ep [_ Hls]]]].
    destruct a as [a1|a2].
    - rewrite hb_att_inl, El in Ep.
      destruct (map_att_img Att1_eq_dec M a1) as [i|] eqn:Ei; [|discriminate].
      injection Ep as <-.
      eexists _, _. rewrite !hb_att_inl, El, Er, Ei.
      split; [reflexivity|]. split; [reflexivity|].
      exact (Proofs.sigma_by_chase_sub4_back_hom_cong.lc_subst1_cong _ _ _ _ _ _ _ _ _
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec En2_eq_dec th2 lokP c' _ l r _ (ci_decl c c' Hd Hc) HLP s' Hls).
    - rewrite hb_att_inr, El in Ep. cbn in Ep. injection Ep as <-.
      exists (t_att a2 l), (t_att a2 r). rewrite !hb_att_inr, El, Er.
      split; [reflexivity|]. split; [reflexivity|].
      exact (Proofs.lit_bridge.lit_provable_cong_att_proof _ _ _ _ _ _ _ _ _
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec En2_eq_dec th2 lokP c' a2 l r s' HLP Hls).
  Qed.

  Lemma ci_HFK (ci_HS : ci_HS_prop) : forall c c' k u u' s,
    Spec.base_decide_sound.ctx_declared th1 c -> cb c = Some c' ->
    SO1 th1 c (t_fk k u) = Some s ->
    SO1 th1 c (t_fk k u') = Some s ->
    rel c' u u' -> rel c' (t_fk k u) (t_fk k u').
  Proof.
    intros c c' k u u' s Hd Hc Hs1 _ [l [r [El [Er HLP]]]].
    destruct (ci_HS c c' (t_fk k u) s Hd Hc Hs1) as [p [s' [Ep [_ Hls]]]].
    destruct k as [k1|k2|e].
    - rewrite hb_fk_src, El in Ep.
      destruct (map_fk_img Fk1_eq_dec M k1) as [[e2 path]|] eqn:Ei; [|discriminate].
      injection Ep as <-.
      eexists _, _. rewrite !hb_fk_src, El, Er, Ei.
      split; [reflexivity|]. split; [reflexivity|].
      exact (Proofs.sigma_by_chase_sub4_back_hom_cong.lc_path_cong _ _ _ _ _ _ _ _ _
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec En2_eq_dec th2 lokP c' path l r s' HLP Hls).
    - rewrite hb_fk_dst, El in Ep. cbn in Ep. injection Ep as <-.
      exists (t_fk k2 l), (t_fk k2 r). rewrite !hb_fk_dst, El, Er.
      split; [reflexivity|]. split; [reflexivity|].
      exact (Proofs.lit_bridge.lit_provable_cong_fk_proof _ _ _ _ _ _ _ _ _
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec En2_eq_dec th2 lokP c' k2 l r s' HLP Hls).
    - exists l, r. rewrite !hb_fk_link. split; [exact El|]. split; [exact Er|]. exact HLP.
  Qed.

  (* ---------------- HSUB: beta commutes with substitution ---------------- *)

  Local Abbreviation SO2 := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec).

  Lemma ci_att_sort a i : map_att_img Att1_eq_dec M a = Some i ->
    exists D s0, Spec.base_term_type.has_sort obj_test D [] [(ai_var i, ai_en i)]
      (ai_term i) s0.
  Proof using Hok.
    intro Ei. destruct ci_mapwf as (_&_&_&_&_&Hatt&_).
    destruct (Hatt a i (ci_assoc_in Att1_eq_dec a _ i Ei)) as (en & ty & _ & _ & H).
    eexists _, _. exact H.
  Qed.

  Lemma ci_gen5 g' ep : In (g', ep) (inst_gens Q) ->
    exists p e2, igb g' = Some p /\ SO2 th2 [] p = Some (inr e2).
  Proof using Hok.
    intro Hin. destruct Hok as [[_ [_ [_ [Hs _]]]] _].
    unfold sbc2_shape in Hs. cbv zeta in Hs.
    destruct Hs as (_&_&_&_&H5&_).
    destruct (H5 g' ep Hin) as (p & e2 & Ep & _ & Hp & _).
    exists p, e2. split; [exact Ep | exact Hp].
  Qed.

  Lemma ci_sk6 s' ty : In (s', ty) (inst_sks Q) ->
    exists p, isb s' = Some p /\ SO2 th2 [] p = Some (inl ty).
  Proof using Hok.
    intro Hin. destruct Hok as [[_ [_ [_ [Hs _]]]] _].
    unfold sbc2_shape in Hs. cbv zeta in Hs.
    destruct Hs as (_&_&_&_&_&H6&_).
    destruct (H6 s' ty Hin) as (p & Ep & Hp & _).
    exists p. split; [exact Ep | exact Hp].
  Qed.

  Lemma ci_gen_in g ss r : In (h_gen g, (ss, r)) (Spec.base_decide_free.kb_syms th1) ->
    exists e, In (g, e) (inst_gens Q).
  Proof.
    intro H. unfold Spec.sigma_pointwise.with_lits in H.
    cbn [Spec.base_decide_free.kb_syms] in H.
    apply in_app_iff in H as [H|H].
    - change (In (h_gen g, (ss, r)) (kb_syms_of (inst_collage Q))) in H.
      unfold kb_syms_of, kb_obj_entries, kb_sym_entries, kb_fk_entries,
        kb_att_entries, kb_gen_entries, kb_sk_entries in H.
      rewrite !in_app_iff, !in_map_iff in H.
      destruct H as [(q & Hq & _)|[(q & Hq & _)|[(q & Hq & _)|[(q & Hq & _)|[(q & Hq & Hin)|(q & Hq & _)]]]]];
        try discriminate Hq.
      destruct q as [g' e]. cbn in Hq. injection Hq as -> _.
      exists e. cbn [col_gens inst_collage sch_collage app] in Hin. exact Hin.
    - apply in_map_iff in H as [[o ty] [Hq _]]. discriminate Hq.
  Qed.

  Lemma ci_sk_in k ss r : In (h_sk k, (ss, r)) (Spec.base_decide_free.kb_syms th1) ->
    exists ty, In (k, ty) (inst_sks Q).
  Proof.
    intro H. unfold Spec.sigma_pointwise.with_lits in H.
    cbn [Spec.base_decide_free.kb_syms] in H.
    apply in_app_iff in H as [H|H].
    - change (In (h_sk k, (ss, r)) (kb_syms_of (inst_collage Q))) in H.
      unfold kb_syms_of, kb_obj_entries, kb_sym_entries, kb_fk_entries,
        kb_att_entries, kb_gen_entries, kb_sk_entries in H.
      rewrite !in_app_iff, !in_map_iff in H.
      destruct H as [(q & Hq & _)|[(q & Hq & _)|[(q & Hq & _)|[(q & Hq & _)|[(q & Hq & _)|(q & Hq & Hin)]]]]];
        try discriminate Hq.
      destruct q as [k' ty]. cbn in Hq. injection Hq as -> _.
      exists ty. cbn [col_sks inst_collage sch_collage app] in Hin. exact Hin.
    - apply in_map_iff in H as [[o ty] [Hq _]]. discriminate Hq.
  Qed.

  Lemma ci_HSUB : forall theta tm s sg sg' p,
    SO1 th1 theta tm = Some s ->
    (forall y s0, SO1 th1 theta (t_var y) = Some s0 ->
       back (sg y) = Some (sg' y)) ->
    back tm = Some p ->
    back (Spec.base_decide_sound.tm_subst sg tm) =
      Some (Spec.base_decide_sound.tm_subst sg' p).
  Proof using Hok.
    intros theta tm.
    induction tm as [y|f args IHa|a u IH|k u IH|g|sk0|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros s sg sg' p Hs Hv Hb.
    - cbn in Hb. injection Hb as <-. exact (Hv y s Hs).
    - rewrite hb_sym in Hb.
      destruct (hb_go V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb args) as [ls|] eqn:Eg;
        [|discriminate].
      cbn in Hb. injection Hb as <-. apply hb_go_inv in Eg.
      unfold Spec.base_decide_sound.sort_of in Hs.
      apply Proofs.sigma_by_chase_sub4_back_hom_cong.lc_KS_sym in Hs.
      rewrite !Proofs.sigma_by_chase_sub4_back_hom_cong.lc_tm_subst_sym, hb_sym.
      assert (HF : Forall2 (fun q l => back q = Some l)
        (map (Spec.base_decide_sound.tm_subst sg) args)
        (map (Spec.base_decide_sound.tm_subst sg') ls)).
      { revert IHa Hs. induction Eg as [|q l qs ls' Hq _ IHE]; intros IHa Hs;
          [constructor|].
        inversion IHa as [|? ? IHq IHa']; subst.
        inversion Hs as [|? ? [s1 Hs1] Hs']; subst.
        cbn [map]. constructor; [exact (IHq s1 sg sg' l Hs1 Hv Hq) | exact (IHE IHa' Hs')]. }
      rewrite (hb_go_F2 _ _ _ _ _ _ _ _ HF). reflexivity.
    - unfold Spec.base_decide_sound.sort_of in Hs.
      apply Proofs.sigma_by_chase_sub4_back_hom_cong.lc_KS_att in Hs as [s1 Hs1].
      destruct a as [a1|a2].
      + rewrite hb_att_inl in Hb.
        destruct (back u) as [pu|] eqn:Eu; [|discriminate].
        destruct (map_att_img Att1_eq_dec M a1) as [i|] eqn:Ei; [|discriminate].
        injection Hb as <-.
        cbn [Spec.base_decide_sound.tm_subst].
        rewrite hb_att_inl,
          (IH s1 sg sg' pu Hs1 Hv ltac:(first [exact Eu | reflexivity])), Ei.
        f_equal. symmetry.
        destruct (ci_att_sort a1 i Ei) as (D & s0 & H0).
        exact (Proofs.sigma_by_chase_sub4_back_hom_cong.lc_subst_subst1
          _ _ _ _ _ _ _ _ _ V_eq_dec obj_test D _ _ sg' pu _ s0 H0).
      + rewrite hb_att_inr in Hb.
        destruct (back u) as [pu|] eqn:Eu; cbn in Hb; [|discriminate].
        injection Hb as <-.
        cbn [Spec.base_decide_sound.tm_subst].
        rewrite hb_att_inr,
          (IH s1 sg sg' pu Hs1 Hv ltac:(first [exact Eu | reflexivity])).
        reflexivity.
    - unfold Spec.base_decide_sound.sort_of in Hs.
      apply Proofs.sigma_by_chase_sub4_back_hom_cong.lc_KS_fk in Hs as [s1 Hs1].
      destruct k as [k1|k2|e].
      + rewrite hb_fk_src in Hb.
        destruct (back u) as [pu|] eqn:Eu; [|discriminate].
        destruct (map_fk_img Fk1_eq_dec M k1) as [[e2 path]|] eqn:Ei; [|discriminate].
        injection Hb as <-.
        cbn [Spec.base_decide_sound.tm_subst].
        rewrite hb_fk_src,
          (IH s1 sg sg' pu Hs1 Hv ltac:(first [exact Eu | reflexivity])), Ei.
        rewrite Proofs.sigma_by_chase_sub4_back_hom_cong.lc_subst_path. reflexivity.
      + rewrite hb_fk_dst in Hb.
        destruct (back u) as [pu|] eqn:Eu; cbn in Hb; [|discriminate].
        injection Hb as <-.
        cbn [Spec.base_decide_sound.tm_subst].
        rewrite hb_fk_dst,
          (IH s1 sg sg' pu Hs1 Hv ltac:(first [exact Eu | reflexivity])).
        reflexivity.
      + rewrite hb_fk_link in Hb.
        cbn [Spec.base_decide_sound.tm_subst]. rewrite hb_fk_link.
        exact (IH s1 sg sg' p Hs1 Hv Hb).
    - unfold Spec.base_decide_sound.sort_of in Hs.
      apply Proofs.sigma_by_chase_sub4_back_hom_cong.lc_KS_gen in Hs.
      destruct (ci_gen_in _ _ _ Hs) as [e He].
      destruct (ci_gen5 g e He) as (p0 & e2 & Ep & Hp).
      change (igb g = Some p) in Hb. rewrite Ep in Hb. injection Hb as <-.
      change (igb g = Some (Spec.base_decide_sound.tm_subst sg' p0)).
      rewrite (Proofs.sigma_by_chase_sub4_back_hom_cong.lc_closed _ _ _ _ _ _ _ _ _
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec En2_eq_dec _ sg' p0 _ Hp).
      exact Ep.
    - unfold Spec.base_decide_sound.sort_of in Hs.
      apply Proofs.sigma_by_chase_sub4_back_hom_cong.lc_KS_sk in Hs.
      destruct (ci_sk_in _ _ _ Hs) as [ty He].
      destruct (ci_sk6 sk0 ty He) as (p0 & Ep & Hp).
      change (isb sk0 = Some p) in Hb. rewrite Ep in Hb. injection Hb as <-.
      change (isb sk0 = Some (Spec.base_decide_sound.tm_subst sg' p0)).
      rewrite (Proofs.sigma_by_chase_sub4_back_hom_cong.lc_closed _ _ _ _ _ _ _ _ _
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec En2_eq_dec _ sg' p0 _ Hp).
      exact Ep.
    - cbn in Hb. injection Hb as <-. reflexivity.
  Qed.

  (* ---------------- HS: beta keeps sorts ---------------- *)

  Local Abbreviation T2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ST2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation KS1 := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation KS2 := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec).
  Local Abbreviation SL1 := (Spec.base_decide_cong.sym_lookup Ty (En1 + En2) Sym
    (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec).
  Local Abbreviation SL2 := (Spec.base_decide_cong.sym_lookup Ty En2 Sym Fk2 Att2
    Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec).
  Local Abbreviation colQ := (kb_syms_of (inst_collage Q)).
  Local Abbreviation colP := (kb_syms_of (inst_collage P)).
  Local Abbreviation lift2 := (@Spec.base_translate.sch_term_lift V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation syms1 := (Spec.base_decide_free.kb_syms th1).
  Local Abbreviation syms2 := (fun L' => Spec.base_decide_free.kb_syms
    (Spec.sigma_pointwise.with_lits th2 L')).

  Lemma ci_srt_eq1 (a b : Ty + (En1 + En2)) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec a b = true -> a = b.
  Proof.
    destruct a as [a|a], b as [b|b]; cbn; try discriminate;
      [destruct (Ty_eq_dec a b) | destruct (En_eq_dec a b)]; congruence.
  Qed.

  Lemma ci_srefl2 (b : Ty + En2) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En2_eq_dec b b = true.
  Proof.
    destruct b as [b|b]; cbn; [destruct (Ty_eq_dec b b)|destruct (En2_eq_dec b b)];
      congruence.
  Qed.

  Lemma ci_mono L1 L2 c' (p : T2) s : incl L1 L2 ->
    SO2 (Spec.sigma_pointwise.with_lits th2 L1) c' p = Some s ->
    SO2 (Spec.sigma_pointwise.with_lits th2 L2) c' p = Some s.
  Proof.
    intros Hi H. exact (Proofs.lit_bridge_b3.lb3_wl_sort_mono _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En2_eq_dec th2 L1 L2 c' p s Hi H).
  Qed.

  Lemma ci_SL1 h e : (forall o ty, h <> h_obj o ty) ->
    SL1 h syms1 = Some e -> SL1 h colQ = Some e.
  Proof.
    intros Hh H.
    change syms1 with (colQ ++ Proofs.lit_bridge_b3.lb3_lent Ty (En1 + En2) Sym
      (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj L) in H.
    rewrite Proofs.lit_bridge_b3.lb3_sl_app in H.
    destruct (SL1 h colQ) as [e'|]; [exact H|].
    apply Proofs.lit_bridge_b3.lb3_sl_lent_some in H as (o & ty & E & _).
    destruct (Hh o ty E).
  Qed.

  Lemma ci_HC : sbc_schema En1_eq_dec M = inl C.
  Proof using Hok. destruct Hok as [[_ [HC _]] _]. exact HC. Qed.

  Lemma ci_attsC : sch_atts C =
    map (fun p => (@inl Att1 Att2 (fst p), (@inl En1 En2 (fst (snd p)), snd (snd p))))
        (sch_atts (map_src M))
    ++ map (fun p => (@inr Att1 Att2 (fst p), (@inr En1 En2 (fst (snd p)), snd (snd p))))
        (sch_atts (map_dst M)).
  Proof using Hok.
    pose proof ci_HC as HC. unfold sbc_schema in HC.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)));
      [|discriminate].
    injection HC as <-. reflexivity.
  Qed.

  Lemma ci_ts : sch_ts (inst_sch Q) = sch_ts (inst_sch P).
  Proof using Hok. rewrite ci_QC, ci_PT. exact (proj1 ci_C). Qed.

  Lemma ci_wfQ : Spec.base_schema_check.sch_wf java_tys obj_test (inst_sch Q) /\
     Spec.base_instance_check.inst_wf java_tys obj_test Q.
  Proof using Hok.
    destruct Hok as [[_ [_ [_ [_ [Hsat _]]]]] _]. destruct Hsat as (HschQ & HinstQ & _).
    split.
    - exact (proj1 (Proofs.base_schema_check.sch_check_correct_proof
        V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type Obj Cls
        java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        (inst_sch Q)) HschQ).
    - exact (proj1 (Proofs.base_instance_check.inst_check_correct_proof
        V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S Obj Cls
        java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        G_eq_dec S_eq_dec Q) HinstQ).
  Qed.

  Lemma ci_lokQP p0 : lokQ p0 -> lokP p0.
  Proof using Hok.
    intro H0.
    pose proof Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof as W.
    unfold Spec.lit_bridge.lit_bridge_lit_ok_iff in W.
    apply (proj2 (W V Ty En2 Sym Fk2 Att2 Obj Cls java_tys obj_test Ty_eq_dec
      (inst_sch P) p0)).
    rewrite <- ci_ts.
    exact (proj1 (W V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type Obj Cls
      java_tys obj_test Ty_eq_dec (inst_sch Q) p0) H0).
  Qed.

  Lemma ci_obj1 o ty e : SL1 (h_obj o ty) syms1 = Some e ->
    e = ([], inl ty) /\ lokP (o, ty).
  Proof using Hok HL.
    intro H.
    change syms1 with (colQ ++ Proofs.lit_bridge_b3.lb3_lent Ty (En1 + En2) Sym
      (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj L) in H.
    rewrite Proofs.lit_bridge_b3.lb3_sl_app in H.
    destruct (SL1 (h_obj o ty) colQ) as [e'|] eqn:E.
    - injection H as <-. apply Proofs.sort_with_check_agree.swc_lk_obj in E as [-> Hin].
      split; [reflexivity|].
      destruct ci_wfQ as [HswfQ HiwfQ].
      destruct (Proofs.sort_with_check_agree.swc_inst_objs java_tys obj_test
        Q (o, ty) HswfQ HiwfQ Hin) as (cl & Hm & Ho & Hs).
      cbn [fst snd] in Hm, Ho, Hs.
      unfold Spec.sigma_pointwise.lit_ok. cbn [fst snd].
      econstructor; [exact Hm|exact Ho|].
      change (In ty (Spec.base_sig.sig_sorts
        (Spec.base_typeside.ts_sig (sch_ts (inst_sch P))))).
      rewrite <- ci_ts. exact Hs.
    - apply Proofs.lit_bridge_b3.lb3_sl_lent_some in H as (o' & ty' & E1 & Hin & ->).
      injection E1 as <- <-. split; [reflexivity|].
      apply ci_lokQP. rewrite Forall_forall in HL. exact (HL _ Hin).
  Qed.

  Lemma ci_sym f ss r : SL1 (h_sym f) colQ = Some (ss, r) ->
    exists dom cod, ss = map inl dom /\ r = inl cod /\
      forall L', SL2 (h_sym f) (syms2 L') = Some (map inl dom, inl cod).
  Proof using Hok.
    rewrite Proofs.sort_with_check_agree.swc_lk_sym.
    cbn [col_sig inst_collage sch_collage].
    rewrite ci_ts.
    destruct (Spec.base_sig.sym_lookup _ _ _ _ _) as [[dom cod]|] eqn:E;
      cbn [option_map fst snd]; [|discriminate].
    intro H. injection H as <- <-. exists dom, cod.
    split; [reflexivity|]. split; [reflexivity|].
    intro L'. cbv beta.
    change (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th2 L')) with
      (colP ++ Proofs.lit_bridge_b3.lb3_lent Ty En2 Sym Fk2 Att2 Gen Sk Obj L').
    rewrite Proofs.lit_bridge_b3.lb3_sl_app, Proofs.sort_with_check_agree.swc_lk_sym.
    cbn [col_sig inst_collage sch_collage]. rewrite E. reflexivity.
  Qed.

  Lemma ci_attQ a ss r : SL1 (h_att a) colQ = Some (ss, r) ->
    match a with
    | inl a1 => exists e1 ty, assoc_lookup Att1_eq_dec a1 (sch_atts (map_src M)) = Some (e1, ty)
                  /\ ss = [inr (inl e1)] /\ r = inl ty
    | inr a2 => exists e2 ty, assoc_lookup Att2_eq_dec a2 (sch_atts (map_dst M)) = Some (e2, ty)
                  /\ ss = [inr (inr e2)] /\ r = inl ty
    end.
  Proof using Hok.
    rewrite Proofs.sort_with_check_agree.swc_lk_att.
    change (col_atts (inst_collage Q)) with (sch_atts (inst_sch Q)).
    rewrite ci_QC, ci_attsC, Proofs.sigma_by_chase_sub_read_r1.r1_assoc_app.
    destruct a as [a1|a2].
    - pose proof (Proofs.sigma_by_chase_sub_read_r1.r1_assoc_map_some
        Att_eq_dec Att1_eq_dec (@inl Att1 Att2)
        (fun v : En1 * Ty => (@inl En1 En2 (fst v), snd v))
        (fun a b E => ltac:(injection E as E; exact E)) a1
        (sch_atts (map_src M))) as H1.
      cbn beta in H1. rewrite H1.
      destruct (assoc_lookup Att1_eq_dec a1 (sch_atts (map_src M))) as [[e1 ty]|] eqn:Ea;
        cbn [option_map fst snd].
      + intro H. injection H as <- <-. exists e1, ty. split; [reflexivity|]. split; reflexivity.
      + rewrite (Proofs.sigma_by_chase_sub_read_r1.r1_assoc_map_none
          Att_eq_dec (@inr Att1 Att2)
          (fun v : En2 * Ty => (@inr En1 En2 (fst v), snd v))
          (inl a1) (sch_atts (map_dst M))).
        * discriminate.
        * intros a0 E. discriminate.
    - rewrite (Proofs.sigma_by_chase_sub_read_r1.r1_assoc_map_none
        Att_eq_dec (@inl Att1 Att2)
        (fun v : En1 * Ty => (@inl En1 En2 (fst v), snd v))
        (inr a2) (sch_atts (map_src M))).
      2:{ intros a0 E. discriminate. }
      pose proof (Proofs.sigma_by_chase_sub_read_r1.r1_assoc_map_some
        Att_eq_dec Att2_eq_dec (@inr Att1 Att2)
        (fun v : En2 * Ty => (@inr En1 En2 (fst v), snd v))
        (fun a b E => ltac:(injection E as E; exact E)) a2
        (sch_atts (map_dst M))) as H1.
      cbn beta in H1. rewrite H1.
      destruct (assoc_lookup Att2_eq_dec a2 (sch_atts (map_dst M))) as [[e2 ty]|] eqn:Ea;
        cbn [option_map fst snd]; [|discriminate].
      intro H. injection H as <- <-. exists e2, ty. split; [reflexivity|]. split; reflexivity.
  Qed.

  Lemma ci_fkQ k ss r : SL1 (h_fk k) colQ = Some (ss, r) ->
    match k with
    | sbcf_src k1 => exists a b, assoc_lookup Fk1_eq_dec k1 (sch_fks (map_src M)) = Some (a, b)
                  /\ ss = [inr (inl a)] /\ r = inr (inl b)
    | sbcf_dst k2 => exists a b, assoc_lookup Fk2_eq_dec k2 (sch_fks (map_dst M)) = Some (a, b)
                  /\ ss = [inr (inr a)] /\ r = inr (inr b)
    | sbcf_link e => exists e2, map_en_img En1_eq_dec M e = Some e2
                  /\ ss = [inr (inl e)] /\ r = inr (inr e2)
    end.
  Proof using Hok.
    rewrite Proofs.sort_with_check_agree.swc_lk_fk.
    change (col_fks (inst_collage Q)) with (sch_fks (inst_sch Q)).
    rewrite ci_QC.
    destruct (assoc_lookup Fk_eq_dec k (sch_fks C)) as [[a b]|] eqn:Ek;
      cbn [option_map fst snd]; [|discriminate].
    intro H. injection H as <- <-.
    pose proof (Proofs.sigma_by_chase_sub_read_r3.r3_C_fks _ M C k a b ci_HC
      (ci_assoc_in _ _ _ _ Ek)) as Hsh.
    destruct (Proofs.sigma_by_chase_sub_read_r1.r1_schema_fks En1_eq_dec M C ci_HC)
      as (links & El & Hf).
    destruct k as [k1|k2|e].
    - destruct Hsh as (a1 & b1 & -> & -> & _).
      rewrite Hf, Proofs.sigma_by_chase_sub_read_r1.r1_assoc_app in Ek.
      pose proof (Proofs.sigma_by_chase_sub_read_r1.r1_assoc_map_some
        Fk_eq_dec Fk1_eq_dec (@sbcf_src En1 Fk1 Fk2)
        (fun v : En1 * En1 => (@inl En1 En2 (fst v), @inl En1 En2 (snd v)))
        (fun a b E => ltac:(injection E as E; exact E)) k1
        (sch_fks (map_src M))) as H1.
      cbn beta in H1. rewrite H1 in Ek.
      destruct (assoc_lookup Fk1_eq_dec k1 (sch_fks (map_src M))) as [[a' b']|] eqn:Ea;
        cbn [option_map fst snd] in Ek.
      + injection Ek as E1 E2. subst. eexists _, _. split; [reflexivity|]. split; reflexivity.
      + exfalso.
        rewrite Proofs.sigma_by_chase_sub_read_r1.r1_assoc_app in Ek.
        rewrite (Proofs.sigma_by_chase_sub_read_r1.r1_assoc_map_none
          Fk_eq_dec (@sbcf_dst En1 Fk1 Fk2)
          (fun v : En2 * En2 => (@inr En1 En2 (fst v), @inr En1 En2 (snd v)))
          (sbcf_src k1) (sch_fks (map_dst M))) in Ek.
        2:{ intros a0 E. discriminate. }
        apply Proofs.sigma_by_chase_sub_read_r1.r1_assoc_in in Ek.
        destruct (Proofs.sigma_by_chase_sub_read_r1.r1_links_keys En1_eq_dec M _ _ El _ _ Ek)
          as (e & E). discriminate E.
    - destruct Hsh as (a2 & b2 & -> & -> & _).
      rewrite Hf, Proofs.sigma_by_chase_sub_read_r1.r1_assoc_app in Ek.
      rewrite (Proofs.sigma_by_chase_sub_read_r1.r1_assoc_map_none
        Fk_eq_dec (@sbcf_src En1 Fk1 Fk2)
        (fun v : En1 * En1 => (@inl En1 En2 (fst v), @inl En1 En2 (snd v)))
        (sbcf_dst k2) (sch_fks (map_src M))) in Ek.
      2:{ intros a0 E. discriminate. }
      rewrite Proofs.sigma_by_chase_sub_read_r1.r1_assoc_app in Ek.
      pose proof (Proofs.sigma_by_chase_sub_read_r1.r1_assoc_map_some
        Fk_eq_dec Fk2_eq_dec (@sbcf_dst En1 Fk1 Fk2)
        (fun v : En2 * En2 => (@inr En1 En2 (fst v), @inr En1 En2 (snd v)))
        (fun a b E => ltac:(injection E as E; exact E)) k2
        (sch_fks (map_dst M))) as H1.
      cbn beta in H1. rewrite H1 in Ek.
      destruct (assoc_lookup Fk2_eq_dec k2 (sch_fks (map_dst M))) as [[a' b']|] eqn:Ea;
        cbn [option_map fst snd] in Ek.
      + injection Ek as E1 E2. subst. eexists _, _. split; [reflexivity|]. split; reflexivity.
      + exfalso. apply Proofs.sigma_by_chase_sub_read_r1.r1_assoc_in in Ek.
        destruct (Proofs.sigma_by_chase_sub_read_r1.r1_links_keys En1_eq_dec M _ _ El _ _ Ek)
          as (e & E). discriminate E.
    - destruct Hsh as (-> & e2 & -> & Ee).
      exists e2. split; [exact Ee|]. split; reflexivity.
  Qed.

  Lemma ci_att2 a2 e0 ty L' :
    assoc_lookup Att2_eq_dec a2 (sch_atts (map_dst M)) = Some (e0, ty) ->
    SL2 (h_att a2) (syms2 L') = Some ([inr e0], inl ty).
  Proof using Hok.
    intro H. cbv beta.
    change (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th2 L')) with
      (colP ++ Proofs.lit_bridge_b3.lb3_lent Ty En2 Sym Fk2 Att2 Gen Sk Obj L').
    rewrite Proofs.lit_bridge_b3.lb3_sl_app, Proofs.sort_with_check_agree.swc_lk_att.
    change (col_atts (inst_collage P)) with (sch_atts (inst_sch P)).
    rewrite ci_PT, H. reflexivity.
  Qed.

  Lemma ci_fk2 k2 a b L' :
    assoc_lookup Fk2_eq_dec k2 (sch_fks (map_dst M)) = Some (a, b) ->
    SL2 (h_fk k2) (syms2 L') = Some ([inr a], inr b).
  Proof using Hok.
    intro H. cbv beta.
    change (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th2 L')) with
      (colP ++ Proofs.lit_bridge_b3.lb3_lent Ty En2 Sym Fk2 Att2 Gen Sk Obj L').
    rewrite Proofs.lit_bridge_b3.lb3_sl_app, Proofs.sort_with_check_agree.swc_lk_fk.
    change (col_fks (inst_collage P)) with (sch_fks (inst_sch P)).
    rewrite ci_PT, H. reflexivity.
  Qed.

  Lemma ci_att_img a1 e1 ty e2 :
    assoc_lookup Att1_eq_dec a1 (sch_atts (map_src M)) = Some (e1, ty) ->
    map_en_img En1_eq_dec M e1 = Some e2 ->
    exists i, map_att_img Att1_eq_dec M a1 = Some i /\
      Spec.base_term_type.has_sort obj_test
        (Spec.base_schema_check.sch_decls java_tys (inst_sch P)) [] [(ai_var i, e2)]
        (ai_term i) (s_ty ty).
  Proof using Hok.
    intros Ha He.
    destruct ci_mapwf as (_&_&_&_&_&Hatt&_&Hak&_).
    destruct (Proofs.base_term_type.has_key_lookup Att1_eq_dec (map_atts M) a1
      (Hak a1 (ex_intro _ (e1, ty) (ci_assoc_in Att1_eq_dec a1 _ _ Ha)))) as [i Ei].
    exists i. split; [exact Ei|].
    destruct (Hatt a1 i (ci_assoc_in Att1_eq_dec a1 _ i Ei)) as (en & ty' & Hm1 & Hm2 & Hs).
    pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ Hm1
      (Proofs.base_term_type.lk_some Att1_eq_dec _ _ _ Ha)) as E.
    injection E as -> ->.
    pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ Hm2
      (Proofs.base_term_type.lk_some En1_eq_dec _ _ _ He)) as E.
    rewrite ci_PT, <- E. exact Hs.
  Qed.

  Lemma ci_fk_img k1 a1 b1 e2a :
    assoc_lookup Fk1_eq_dec k1 (sch_fks (map_src M)) = Some (a1, b1) ->
    map_en_img En1_eq_dec M a1 = Some e2a ->
    exists path e2b, map_fk_img Fk1_eq_dec M k1 = Some (e2a, path) /\
      map_en_img En1_eq_dec M b1 = Some e2b /\
      Spec.base_term_type.has_sort obj_test
        (Spec.base_schema_check.sch_decls java_tys (inst_sch P)) [] [(x, e2a)]
        (Spec.base_mapping_check.fk_path_term path (t_var x)) (s_en e2b).
  Proof using Hok.
    intros Hk He.
    destruct ci_mapwf as (_&_&_&_&Hfk&_&_&_&Hkk).
    destruct (Proofs.base_term_type.has_key_lookup Fk1_eq_dec (map_fks M) k1
      (Hkk k1 (ex_intro _ (a1, b1) (ci_assoc_in Fk1_eq_dec k1 _ _ Hk))))
      as [[st path] Ei].
    destruct (Hfk k1 st path (ci_assoc_in Fk1_eq_dec k1 _ _ Ei))
      as (s1 & t1 & t2 & Hm1 & Hm2 & Hm3 & Hs).
    pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ Hm1
      (Proofs.base_term_type.lk_some Fk1_eq_dec _ _ _ Hk)) as E.
    injection E as -> ->.
    pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ Hm2
      (Proofs.base_term_type.lk_some En1_eq_dec _ _ _ He)) as E. subst st.
    exists path, t2. split; [exact Ei|].
    split; [exact (Proofs.base_term_type.maps_to_lookup En1_eq_dec _ _ _ Hm3)|].
    rewrite ci_PT. exact Hs.
  Qed.

  Lemma ci_objs_ok ctxt ctxe (t0 : ST2) s0 :
    Spec.base_term_type.has_sort obj_test
      (Spec.base_schema_check.sch_decls java_tys (inst_sch P)) ctxt ctxe t0 s0 ->
    Forall lokP (Spec.base_collage.term_objs t0).
  Proof.
    intro H. apply Forall_forall. intros [o ty] Hin.
    unfold Spec.sigma_pointwise.lit_ok. cbn [fst snd].
    eapply Proofs.sigma_by_chase_sub4_back_hom_srt.bs_objs_lit; eassumption.
  Qed.

  Lemma ci_lift_sort c' L' v e2 (pu : T2) (t0 : ST2) s0 :
    SO2 (Spec.sigma_pointwise.with_lits th2 L') c' pu = Some (inr e2) ->
    Spec.base_term_type.has_sort obj_test
      (Spec.base_schema_check.sch_decls java_tys (inst_sch P)) [] [(v, e2)] t0 s0 ->
    incl (Spec.base_collage.term_objs t0) L' ->
    SO2 (Spec.sigma_pointwise.with_lits th2 L') c'
      (Spec.base_translate.term_subst1 V_eq_dec v pu (lift2 t0))
    = Some (Proofs.check_sort_to_sort_of.csso_osw s0).
  Proof.
    intros Hu Ht Hi. unfold Spec.base_decide_sound.sort_of in *.
    rewrite (Proofs.sigma_by_chase_sub_rnt_subst_sort.rnt_subst_sort_proof
      _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En2_eq_dec _ c' v pu _ Hu).
    change (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th2 L')) with
      (colP ++ Proofs.lit_bridge_b3.lb3_lent Ty En2 Sym Fk2 Att2 Gen Sk Obj L').
    eapply Proofs.sigma_by_chase_sub4_back_hom_srt.bs_complete
      with (ctxe := [(v, e2)]).
    - apply Proofs.sigma_by_chase_sub4_back_hom_srt.bs_inst_ok.
    - intros y en Hm. apply Proofs.base_term_type.maps_to_in in Hm.
      destruct Hm as [E|[]]. injection E as -> ->. cbn.
      destruct (V_eq_dec y y) as [_|n]; [reflexivity|destruct (n eq_refl)].
    - exact Ht.
    - exact Hi.
  Qed.

  Lemma ci_path_eq (pu : T2) path :
    Spec.base_translate.term_subst1 V_eq_dec x pu
      (lift2 (Spec.base_mapping_check.fk_path_term path (t_var x))) =
    Spec.base_translate.apply_path path pu.
  Proof.
    assert (Hg : forall (w : ST2),
      Spec.base_translate.term_subst1 V_eq_dec x pu
        (lift2 (Spec.base_mapping_check.fk_path_term path w)) =
      Spec.base_translate.apply_path path
        (Spec.base_translate.term_subst1 V_eq_dec x pu (lift2 w))).
    { induction path as [|k path IH]; intro w; [reflexivity|].
      cbn [Spec.base_mapping_check.fk_path_term]. rewrite IH. reflexivity. }
    rewrite Hg. f_equal. cbn.
    destruct (V_eq_dec x x) as [_|n]; [reflexivity|destruct (n eq_refl)].
  Qed.

  Lemma ci_var syms1' syms2' c c' y s : cb c = Some c' ->
    KS1 syms1' c (t_var y) = Some s ->
    exists s', sb s = Some s' /\ KS2 syms2' c' (t_var y) = Some s'.
  Proof.
    revert c'. induction c as [|[z sz] c IH]; intros c' Hc Hs; cbn in Hs; [discriminate|].
    cbn [Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_cb] in Hc.
    destruct (sb sz) as [sz'|] eqn:Ez; [|discriminate].
    destruct (cb c) as [r|] eqn:Er; [|discriminate].
    injection Hc as <-. cbn.
    destruct (V_eq_dec y z) as [_|_].
    - injection Hs as <-. exists sz'. split; [exact Ez|reflexivity].
    - exact (IH r eq_refl Hs).
  Qed.

  Lemma ci_gen5b g' ep : In (g', ep) (inst_gens Q) ->
    exists p e2, igb g' = Some p /\ eb ep = Some e2 /\ SO2 th2 [] p = Some (inr e2).
  Proof using Hok.
    intro Hin. destruct Hok as [[_ [_ [_ [Hs _]]]] _].
    unfold sbc2_shape in Hs. cbv zeta in Hs.
    destruct Hs as (_&_&_&_&H5&_).
    destruct (H5 g' ep Hin) as (p & e2 & Ep & Eb & Hp & _).
    exists p, e2. split; [exact Ep|]. split; [exact Eb | exact Hp].
  Qed.

  Lemma ci_closed2 c' (p : T2) s : SO2 th2 [] p = Some s ->
    SO2 (Spec.sigma_pointwise.with_lits th2 []) c' p = Some s.
  Proof.
    intro Hp. unfold Spec.base_decide_sound.sort_of in Hp |- *.
    apply (Proofs.lit_bridge_b3.lb3_KSm _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec p
      (Spec.base_decide_free.kb_syms th2)).
    - change (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th2 [])) with
        (Spec.base_decide_free.kb_syms th2 ++
         Proofs.lit_bridge_b3.lb3_lent Ty En2 Sym Fk2 Att2 Gen Sk Obj []).
      apply Proofs.lit_bridge_b3.lb3_ext_app.
    - exact (Proofs.declare_conservative_inhabited.closed_ctx _ _ _ Hp c').
  Qed.

  Lemma ci_core c c' : cb c = Some c' -> forall tm s, SO1 th1 c tm = Some s ->
    exists p s' L', back tm = Some p /\ sb s = Some s' /\ Forall lokP L' /\
      SO2 (Spec.sigma_pointwise.with_lits th2 L') c' p = Some s'.
  Proof using Hok HL.
    intros Hc tm.
    induction tm as [y|f args IHa|a u IH|k u IH|g|sk0|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros s Hs;
      unfold Spec.base_decide_sound.sort_of in Hs.
    - (* var *)
      destruct (ci_var _ (syms2 []) c c' y s Hc Hs) as (s' & Es & Hv).
      exists (t_var y), s', []. split; [reflexivity|]. split; [exact Es|].
      split; [constructor|]. exact Hv.
    - (* sym *)
      rewrite Proofs.lit_bridge_b3.lb3_KS_sym in Hs.
      destruct (SL1 (h_sym f) syms1) as [[ss r]|] eqn:El; [|discriminate].
      destruct (Proofs.lit_bridge_b3.lb3_args _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        eqn:Ea; [|discriminate].
      injection Hs as <-.
      apply ci_SL1 in El; [|intros o ty E; discriminate E].
      destruct (ci_sym f ss r El) as (dom & cod & -> & -> & HP).
      assert (HA : exists ps Ls,
        Forall2 (fun q l => back q = Some l) args ps /\ Forall lokP Ls /\
        forall L2, incl Ls L2 ->
          Proofs.lit_bridge_b3.lb3_args V Ty En2 Sym Fk2 Att2 Gen Sk Obj
            V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
            Obj_eq_dec En2_eq_dec (syms2 L2) c' ps (map inl dom) = true).
      { clear El HP. revert dom Ea. induction IHa as [|u args Hu _ IH']; intros dom Ea.
        - destruct dom as [|d dom];
            cbn [map Proofs.lit_bridge_b3.lb3_args] in Ea; [|discriminate].
          exists [], []. split; [constructor|]. split; [constructor|].
          intros; reflexivity.
        - destruct dom as [|d dom];
            cbn [map Proofs.lit_bridge_b3.lb3_args] in Ea; [discriminate|].
          destruct (KS1 syms1 c u) as [su|] eqn:Eu; [|discriminate].
          apply andb_prop in Ea as [Eq Ea].
          apply ci_srt_eq1 in Eq. subst su.
          destruct (Hu _ Eu) as (pu & su' & Lu & Bu & Su & Fu & Ku).
          cbn in Su. injection Su as <-.
          destruct (IH' dom Ea) as (ps & Ls & Bs & Fs & As).
          exists (pu :: ps), (Lu ++ Ls).
          split; [constructor; assumption|].
          split; [apply Forall_app; split; assumption|].
          intros L2 Hi. cbn [map Proofs.lit_bridge_b3.lb3_args].
          pose proof (ci_mono Lu L2 c' pu _
            (fun q Hq => Hi q (in_or_app _ _ _ (or_introl Hq))) Ku) as K2.
          unfold Spec.base_decide_sound.sort_of in K2. rewrite K2.
          rewrite ci_srefl2. cbn [andb].
          exact (As L2 (fun q Hq => Hi q (in_or_app _ _ _ (or_intror Hq)))). }
      destruct HA as (ps & Ls & Bs & Fs & As).
      exists (t_sym f ps), (inl cod), Ls.
      split; [rewrite hb_sym, (hb_go_F2 _ _ _ _ _ _ _ _ Bs); reflexivity|].
      split; [reflexivity|]. split; [exact Fs|].
      unfold Spec.base_decide_sound.sort_of.
      rewrite Proofs.lit_bridge_b3.lb3_KS_sym, HP, (As Ls (incl_refl _)). reflexivity.
    - (* att *)
      rewrite Proofs.lit_bridge_b3.lb3_KS_att in Hs.
      destruct (SL1 (h_att a) syms1) as [[ss r]|] eqn:El; [|discriminate].
      apply ci_SL1 in El; [|intros o ty E; discriminate E].
      pose proof (ci_attQ a ss r El) as Ha.
      destruct a as [a1|a2]; destruct Ha as (e0 & ty & Ea & -> & ->);
        (destruct (KS1 syms1 c u) as [su|] eqn:Eu; [|discriminate]);
        (destruct (Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec _ su) eqn:Eq;
          [|discriminate]);
        injection Hs as <-; apply ci_srt_eq1 in Eq; subst su;
        destruct (IH _ Eu) as (pu & su' & Lu & Bu & Su & Fu & Ku).
      + change (option_map inr (map_en_img En1_eq_dec M e0) = Some su') in Su.
        destruct (map_en_img En1_eq_dec M e0) as [e2|] eqn:Ee; cbn in Su; [|discriminate].
        injection Su as <-.
        destruct (ci_att_img a1 e0 ty e2 Ea Ee) as (i & Ei & Hs0).
        exists (Spec.base_translate.term_subst1 V_eq_dec (ai_var i) pu (lift2 (ai_term i))),
          (inl ty), (Lu ++ Spec.base_collage.term_objs (ai_term i)).
        split; [rewrite hb_att_inl, Bu, Ei; reflexivity|]. split; [reflexivity|].
        split; [apply Forall_app; split; [exact Fu | exact (ci_objs_ok _ _ _ _ Hs0)]|].
        exact (ci_lift_sort c' _ (ai_var i) e2 pu (ai_term i) (s_ty ty)
          (ci_mono Lu _ c' pu _ (fun q Hq => in_or_app _ _ _ (or_introl Hq)) Ku) Hs0
          (fun q Hq => in_or_app _ _ _ (or_intror Hq))).
      + cbn in Su. injection Su as <-.
        exists (t_att a2 pu), (inl ty), Lu.
        split; [rewrite hb_att_inr, Bu; reflexivity|]. split; [reflexivity|].
        split; [exact Fu|].
        unfold Spec.base_decide_sound.sort_of in Ku |- *.
        rewrite Proofs.lit_bridge_b3.lb3_KS_att, (ci_att2 a2 e0 ty Lu Ea), Ku, ci_srefl2.
        reflexivity.
    - (* fk *)
      rewrite Proofs.lit_bridge_b3.lb3_KS_fk in Hs.
      destruct (SL1 (h_fk k) syms1) as [[ss r]|] eqn:El; [|discriminate].
      apply ci_SL1 in El; [|intros o ty E; discriminate E].
      pose proof (ci_fkQ k ss r El) as Hk.
      destruct k as [k1|k2|e];
        [destruct Hk as (a1 & b1 & Ek & -> & ->)
        |destruct Hk as (a1 & b1 & Ek & -> & ->)
        |destruct Hk as (b1 & Ek & -> & ->)];
        (destruct (KS1 syms1 c u) as [su|] eqn:Eu; [|discriminate]);
        (destruct (Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec _ su) eqn:Eq;
          [|discriminate]);
        injection Hs as <-; apply ci_srt_eq1 in Eq; subst su;
        destruct (IH _ Eu) as (pu & su' & Lu & Bu & Su & Fu & Ku).
      + change (option_map inr (map_en_img En1_eq_dec M a1) = Some su') in Su.
        destruct (map_en_img En1_eq_dec M a1) as [e2a|] eqn:Ea; cbn in Su; [|discriminate].
        injection Su as <-.
        destruct (ci_fk_img k1 a1 b1 e2a Ek Ea) as (path & e2b & Ei & Eb & Hs0).
        exists (Spec.base_translate.apply_path path pu), (inr e2b),
          (Lu ++ Spec.base_collage.term_objs
                   (Spec.base_mapping_check.fk_path_term path (t_var x) : ST2)).
        split; [rewrite hb_fk_src, Bu, Ei; reflexivity|].
        split; [change (option_map (@inr Ty En2) (map_en_img En1_eq_dec M b1) = Some (inr e2b));
                rewrite Eb; reflexivity|].
        split; [apply Forall_app; split; [exact Fu | exact (ci_objs_ok _ _ _ _ Hs0)]|].
        rewrite <- ci_path_eq.
        exact (ci_lift_sort c' _ x e2a pu _ (s_en e2b)
          (ci_mono Lu _ c' pu _ (fun q Hq => in_or_app _ _ _ (or_introl Hq)) Ku) Hs0
          (fun q Hq => in_or_app _ _ _ (or_intror Hq))).
      + cbn in Su. injection Su as <-.
        exists (t_fk k2 pu), (inr b1), Lu.
        split; [rewrite hb_fk_dst, Bu; reflexivity|]. split; [reflexivity|].
        split; [exact Fu|].
        unfold Spec.base_decide_sound.sort_of in Ku |- *.
        rewrite Proofs.lit_bridge_b3.lb3_KS_fk, (ci_fk2 k2 a1 b1 Lu Ek), Ku, ci_srefl2.
        reflexivity.
      + change (option_map inr (map_en_img En1_eq_dec M e) = Some su') in Su.
        rewrite Ek in Su. cbn in Su. injection Su as <-.
        exists pu, (inr b1), Lu. split; [rewrite hb_fk_link; exact Bu|].
        split; [reflexivity|]. split; [exact Fu|exact Ku].
    - (* gen *)
      rewrite Proofs.lit_bridge_b3.lb3_KS_gen in Hs.
      destruct (SL1 (h_gen g) syms1) as [[ss r]|] eqn:El; [|discriminate].
      destruct ss; [|discriminate]. injection Hs as <-.
      apply ci_SL1 in El; [|intros o ty E; discriminate E].
      rewrite Proofs.sort_with_check_agree.swc_lk_gen in El.
      destruct (assoc_lookup G_eq_dec g (col_gens (inst_collage Q))) as [ep|] eqn:Eg;
        cbn [option_map] in El; [|discriminate].
      injection El as <-.
      apply ci_assoc_in in Eg.
      change (col_gens (inst_collage Q)) with ([] ++ inst_gens Q) in Eg.
      destruct (ci_gen5b g ep Eg) as (p & e2 & Ep & Eb & Hp).
      exists p, (inr e2), []. split; [exact Ep|].
      split; [change (option_map (@inr Ty En2) (eb ep) = Some (inr e2)); rewrite Eb; reflexivity|].
      split; [constructor|]. exact (ci_closed2 c' p _ Hp).
    - (* sk *)
      rewrite Proofs.lit_bridge_b3.lb3_KS_sk in Hs.
      destruct (SL1 (h_sk sk0) syms1) as [[ss r]|] eqn:El; [|discriminate].
      destruct ss; [|discriminate]. injection Hs as <-.
      apply ci_SL1 in El; [|intros o ty E; discriminate E].
      rewrite Proofs.sort_with_check_agree.swc_lk_sk in El.
      destruct (assoc_lookup S_eq_dec sk0 (col_sks (inst_collage Q))) as [ty|] eqn:Eg;
        cbn [option_map] in El; [|discriminate].
      injection El as <-.
      apply ci_assoc_in in Eg.
      change (col_sks (inst_collage Q)) with ([] ++ inst_sks Q) in Eg.
      destruct (ci_sk6 sk0 ty Eg) as (p & Ep & Hp).
      exists p, (inl ty), []. split; [exact Ep|]. split; [reflexivity|].
      split; [constructor|]. exact (ci_closed2 c' p _ Hp).
    - (* obj *)
      rewrite Proofs.lit_bridge_b3.lb3_KS_obj in Hs.
      destruct (SL1 (h_obj o ty) syms1) as [[ss r]|] eqn:El; [|discriminate].
      destruct ss; [|discriminate]. injection Hs as <-.
      destruct (ci_obj1 o ty _ El) as (Er & Hlok). injection Er as Er; subst.
      exists (t_obj o ty), (inl ty), [(o, ty)]. split; [reflexivity|]. split; [reflexivity|].
      split; [constructor; [exact Hlok|constructor]|].
      unfold Spec.base_decide_sound.sort_of.
      rewrite Proofs.lit_bridge_b3.lb3_KS_obj.
      change (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th2 [(o, ty)])) with
        (colP ++ Proofs.lit_bridge_b3.lb3_lent Ty En2 Sym Fk2 Att2 Gen Sk Obj [(o, ty)]).
      rewrite Proofs.lit_bridge_b3.lb3_sl_app.
      destruct (SL2 (h_obj o ty) colP) as [e|] eqn:E.
      + apply Proofs.sort_with_check_agree.swc_lk_obj in E. rewrite (proj1 E). reflexivity.
      + rewrite Proofs.lit_bridge_b3.lb3_sl_lent_in; [reflexivity|left; reflexivity].
  Qed.

  Lemma ci_HS : ci_HS_prop.
  Proof using Hok HL.
    intros c c' tm s _ Hc Hs.
    destruct (ci_core c c' Hc tm s Hs) as (p & s' & L' & Bp & Es & FL & Hp).
    exists p, s'. split; [exact Bp|]. split; [exact Es|].
    exists L'. split; [exact FL | exact Hp].
  Qed.

  (* ---------------- HAX: beta of each axiom ---------------- *)

  Lemma ci_back_dst (T : sch_term V Ty Sym Fk2 Att2 Obj) :
    back (col_sch_lift (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) T))
    = Some (col_sch_lift T).
  Proof.
    unfold sbc_lift_dst.
    induction T as [y|f args IH|a u IH|k u IH|g|s|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind.
    - reflexivity.
    - cbn [sbc_term_map col_sch_lift]. rewrite hb_sym, map_map.
      rewrite (hb_go_F2 V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb _
        (map col_sch_lift args)); [reflexivity|].
      apply ci_F2_map. exact IH.
    - cbn [sbc_term_map col_sch_lift]. rewrite hb_att_inr, IH. reflexivity.
    - cbn [sbc_term_map col_sch_lift]. rewrite hb_fk_dst, IH. reflexivity.
    - destruct g.
    - destruct s.
    - reflexivity.
  Qed.

  Lemma ci_back_ts (T : Spec.base_typeside.ts_term V Ty Sym Obj) :
    back (col_ts_lift T) = Some (col_ts_lift T).
  Proof.
    induction T as [y|f args IH|a u IH|k u IH|g|s|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind.
    - reflexivity.
    - cbn [col_ts_lift]. rewrite hb_sym.
      rewrite (hb_go_F2 V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb _
        (map col_ts_lift args)); [reflexivity|].
      apply ci_F2_map. exact IH.
    - destruct a.
    - destruct k.
    - destruct g.
    - destruct s.
    - reflexivity.
  Qed.

  Lemma ci_back_src (T : sch_term V Ty Sym Fk1 Att1 Obj) l2 :
    Spec.base_mapping_eqs.trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M T = Spec.base_translate.tr_ok l2 ->
    back (col_sch_lift (sbc_lift_src (Fk2 := Fk2) (Att2 := Att2) T))
    = Some (col_sch_lift l2).
  Proof.
    unfold sbc_lift_src, Spec.base_mapping_eqs.trans_sch. revert l2.
    induction T as [y|f args IH|a u IH|k u IH|g|s|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros l2 H;
      cbn [Spec.base_translate.map_trans_term] in H.
    - injection H as <-. reflexivity.
    - match type of H with
      | (match ?X with inl _ => _ | inr _ => _ end) = _ =>
          destruct X as [rs|e] eqn:E; [|discriminate]
      end.
      injection H as <-.
      cbn [sbc_term_map col_sch_lift]. rewrite hb_sym, map_map.
      rewrite (hb_go_F2 V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb _
        (map col_sch_lift rs)); [reflexivity|].
      revert rs E. induction IH as [|a args Ha _ IHl]; intros rs E.
      + cbn in E. injection E as <-. constructor.
      + cbn in E.
        match type of E with
        | context [match ?Y with Spec.base_translate.tr_ok _ => _ | Spec.base_translate.tr_err _ => _ end] =>
            destruct Y as [r|e] eqn:Ea; [|discriminate]
        end.
        match type of E with
        | (match ?Z with inl _ => _ | inr _ => _ end) = _ =>
            destruct Z as [rs0|e] eqn:E'; [|discriminate]
        end.
        injection E as <-. cbn [map]. constructor.
        * exact (Ha r eq_refl).
        * exact (IHl rs0 eq_refl).
    - match type of H with
      | context [match ?Y with Spec.base_translate.tr_ok _ => _ | Spec.base_translate.tr_err _ => _ end] =>
          destruct Y as [r|e] eqn:Er; [|discriminate]
      end.
      destruct (map_att_img Att1_eq_dec M a) as [i|] eqn:Ei; [|discriminate].
      injection H as <-.
      cbn [sbc_term_map col_sch_lift]. rewrite hb_att_inl, (IH r eq_refl), Ei.
      rewrite ci_csl_subst1, ci_csl_tsl. reflexivity.
    - match type of H with
      | context [match ?Y with Spec.base_translate.tr_ok _ => _ | Spec.base_translate.tr_err _ => _ end] =>
          destruct Y as [r|e] eqn:Er; [|discriminate]
      end.
      destruct (map_fk_img Fk1_eq_dec M k) as [[e2 path]|] eqn:Ek; [|discriminate].
      injection H as <-.
      cbn [sbc_term_map col_sch_lift]. rewrite hb_fk_src, (IH r eq_refl), Ek.
      rewrite Proofs.sigma_by_chase_sub_read_r3.r3_ap_csl. reflexivity.
    - destruct g.
    - destruct s.
    - injection H as <-. reflexivity.
  Qed.

  Lemma ci_lift_lp c (l r : sch_term V Ty Sym Fk2 Att2 Obj) :
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Spec.base_mapping_eqs.empty_set_eq_dec
      Spec.base_mapping_eqs.empty_set_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.sigma_pointwise.sch_theory (map_dst M))
      (Spec.sigma_pointwise.lit_ok java_tys obj_test (map_dst M)) c l r ->
    LP2 th2 lokP c (col_sch_lift l) (col_sch_lift r).
  Proof using Hok.
    intros (L' & HF & HP).
    exists L'. split.
    - rewrite ci_PT. exact HF.
    - eapply Proofs.delta_inst_provable.pv_lift; [exact HP| | |].
      + intros h e H.
        change (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits
          (Spec.sigma_pointwise.sch_theory (map_dst M)) L')) with
          (kb_syms_of (sch_collage (Gen := Empty_set) (Sk := Empty_set) (map_dst M)) ++
           Proofs.lit_bridge_b3.lb3_lent Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj L')
          in H.
        change (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th2 L')) with
          (colP ++ Proofs.lit_bridge_b3.lb3_lent Ty En2 Sym Fk2 Att2 Gen Sk Obj L').
        rewrite Proofs.lit_bridge_b3.lb3_sl_app in H |- *.
        match type of H with
        | match ?Y with Some _ => _ | None => _ end = _ =>
            destruct Y as [e0|] eqn:E1
        end.
        * injection H as <-. rewrite <- ci_PT in E1.
          erewrite Proofs.delta_inst_provable.syms_mono by exact E1. reflexivity.
        * apply Proofs.lit_bridge_b3.lb3_sl_lent_some in H as (o & ty & -> & Hin & ->).
          cbn [Proofs.delta_inst_provable.hl].
          destruct (SL2 (h_obj o ty) colP) as [e1|] eqn:E2.
          -- apply Proofs.sort_with_check_agree.swc_lk_obj in E2.
             rewrite (proj1 E2). reflexivity.
          -- rewrite Proofs.lit_bridge_b3.lb3_sl_lent_in; [reflexivity|exact Hin].
      + intros s Hs. change (In s (kb_tys_of (inst_collage P))).
        unfold kb_tys_of. cbn [col_sig col_ens inst_collage sch_collage].
        rewrite ci_PT. exact Hs.
      + intros c0 l0 r0 Hin.
        change (In (c0, l0, r0) (Spec.base_decide_free.kb_eqs
          (col_to_kb (sch_collage (Gen := Empty_set) (Sk := Empty_set) (map_dst M)))))
          in Hin.
        rewrite <- ci_PT in Hin.
        eapply Proofs.delta_inst_provable.eqs_lift with (I := P). exact Hin.
  Qed.

  Lemma ci_ax_case c c' l r s (pl pr : T2) :
    In (c', pl, pr) (Spec.base_decide_free.kb_eqs th2) ->
    Spec.base_decide_sound.ctx_declared th1 c -> cb c = Some c' ->
    SO1 th1 c l = Some s -> SO1 th1 c r = Some s ->
    back l = Some pl -> back r = Some pr -> rel c' l r.
  Proof using Hok HL.
    intros Hin Hd Hc Hl Hr Bl Br.
    destruct (ci_core c c' Hc l s Hl) as (p1 & s1 & L1 & B1 & E1 & F1 & H1).
    destruct (ci_core c c' Hc r s Hr) as (p2 & s2 & L2 & B2 & E2 & F2 & H2).
    rewrite Bl in B1. injection B1 as <-. rewrite Br in B2. injection B2 as <-.
    rewrite E1 in E2. injection E2 as <-.
    exists pl, pr. split; [exact Bl|]. split; [exact Br|].
    exists (L1 ++ L2). split; [apply Forall_app; split; assumption|].
    apply Spec.base_decide_sound.pv_ax with (s := s1).
    - exact Hin.
    - intros y sy Hy. exact (ci_decl c c' Hd Hc y sy Hy).
    - exact (ci_mono L1 (L1 ++ L2) c' pl s1 (incl_appl L2 (incl_refl L1)) H1).
    - exact (ci_mono L2 (L1 ++ L2) c' pr s1 (incl_appr L1 (incl_refl L2)) H2).
  Qed.

  Lemma ci_eqs_cases c l r :
    In (c, l, r) (Spec.base_decide_free.kb_eqs th1) ->
    (exists se, In se (sch_eqs (inst_sch Q)) /\
       c = [(sch_eq_var se, inr (sch_eq_en se))] /\
       l = col_sch_lift (sch_eq_lhs se) /\ r = col_sch_lift (sch_eq_rhs se)) \/
    (exists te, In te (Spec.base_typeside.ts_eqs (sch_ts (inst_sch Q))) /\
       c = ts_ctx_to_col (Spec.base_typeside.ts_eq_ctx te) /\
       l = col_ts_lift (Spec.base_typeside.ts_eq_lhs te) /\
       r = col_ts_lift (Spec.base_typeside.ts_eq_rhs te)) \/
    (exists ie, In ie (inst_eqs Q) /\ c = [] /\ l = ieq_lhs ie /\ r = ieq_rhs ie).
  Proof.
    intro Hin.
    change (In (c, l, r) (map col_eq_to_kb
      ((map sch_eq_to_col (sch_eqs (inst_sch Q))
        ++ map ts_eq_to_col (Spec.base_typeside.ts_eqs (sch_ts (inst_sch Q))))
       ++ map inst_eq_to_col (inst_eqs Q)))) in Hin.
    apply in_map_iff in Hin as [q [Hq Hin]].
    apply in_app_iff in Hin as [Hin|Hin]; [apply in_app_iff in Hin as [Hin|Hin]|].
    - apply in_map_iff in Hin as [se [<- Hse]].
      unfold col_eq_to_kb, sch_eq_to_col in Hq. cbn in Hq. injection Hq as <- <- <-.
      left. exists se. repeat split; [exact Hse].
    - apply in_map_iff in Hin as [te [<- Hte]].
      unfold col_eq_to_kb, ts_eq_to_col in Hq. cbn in Hq. injection Hq as <- <- <-.
      right; left. exists te. repeat split; [exact Hte].
    - apply in_map_iff in Hin as [ie [<- Hie]].
      unfold col_eq_to_kb, inst_eq_to_col in Hq. cbn in Hq. injection Hq as <- <- <-.
      right; right. exists ie. repeat split; [exact Hie].
  Qed.

  Lemma ci_ts_in te : In te (Spec.base_typeside.ts_eqs (sch_ts (inst_sch P))) ->
    In (ts_ctx_to_col (Spec.base_typeside.ts_eq_ctx te),
        col_ts_lift (Spec.base_typeside.ts_eq_lhs te),
        col_ts_lift (Spec.base_typeside.ts_eq_rhs te))
      (Spec.base_decide_free.kb_eqs th2).
  Proof.
    intro H.
    change (In (ts_ctx_to_col (Spec.base_typeside.ts_eq_ctx te),
        col_ts_lift (Spec.base_typeside.ts_eq_lhs te),
        col_ts_lift (Spec.base_typeside.ts_eq_rhs te)) (map col_eq_to_kb
      ((map sch_eq_to_col (sch_eqs (inst_sch P))
        ++ map ts_eq_to_col (Spec.base_typeside.ts_eqs (sch_ts (inst_sch P))))
       ++ map inst_eq_to_col (inst_eqs P)))).
    apply in_map_iff. exists (ts_eq_to_col te). split; [reflexivity|].
    apply in_app_iff. left. apply in_app_iff. right. apply in_map. exact H.
  Qed.

  Lemma ci_cb_ts (ctx : Spec.base_typeside.ts_ctx V Ty) :
    cb (ts_ctx_to_col (En := (En1 + En2)%type) ctx) = Some (ts_ctx_to_col ctx).
  Proof.
    induction ctx as [|[v ty] ctx IH]; [reflexivity|].
    change (cb ((v, @inl Ty (En1 + En2) ty) :: ts_ctx_to_col ctx) =
      Some ((v, @inl Ty En2 ty) :: ts_ctx_to_col ctx)).
    cbn [Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_cb
         Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_sb].
    rewrite IH. reflexivity.
  Qed.

  Lemma ci_HAX : ci_HAX_prop.
  Proof using Hok HL.
    intros c l r s Hin Hd Hl Hr c' Hc.
    destruct (ci_eqs_cases c l r Hin) as
      [(se & Hse & -> & -> & ->)|[(te & Hte & -> & -> & ->)|(ie & Hie & -> & -> & ->)]].
    - rewrite ci_QC in Hse.
      destruct (Proofs.sigma_by_chase_sub_read_r3.r3_C_eqs _ M C se ci_HC Hse)
        as [(q & Hq & ->)|(q & Hq & ->)];
        cbn [sch_eq_var sch_eq_en sch_eq_lhs sch_eq_rhs] in *.
      + (* an equation of the source schema *)
        destruct Hok as [[Hh _] _]. unfold sbc_hyps in Hh. cbv zeta in Hh.
        destruct Hh as (_&_&_&_&Hre&_).
        destruct (Hre q Hq) as (en2 & l2 & r2 & H1 & H2 & H3 & H4).
        cbn [Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_cb
             Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_sb sbc2_en_back] in Hc.
        rewrite H1 in Hc. cbn [option_map] in Hc. injection Hc as <-.
        exists (col_sch_lift l2), (col_sch_lift r2).
        split; [exact (ci_back_src _ _ H2)|]. split; [exact (ci_back_src _ _ H3)|].
        apply ci_lift_lp.
        destruct (Proofs.lit_bridge.lit_bridge_col_eq_proof V Ty En2 Sym Fk2 Att2
                    Empty_set Empty_set Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
                    Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                    Spec.base_mapping_eqs.empty_set_eq_dec
                    Spec.base_mapping_eqs.empty_set_eq_dec Obj_eq_dec En2_eq_dec
                    _ _ _ _ H4) as (L' & HF & HP).
        exists L'. split; [|exact HP].
        eapply Forall_impl; [|exact HF].
        intros p Hp. cbv beta in Hp.
        apply (proj2 (Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof V Ty En2 Sym
                        Fk2 Att2 Obj Cls java_tys obj_test Ty_eq_dec
                        (map_dst M) p)).
        exact Hp.
      + (* an equation of the target schema *)
        cbn [Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_cb
             Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_sb sbc2_en_back option_map] in Hc.
        injection Hc as <-.
        eapply ci_ax_case; [| exact Hd | reflexivity | exact Hl | exact Hr
                            | apply ci_back_dst | apply ci_back_dst].
        eapply Proofs.sigma_by_chase_sub_read_r3.r3_eq_sch_in.
        rewrite ci_PT. exact Hq.
    - (* a typeside equation *)
      rewrite ci_ts in Hte.
      rewrite ci_cb_ts in Hc. injection Hc as <-.
      eapply ci_ax_case; [exact (ci_ts_in te Hte) | exact Hd | apply ci_cb_ts
                          | exact Hl | exact Hr | apply ci_back_ts | apply ci_back_ts].
    - (* an equation of J *)
      cbn [Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_cb] in Hc. injection Hc as <-.
      destruct Hok as [[_ [_ [_ [Hs _]]]] _].
      unfold sbc2_shape in Hs. cbv zeta in Hs.
      destruct Hs as (_&_&_&_&_&_&H7&_).
      destruct (H7 ie Hie) as (pl & pr & Bl & Br & HLP).
      exists pl, pr. split; [exact Bl|]. split; [exact Br|]. exact HLP.
  Qed.

  Lemma ci_open_holds : ci_open.
  Proof using Hok HL. exact ci_HAX. Qed.

  Lemma ci_main : ci_open -> forall l r,
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec th1 [] l r ->
    rel [] l r.
  Proof using Hok HL.
    intros ci_HAX l r H.
    exact (Proofs.sigma_by_chase_sub4_back_hom_gen.sbh_main
      V Ty Sym Obj (En1 + En2) (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S
      En2 Fk2 Att2 Gen Sk V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec
      En_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      th1 th2 lokP eb back ci_HD ci_HS ci_HAX (ci_HSYM ci_HS) (ci_HATT ci_HS) (ci_HFK ci_HS) ci_HSUB
      [] l r H [] eq_refl).
  Qed.

End Inst.

(* sbc4_back_hom split in two: the axiom part (ci_HAX_prop, stated per
   instance below) and the reduction from it. Both are proved:
   sbc4_back_hom_open_proof and sbc4_back_hom_reduction. *)
Definition sbc4_back_hom_open : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj),
    sbc2_stage_ok java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out C eds0
      igb isb J t ->
    forall L : list (Obj * Ty),
    Forall (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch (chi_pres J))) L ->
    ci_open V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys
      obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec
      S_eq_dec M out igb isb J L.

Theorem sbc4_back_hom_reduction :
  sbc4_back_hom_open -> Proofs.sigma_by_chase_iface4.sbc4_back_hom.
Proof.
  intro Hopen.
  unfold Proofs.sigma_by_chase_iface4.sbc4_back_hom.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s
    M I out C eds0 igb isb J t.
  cbv zeta. intros Hok q q' [L [HL HP]].
  exact (ci_main V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out C eds0 igb isb J t
    Hok L HL
    (Hopen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out C eds0 igb isb J t
      Hok L HL)
    q q' HP).
Qed.

Theorem sbc4_back_hom_open_proof : sbc4_back_hom_open.
Proof. exact ci_open_holds. Qed.

Theorem sbc4_back_hom_proof : Proofs.sigma_by_chase_iface4.sbc4_back_hom.
Proof. exact (sbc4_back_hom_reduction sbc4_back_hom_open_proof). Qed.

Print Assumptions sbc4_back_hom_proof.
