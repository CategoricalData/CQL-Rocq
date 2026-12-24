(* Piece rnt_lift_sort of Proofs/sigma_by_chase_rnt_iface.v (row
   sigma-by-chase): a term of T typed in the
   context (v: e2) keeps its sort when lifted into the one schema C and
   read in the theory of a presentation Q on C, provided v has sort
   inr e2 in the decider's context and every literal of the term has its
   type there.

   Proof: induction on the term (Proofs.base_term.term_induction_proof),
   inverting has_sort at each node, done once for a general renaming
   (fkm, attm, enm) of T's keys, attributes and entities into a collage
   Cl:
   - var: the one-entry context forces the variable to be v;
   - sym: sym_lookup's first entry for h_sym f is the first sig_syms
     entry for f (the literal entries before it have other heads), which
     is the entry maps_to names;
   - fk / att: r3_fk_sort_c and rntc_att_sort_c, from keys_agree on Cl;
   - obj: the literal hypothesis;
   - gen / sk: Empty_set. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_typeside Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.sigma_by_chase
  Proofs.sigma_by_chase_rnt_iface.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_decide_free Spec.base_translate
  Spec.base_mapping_check Spec.base_schema_check Proofs.base_term
  Proofs.dlt_h_ax_ent_core Proofs.sigma_by_chase_sub_read_r3
  Proofs.sigma_by_chase_sub_rnt_C_sorts.
Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.

Section LiftSort.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation sym_entry :=
    (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))%type.
  Local Abbreviation SLk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk
    Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ksort := (Spec.base_decide_cong.kb_sort V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En_eq_dec).
  Local Abbreviation SOc Cl c t := (Spec.base_decide_sound.sort_of V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En_eq_dec (Spec.base_saturate_correct.col_theory Cl) c t).

  Lemma rls_slk_app h (l1 l2 : list sym_entry) :
    SLk h (l1 ++ l2) =
    match SLk h l1 with Some e => Some e | None => SLk h l2 end.
  Proof.
    induction l1 as [|[h' e'] l1 IH]; cbn; [reflexivity|].
    destruct (Spec.base_decide_cong.head_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h');
      [reflexivity|exact IH].
  Qed.

  Lemma rls_slk_objs (Cl : col) f :
    SLk (h_sym f) (kb_obj_entries Cl) = None.
  Proof.
    unfold kb_obj_entries.
    induction (flat_map _ (col_eqs Cl)) as [|[o ty] l IH]; cbn; [reflexivity|].
    exact IH.
  Qed.

  Lemma rls_slk_syms (l : list (Sym * (list Ty * Ty))) f dom cod :
    maps_to l f (dom, cod) ->
    SLk (h_sym f)
      (map (fun p : Sym * (list Ty * Ty) =>
              (h_sym (fst p), (map (@inl Ty En) (fst (snd p)),
                               @inl Ty En (snd (snd p))))) l)
    = Some (map inl dom, inl cod).
  Proof.
    intros (l1 & l2 & -> & Hno).
    rewrite map_app.
    rewrite rls_slk_app.
    assert (E : SLk (h_sym f)
      (map (fun p : Sym * (list Ty * Ty) =>
              (h_sym (fst p), (map (@inl Ty En) (fst (snd p)),
                               @inl Ty En (snd (snd p))))) l1) = None).
    { induction l1 as [|[f' x] l1 IH]; cbn; [reflexivity|].
      destruct (Sym_eq_dec f f') as [->|Hne].
      - exfalso. apply (Hno x). left. reflexivity.
      - apply IH. intros y Hy. apply (Hno y). right. exact Hy. }
    rewrite E. cbn.
    destruct (Sym_eq_dec f f) as [_|C]; [reflexivity|congruence].
  Qed.

  Lemma rls_slk_sym (Cl : col) f dom cod :
    maps_to (sig_syms (col_sig Cl)) f (dom, cod) ->
    SLk (h_sym f) (kb_syms_of Cl) = Some (map inl dom, inl cod).
  Proof.
    intro H. unfold kb_syms_of.
    rewrite rls_slk_app, rls_slk_objs, rls_slk_app.
    unfold kb_sym_entries. rewrite (rls_slk_syms _ f dom cod H). reflexivity.
  Qed.

  Lemma rls_maps_to_one {K X : Type} (k : K) (x : X) k' x' :
    maps_to [(k, x)] k' x' -> k' = k /\ x' = x.
  Proof.
    intros (l1 & l2 & E & _).
    destruct l1 as [|p l1]; cbn in E.
    - injection E as -> -> _. split; reflexivity.
    - injection E as _ E. destruct l1; discriminate E.
  Qed.

  Lemma rls_maps_to_in {K X : Type} (l : list (K * X)) k x :
    maps_to l k x -> In (k, x) l.
  Proof.
    intros (l1 & l2 & -> & _). apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma rls_maps_to_nil {K X : Type} (k : K) (x : X) :
    ~ maps_to [] k x.
  Proof.
    intros (l1 & l2 & E & _). destruct l1; discriminate E.
  Qed.

  Section Gen.
    Context {En2 Fk2 Att2 Cls : Type}.
    Variable obj_test : Cls -> Obj -> obj_verdict.
    Variable D : term_decls Ty En2 Sym Fk2 Att2 Empty_set Empty_set Cls.
    Variable Cl : col.
    Variable fkm : Fk2 -> Fk.
    Variable attm : Att2 -> Att.
    Variable enm : En2 -> En.
    Variable v : V.
    Variable e2 : En2.
    Variable c : Spec.base_decide.dp_ctx V Ty En.

    Hypothesis HKF : keys_agree (col_fks Cl).
    Hypothesis HKA : keys_agree (col_atts Cl).
    Hypothesis Hsig : sig_syms (col_sig Cl) = sig_syms (td_sig D).
    Hypothesis Hfk : forall k a b, maps_to (td_fks D) k (a, b) ->
      In (fkm k, (enm a, enm b)) (col_fks Cl).
    Hypothesis Hatt : forall a e ty, maps_to (td_atts D) a (e, ty) ->
      In (attm a, (enm e, ty)) (col_atts Cl).
    Hypothesis Hv : Spec.base_decide_cong.ctx_lookup V Ty En V_eq_dec v c
      = Some (inr (enm e2)).

    Local Abbreviation stm := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).

    Definition rls_lift (t : stm) : tm :=
      Spec.base_translate.sch_term_lift (Gen := Gen) (Sk := Sk)
        (sbc_term_map fkm attm t).

    Definition rls_srt (s : sort Ty En2) : Ty + En :=
      match s with s_ty ty => inl ty | s_en e => inr (enm e) end.

    Definition rls_P (t : stm) : Prop :=
      forall s, has_sort obj_test D [] [(v, e2)] t s ->
      (forall o ty, In (o, ty) (term_objs t) ->
         SOc Cl c (t_obj o ty) = Some (inl ty)) ->
      SOc Cl c (rls_lift t) = Some (rls_srt s).

    Lemma rls_args (args : list stm) (dom : list Ty) :
      Forall rls_P args ->
      Forall2 (fun u d => has_sort obj_test D [] [(v, e2)] u (s_ty d)) args dom ->
      (forall o ty, In (o, ty) (flat_map term_objs args) ->
         SOc Cl c (t_obj o ty) = Some (inl ty)) ->
      (fix args_ok (ts : list tm) (ss : list (Ty + En)) {struct ts} : bool :=
         match ts, ss with
         | [], [] => true
         | u :: ts', s :: ss' =>
             match ksort (kb_syms_of Cl) c u with
             | Some s' => Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s'
                          && args_ok ts' ss'
             | None => false
             end
         | _, _ => false
         end) (map rls_lift args) (map inl dom) = true.
    Proof.
      intros HP HF. revert HP. induction HF as [|u d us ds Hu _ IH];
        intros HP Hobj; [reflexivity|].
      inversion HP as [|u' us' Pu Pus]; subst.
      cbn [map].
      assert (Hs : SOc Cl c (rls_lift u) = Some (inl d)).
      { apply (Pu (s_ty d) Hu). intros o ty Hin. apply Hobj.
        cbn [flat_map]. apply in_or_app. left. exact Hin. }
      unfold Spec.base_decide_sound.sort_of in Hs.
      change (Spec.base_decide_free.kb_syms (Spec.base_saturate_correct.col_theory Cl))
        with (kb_syms_of Cl) in Hs.
      rewrite Hs.
      rewrite (Proofs.sigma_by_chase_sub_read_r3.r3_srt_eqb_refl Ty_eq_dec En_eq_dec).
      cbn [andb]. apply IH; [exact Pus|].
      intros o ty Hin. apply Hobj. cbn [flat_map]. apply in_or_app. right. exact Hin.
    Qed.

    Lemma rls_main (t : stm) : rls_P t.
    Proof.
      induction t as [x|f args IHargs|a arg IH|k arg IH|g|s|o ty]
        using (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2
                 Empty_set Empty_set Obj); intros srt Hs Hobj.
      - inversion Hs as [x' ty Hm _ _| x' en Hm _ _| | | | | |]; subst.
        + exfalso. exact (rls_maps_to_nil _ _ Hm).
        + destruct (rls_maps_to_one _ _ _ _ Hm) as [-> ->].
          exact Hv.
      - inversion Hs as [| |o ty c0 _ _ _|f' args' dom cod Hm HF _| | | |]; subst.
        unfold rls_lift. cbn [sbc_term_map Spec.base_translate.sch_term_lift].
        rewrite map_map.
        unfold Spec.base_decide_sound.sort_of. cbn [Spec.base_decide_cong.kb_sort].
        change (Spec.base_decide_free.kb_syms (Spec.base_saturate_correct.col_theory Cl))
          with (kb_syms_of Cl).
        rewrite (rls_slk_sym Cl f dom cod) by (rewrite Hsig; exact Hm).
        pose proof (rls_args args dom IHargs HF Hobj) as Ha.
        unfold rls_lift in Ha.
        cbn [rls_srt]. rewrite Ha. reflexivity.
      - inversion Hs as [| | | |a' arg' en ty Hm Harg _| | |]; subst.
        unfold rls_lift. cbn [sbc_term_map Spec.base_translate.sch_term_lift].
        apply (Proofs.sigma_by_chase_sub_rnt_C_sorts.rntc_att_sort_c V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                 Obj_eq_dec En_eq_dec Cl c (attm a) _ (enm en) ty HKA).
        + exact (Hatt a en ty Hm).
        + exact (IH (s_en en) Harg Hobj).
      - inversion Hs as [| | | | |k' arg' en1 en2 Hm Harg _| |]; subst.
        unfold rls_lift. cbn [sbc_term_map Spec.base_translate.sch_term_lift].
        apply (Proofs.sigma_by_chase_sub_read_r3.r3_fk_sort_c V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                 Obj_eq_dec En_eq_dec Cl c (fkm k) _ (enm en1) (enm en2) HKF).
        + exact (Hfk k en1 en2 Hm).
        + exact (IH (s_en en1) Harg Hobj).
      - destruct g.
      - destruct s.
      - inversion Hs; subst. cbn [rls_srt].
        apply Hobj. left. reflexivity.
    Qed.
  End Gen.
End LiftSort.

Theorem rnt_lift_sort_proof : rnt_lift_sort.
Proof.
  unfold rnt_lift_sort.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec Obj_eq_dec M C Q v e2 t srt.
  cbv zeta. intros HC HQC HKF HKA Hs c Hv Hobj.
  assert (HKF' : keys_agree (col_fks (inst_collage Q))).
  { change (keys_agree (sch_fks (inst_sch Q))). rewrite HQC. exact HKF. }
  assert (HKA' : keys_agree (col_atts (inst_collage Q))).
  { change (keys_agree (sch_atts (inst_sch Q))). rewrite HQC. exact HKA. }
  unfold sbc_schema in HC.
  destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
    as [links|err]; [|discriminate].
  injection HC as HC.
  pose proof (rls_main V_eq_dec Ty_eq_dec Sym_eq_dec
    (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
    (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec
    (sbc_sum_eq_dec En1_eq_dec En2_eq_dec)
    obj_test (Spec.base_mapping_check.dst_decls java_tys M) (inst_collage Q)
    (@sbcf_dst En1 Fk1 Fk2) (@inr Att1 Att2) (@inr En1 En2) v e2 c
    HKF' HKA') as Hmain.
  assert (Hsig : sig_syms (col_sig (inst_collage Q))
                 = sig_syms (td_sig (Spec.base_mapping_check.dst_decls java_tys M))).
  { change (sig_syms (ts_sig (sch_ts (inst_sch Q)))
            = sig_syms (ts_sig (sch_ts (map_dst M)))).
    rewrite HQC, <- HC. reflexivity. }
  specialize (Hmain Hsig).
  assert (Hfk : forall k a b,
      maps_to (td_fks (Spec.base_mapping_check.dst_decls java_tys M)) k (a, b) ->
      In (@sbcf_dst En1 Fk1 Fk2 k, (@inr En1 En2 a, @inr En1 En2 b))
         (col_fks (inst_collage Q))).
  { intros k a b Hm. apply rls_maps_to_in in Hm.
    change (In (@sbcf_dst En1 Fk1 Fk2 k, (@inr En1 En2 a, @inr En1 En2 b))
               (sch_fks (inst_sch Q))).
    rewrite HQC, <- HC. cbn [sch_fks]. apply in_or_app. right. apply in_or_app. left.
    apply in_map_iff. exists (k, (a, b)). split; [reflexivity|exact Hm]. }
  assert (Hatt : forall a e ty,
      maps_to (td_atts (Spec.base_mapping_check.dst_decls java_tys M)) a (e, ty) ->
      In (@inr Att1 Att2 a, (@inr En1 En2 e, ty)) (col_atts (inst_collage Q))).
  { intros a e ty Hm. apply rls_maps_to_in in Hm.
    change (In (@inr Att1 Att2 a, (@inr En1 En2 e, ty)) (sch_atts (inst_sch Q))).
    rewrite HQC, <- HC. cbn [sch_atts]. apply in_or_app. right.
    apply in_map_iff. exists (a, (e, ty)). split; [reflexivity|exact Hm]. }
  specialize (Hmain Hfk Hatt Hv t srt Hs Hobj).
  unfold rls_lift, rls_srt in Hmain. destruct srt; exact Hmain.
Qed.

Print Assumptions rnt_lift_sort_proof.
