(* Piece sd-valid: the counit
   sorts gap sdv_gap_counit_sorts (Proofs/sd_valid.v).
   Proved here: sdvc_reduce, sdvc_gap_of_core (gap from
   the Prop sdvc_core); sdvt_trans (translation along M keeps
   sorts, over any declarations matching M's schemas) and
   sdvc_core_of_delta (sdvc_core from the Prop sdvc_delta_eqs_sorted:
   the equations of delta_M(J)'s presentation are well sorted over its
   own declarations). sdvc_delta_eqs_sorted, and with it the counit
   sorts gap, is proved in Proofs/sd_valid_deqs_final.v. No axioms,
   nothing admitted. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_counit Spec.base_instance_check.
From CqlCoq Require Import Proofs.base_term_type Proofs.sort_with_check_agree
  Proofs.sd_counit Proofs.sigma_pw_trans_sort Proofs.sd_valid_unit.
From CqlCoq Require Proofs.sd_valid_counit_shape Proofs.sigma_tables Proofs.sigma_pres
  Proofs.delta_inst_valid Proofs.base_term.
From CqlCoq Require Spec.base_transform_shape Spec.base_transform_check
  Spec.sd_valid.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.

Import Spec.base_transform_shape Spec.base_transform_check.

(* ------------------------------------------------------------------ *)
(* Generic reduction, for any transform T.                             *)
(* ------------------------------------------------------------------ *)

Lemma sdvc_reduce {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
  (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
  (Vd : forall x y : V, {x = y} + {x <> y})
  (Tyd : forall x y : Ty, {x = y} + {x <> y})
  (End : forall x y : En, {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (Fkd : forall x y : Fk, {x = y} + {x <> y})
  (Attd : forall x y : Att, {x = y} + {x <> y})
  (G1d : forall x y : Gen1, {x = y} + {x <> y})
  (S1d : forall x y : Sk1, {x = y} + {x <> y})
  (G2d : forall x y : Gen2, {x = y} + {x <> y})
  (S2d : forall x y : Sk2, {x = y} + {x <> y})
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) :
  inst_sch (tf_src T) = inst_sch (tf_dst T) ->
  (forall e, In e (inst_eqs (tf_src T)) ->
     exists s, has_sort obj_test (tfc_src_decls java_tys T) [] []
                 (ieq_lhs e) s
            /\ has_sort obj_test (tfc_src_decls java_tys T) [] []
                 (ieq_rhs e) s) ->
  (forall g en, maps_to (inst_gens (tf_src T)) g en -> exists w,
     tf_gen_img G1d T g = Some w
     /\ has_sort obj_test (tsh_decls java_tys T) [] [] w (s_en en)) ->
  (forall k ty, maps_to (inst_sks (tf_src T)) k ty -> exists w,
     tf_sk_img S1d T k = Some w
     /\ has_sort obj_test (tsh_decls java_tys T) [] [] w (s_ty ty)) ->
  forall e, In e (inst_eqs (tf_src T)) ->
  forall l r, tfc_images G1d S1d T e l r ->
  exists s,
    (tfc_dst_type java_tys obj_test Vd Tyd End Symd Fkd Attd G2d S2d T l
      = type_ok s) /\
    (tfc_dst_type java_tys obj_test Vd Tyd End Symd Fkd Attd G2d S2d T r
      = type_ok s) /\
    (tfc_src_type java_tys obj_test Vd Tyd End Symd Fkd Attd G1d S1d T
      (ieq_lhs e) = type_ok s) /\
    (tfc_src_type java_tys obj_test Vd Tyd End Symd Fkd Attd G1d S1d T
      (ieq_rhs e) = type_ok s).
Proof.
  intros Hsch Heqs Hg Hk e He l r [Hl Hr].
  destruct (Heqs e He) as [s [Hls Hrs]].
  unfold tfc_src_decls in Hls, Hrs. rewrite Hsch in Hls, Hrs.
  unfold tsh_decls in Hg, Hk.
  destruct (Proofs.sort_with_check_agree.swc_subst obj_test G1d S1d T
              _ _ _ _ _ _ _ _ _ Hg Hk _ _ Hls) as (l' & El & Hl').
  destruct (Proofs.sort_with_check_agree.swc_subst obj_test G1d S1d T
              _ _ _ _ _ _ _ _ _ Hg Hk _ _ Hrs) as (r' & Er & Hr').
  unfold tfc_trans in Hl, Hr.
  rewrite Hl in El. rewrite Hr in Er.
  injection El as <-. injection Er as <-.
  exists s.
  unfold tfc_dst_type, tsh_type, tfc_src_type, tfc_src_decls, tsh_decls.
  rewrite Hsch.
  repeat split;
    apply (proj2 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _
                    obj_test _ [] [] Vd Tyd End Symd Fkd Attd _ _ _ s));
    assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The open part: the core facts about a finished counit.              *)
(* ------------------------------------------------------------------ *)

Definition sdvc_core : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dvJ : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    (* M is a schema mapping S -> T *)
    Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
    (* M respects S's equations *)
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* JP is an instance presentation on T *)
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    (* J's decider and Sigma's decider answer rightly *)
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec d ->
    (* the counit finishes *)
    Spec.sd_counit.sd_counit_pres V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dvJ dJ fuelJ dv d fuel M JP
    = Spec.sd_counit.sdr_ok o ->
  (inst_sch (Spec.base_transform.tf_src (Spec.sd_counit.sdo_trans o))
    = inst_sch (Spec.base_transform.tf_dst (Spec.sd_counit.sdo_trans o))) /\
  (forall e, In e (inst_eqs (Spec.base_transform.tf_src
                               (Spec.sd_counit.sdo_trans o))) ->
     exists s, has_sort obj_test
                 (tfc_src_decls java_tys (Spec.sd_counit.sdo_trans o)) [] []
                 (ieq_lhs e) s
            /\ has_sort obj_test
                 (tfc_src_decls java_tys (Spec.sd_counit.sdo_trans o)) [] []
                 (ieq_rhs e) s) /\
  (forall g en, maps_to (inst_gens (Spec.base_transform.tf_src
                                      (Spec.sd_counit.sdo_trans o))) g en ->
     exists w, Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                 (Spec.sd_counit.sdo_trans o) g = Some w
       /\ has_sort obj_test
             (tsh_decls java_tys (Spec.sd_counit.sdo_trans o)) [] [] w (s_en en)) /\
  (forall k ty, maps_to (inst_sks (Spec.base_transform.tf_src
                                     (Spec.sd_counit.sdo_trans o))) k ty ->
     exists w, Spec.base_transform.tf_sk_img (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                 (Spec.sd_counit.sdo_trans o) k = Some w
       /\ has_sort obj_test
             (tsh_decls java_tys (Spec.sd_counit.sdo_trans o)) [] [] w (s_ty ty)).

Lemma sdvc_gap_of_core : sdvc_core -> Proofs.sd_valid_gaps.sdv_gap_counit_sorts.
Proof.
  intros Hc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
    H1 H2 H3 H4 H5 H6 H7.
  destruct (Hc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
    H1 H2 H3 H4 H5 H6 H7) as (Hs & He & Hg & Hk).
  intros e Hin l r Himg.
  exact (sdvc_reduce java_tys obj_test Vd Tyd En2d Symd Fk2d Att2d
           (delta_row_eq_dec En1d) (talg_gen_eq_dec Att2d Skd) Gend Skd
           (Spec.sd_counit.sdo_trans o) Hs He Hg Hk e Hin l r Himg).
Qed.

(* ------------------------------------------------------------------ *)
(* Part 3b: translation along M keeps has_sort, for                   *)
(* instance terms (generators, labelled nulls, external values).       *)
(* ------------------------------------------------------------------ *)

(* has_sort inversions, any declarations, any contexts. *)
Section SdvcInv.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att Gen Sk Cls.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  Lemma sdvi_var : forall ct ce x s,
    has_sort obj_test D ct ce (t_var x : tm) s ->
    (exists ty, s = s_ty ty /\ maps_to ct x ty)
    \/ (exists en, s = s_en en /\ maps_to ce x en).
  Proof. intros ct ce x s H. inversion H; subst; eauto. Qed.

  Lemma sdvi_sym : forall ct ce f args s,
    has_sort obj_test D ct ce (t_sym f args : tm) s ->
    exists dom cod, s = s_ty cod /\ maps_to (sig_syms (td_sig D)) f (dom, cod)
      /\ Forall2 (fun u d => has_sort obj_test D ct ce u (s_ty d)) args dom
      /\ sort_declared D (s_ty cod).
  Proof. intros ct ce f args s H. inversion H; subst. eauto 7. Qed.

  Lemma sdvi_att : forall ct ce a arg s,
    has_sort obj_test D ct ce (t_att a arg : tm) s ->
    exists en ty, s = s_ty ty /\ maps_to (td_atts D) a (en, ty)
      /\ has_sort obj_test D ct ce arg (s_en en) /\ sort_declared D (s_ty ty).
  Proof. intros ct ce a arg s H. inversion H; subst. eauto 7. Qed.

  Lemma sdvi_fk : forall ct ce k arg s,
    has_sort obj_test D ct ce (t_fk k arg : tm) s ->
    exists en1 en2, s = s_en en2 /\ maps_to (td_fks D) k (en1, en2)
      /\ has_sort obj_test D ct ce arg (s_en en1) /\ sort_declared D (s_en en2).
  Proof. intros ct ce k arg s H. inversion H; subst. eauto 7. Qed.

  Lemma sdvi_gen : forall ct ce g s,
    has_sort obj_test D ct ce (t_gen g : tm) s ->
    exists en, s = s_en en /\ maps_to (td_gens D) g en /\ sort_declared D (s_en en).
  Proof. intros ct ce g s H. inversion H; subst. eauto. Qed.

  Lemma sdvi_sk : forall ct ce k s,
    has_sort obj_test D ct ce (t_sk k : tm) s ->
    exists ty, s = s_ty ty /\ maps_to (td_sks D) k ty /\ sort_declared D (s_ty ty).
  Proof. intros ct ce k s H. inversion H; subst. eauto. Qed.

  Lemma sdvi_obj : forall ct ce o ty s,
    has_sort obj_test D ct ce (t_obj o ty : tm) s ->
    s = s_ty ty /\ (exists c, maps_to (td_java_tys D) ty c /\ obj_test c o = obj_ok)
    /\ sort_declared D (s_ty ty).
  Proof. intros ct ce o ty s H. inversion H; subst. eauto. Qed.
End SdvcInv.

Section SdvcTr.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context (Vd : forall x y : V, {x = y} + {x <> y}).
  Context (En1d : forall x y : En1, {x = y} + {x <> y}).
  Context (Fk1d : forall x y : Fk1, {x = y} + {x <> y}).
  Context (Att1d : forall x y : Att1, {x = y} + {x <> y}).
  Context (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
          (fk_var : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Hypothesis Hwf : Spec.base_mapping_check.map_wf java_tys obj_test fk_var M.

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).

  Variable D1 : term_decls Ty En1 Sym Fk1 Att1 Gen Sk Cls.
  Variable D2 : term_decls Ty En2 Sym Fk2 Att2 Gen Sk Cls.
  Hypothesis H1sig : td_sig D1 = td_sig D2.
  Hypothesis H1java : td_java_tys D1 = td_java_tys D2.
  Hypothesis H1atts : td_atts D1 = sch_atts (map_src M).
  Hypothesis H1fks : td_fks D1 = sch_fks (map_src M).
  Hypothesis H2sig : td_sig D2 = ts_sig (sch_ts (map_dst M)).
  Hypothesis H2java : td_java_tys D2 = java_tys.
  Hypothesis H2ens : td_ens D2 = sch_ens (map_dst M).
  Hypothesis H2atts : td_atts D2 = sch_atts (map_dst M).
  Hypothesis H2fks : td_fks D2 = sch_fks (map_dst M).
  Hypothesis Hgen : forall g en, maps_to (td_gens D1) g en ->
    exists en2, map_en_img En1d M en = Some en2 /\ maps_to (td_gens D2) g en2.
  Hypothesis Hsk : forall s ty, maps_to (td_sks D1) s ty -> maps_to (td_sks D2) s ty.

  Local Abbreviation DS := (Spec.base_mapping_check.dst_decls java_tys M).

  Lemma sdvt_decl (s : sort Ty En2) :
    sort_declared DS s -> sort_declared D2 s.
  Proof.
    destruct s as [ty|en]; cbn; intro H.
    - rewrite H2sig. exact H.
    - rewrite H2ens. exact H.
  Qed.

  (* Substitution of a D2-term of entity e for the one variable of a
     schema term of the target. *)
  Lemma sdvt_subst (x : V) (e : En2) (r : tm2) :
    has_sort obj_test D2 [] [] r (s_en e) ->
    forall (u : stm2) s,
      has_sort obj_test DS [] [(x, e)] u s ->
      has_sort obj_test D2 [] [] (term_subst1 Vd x r (sch_term_lift u)) s.
  Proof.
    intro Hr.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
      (fun u => forall s, has_sort obj_test DS [] [(x, e)] u s ->
         has_sort obj_test D2 [] [] (term_subst1 Vd x r (sch_term_lift u)) s)
      _ _ _ _ _ _ _).
    - intros y s H. destruct (sdvi_var _ _ _ _ _ _ H) as [(ty & _ & Hm)|(en & -> & Hm)].
      + apply Proofs.base_term_type.maps_to_in in Hm. destruct Hm.
      + apply Proofs.base_term_type.maps_to_in in Hm.
        destruct Hm as [E|[]]. injection E as -> ->. cbn.
        destruct (Vd y y) as [_|C]; [exact Hr|exfalso; apply C; reflexivity].
    - intros f args IH s H.
      destruct (sdvi_sym _ _ _ _ _ _ _ H) as (dom & cod & -> & Hf & Ha & Hd).
      cbn [sch_term_lift term_subst1].
      rewrite map_map.
      apply hs_sym with (dom := dom).
      + rewrite H2sig. exact Hf.
      + clear H Hf Hd. induction Ha as [|a d l dl Ha Hl IHl]; [constructor|].
        inversion IH as [|? ? IHa IHt]; subst. cbn [map].
        constructor; [exact (IHa _ Ha)|exact (IHl IHt)].
      + apply sdvt_decl. exact Hd.
    - intros a arg IH s H.
      destruct (sdvi_att _ _ _ _ _ _ _ H) as (en & ty & -> & Hf & Ha & Hd).
      cbn [sch_term_lift term_subst1].
      apply hs_att with (en := en).
      + rewrite H2atts. exact Hf.
      + exact (IH _ Ha).
      + apply sdvt_decl. exact Hd.
    - intros k arg IH s H.
      destruct (sdvi_fk _ _ _ _ _ _ _ H) as (en1 & en2 & -> & Hf & Ha & Hd).
      cbn [sch_term_lift term_subst1].
      apply hs_fk with (en1 := en1).
      + rewrite H2fks. exact Hf.
      + exact (IH _ Ha).
      + apply sdvt_decl. exact Hd.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty s H.
      destruct (sdvi_obj _ _ _ _ _ _ _ H) as (-> & (c & Hc & Ho) & Hd). cbn.
      apply hs_obj with (c := c).
      + rewrite H2java. exact Hc.
      + exact Ho.
      + apply sdvt_decl. exact Hd.
  Qed.

  Lemma sdvt_path (x : V) (r : tm2) : forall (p : list Fk2) (a : stm2),
    term_subst1 Vd x r (sch_term_lift (Spec.base_mapping_check.fk_path_term p a))
    = apply_path p (term_subst1 Vd x r (sch_term_lift a)).
  Proof.
    induction p as [|k p IH]; intros a; [reflexivity|].
    cbn [Spec.base_mapping_check.fk_path_term]. rewrite IH. reflexivity.
  Qed.

  (* The translation of an argument list (the inline fix). *)
  Fixpoint sdvt_trl (l : list tm1) : sum (list tm2) (trans_error Fk1 Att1) :=
    match l with
    | [] => inl []
    | x :: l' =>
        match map_trans_term Vd Fk1d Att1d M x with
        | tr_err e => inr e
        | tr_ok r =>
            match sdvt_trl l' with
            | inr e => inr e
            | inl rs => inl (r :: rs)
            end
        end
    end.

  Lemma sdvt_tr_sym : forall f args,
    map_trans_term Vd Fk1d Att1d M (t_sym f args) =
    match sdvt_trl args with inr e => tr_err e | inl rs => tr_ok (t_sym f rs) end.
  Proof.
    intros f args. cbn [map_trans_term].
    assert (E : forall l : list tm1,
      (fix trans_args (l0 : list tm1) {struct l0}
         : sum (list tm2) (trans_error Fk1 Att1) :=
         match l0 with
         | [] => inl []
         | x :: l' =>
             match map_trans_term Vd Fk1d Att1d M x with
             | tr_err e => inr e
             | tr_ok r =>
                 match trans_args l' with
                 | inr e => inr e
                 | inl rs => inl (r :: rs)
                 end
             end
         end) l = sdvt_trl l).
    { induction l as [|x l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. }
    rewrite E. reflexivity.
  Qed.

  Definition sdvt_img (s : sort Ty En1) (t' : tm2) : Prop :=
    match s with
    | s_ty ty => has_sort obj_test D2 [] [] t' (s_ty ty)
    | s_en e => exists e2, map_en_img En1d M e = Some e2
                           /\ has_sort obj_test D2 [] [] t' (s_en e2)
    end.

  Lemma sdvt_decl_ty ty : sort_declared D1 (s_ty ty) -> sort_declared D2 (s_ty ty).
  Proof. cbn. rewrite H1sig. exact (fun h => h). Qed.

  Lemma sdvt_en_decl e e2 : map_en_img En1d M e = Some e2 -> sort_declared D2 (s_en e2).
  Proof.
    intro He. cbn. rewrite H2ens.
    destruct Hwf as (_ & _ & _ & W4 & _).
    apply (W4 e e2). apply (Proofs.base_term_type.maps_to_in _ e e2).
    exact (Proofs.base_term_type.lk_some En1d _ _ _ He).
  Qed.

  Lemma sdvt_trans : forall (t : tm1) s,
    has_sort obj_test D1 [] [] t s ->
    forall t', map_trans_term Vd Fk1d Att1d M t = tr_ok t' -> sdvt_img s t'.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
      (fun t => forall s, has_sort obj_test D1 [] [] t s ->
         forall t', map_trans_term Vd Fk1d Att1d M t = tr_ok t' -> sdvt_img s t')
      _ _ _ _ _ _ _).
    - intros y s H. destruct (sdvi_var _ _ _ _ _ _ H) as [(ty & _ & Hm)|(en & _ & Hm)];
        apply Proofs.base_term_type.maps_to_in in Hm; destruct Hm.
    - intros f args IH s H t' Ht.
      destruct (sdvi_sym _ _ _ _ _ _ _ H) as (dom & cod & -> & Hf & Ha & Hd).
      rewrite sdvt_tr_sym in Ht.
      destruct (sdvt_trl args) as [rs|e] eqn:Er; [|discriminate Ht].
      injection Ht as <-. cbn [sdvt_img].
      apply hs_sym with (dom := dom).
      + rewrite <- H1sig. exact Hf.
      + clear H Hf Hd. revert rs Er.
        induction Ha as [|a d l dl Ha Hl IHl]; intros rs Er.
        * cbn in Er. injection Er as <-. constructor.
        * inversion IH as [|? ? IHa IHt]; subst. cbn [sdvt_trl] in Er.
          destruct (map_trans_term Vd Fk1d Att1d M a) as [ra|e] eqn:Ea;
            [|discriminate Er].
          destruct (sdvt_trl l) as [rs'|e] eqn:El; [|discriminate Er].
          injection Er as <-. constructor.
          -- exact (IHa _ Ha _ eq_refl).
          -- exact (IHl IHt rs' eq_refl).
      + apply sdvt_decl_ty. exact Hd.
    - intros a arg IH s H t' Ht.
      destruct (sdvi_att _ _ _ _ _ _ _ H) as (en & ty & -> & H4 & H6 & Hd).
      cbn [map_trans_term] in Ht.
      destruct (map_trans_term Vd Fk1d Att1d M arg) as [r|e] eqn:Ea; [|discriminate Ht].
      destruct (map_att_img Att1d M a) as [img|] eqn:Ei; [|discriminate Ht].
      injection Ht as <-.
      destruct (IH _ H6 r eq_refl) as (e2 & He2 & Hr).
      destruct Hwf as (_ & _ & _ & _ & _ & W6 & _).
      destruct (W6 a img (Proofs.base_term_type.maps_to_in _ _ _
                  (Proofs.base_term_type.lk_some Att1d _ _ _ Ei)))
        as (en' & ty' & Ha & Hen & Hs).
      rewrite H1atts in H4.
      pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ H4 Ha) as E.
      injection E as <- <-.
      pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ Hen
                    (Proofs.base_term_type.lk_some En1d _ _ _ He2)) as E2.
      cbn [sdvt_img].
      unfold Spec.base_mapping_check.att_img_has_sort in Hs.
      rewrite E2 in Hs.
      exact (sdvt_subst (ai_var img) e2 r Hr _ _ Hs).
    - intros k arg IH s H t' Ht.
      destruct (sdvi_fk _ _ _ _ _ _ _ H) as (en1 & en2 & -> & H4 & H6 & Hd).
      cbn [map_trans_term] in Ht.
      destruct (map_trans_term Vd Fk1d Att1d M arg) as [r|e] eqn:Ea; [|discriminate Ht].
      destruct (map_fk_img Fk1d M k) as [[st p]|] eqn:Ei; [|discriminate Ht].
      injection Ht as <-.
      destruct (IH _ H6 r eq_refl) as (e1 & He1 & Hr).
      destruct Hwf as (_ & _ & _ & _ & W5 & _).
      destruct (W5 k st p (Proofs.base_term_type.maps_to_in _ _ _
                  (Proofs.base_term_type.lk_some Fk1d _ _ _ Ei)))
        as (s1 & t1 & t2 & Hk & Hs1 & Ht1 & Hs).
      rewrite H1fks in H4.
      pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ H4 Hk) as E.
      injection E as <- <-.
      pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ Hs1
                    (Proofs.base_term_type.lk_some En1d _ _ _ He1)) as E2.
      subst st.
      cbn [sdvt_img]. exists t2. split.
      + exact (Proofs.base_term_type.maps_to_lookup En1d _ _ _ Ht1).
      + unfold Spec.base_mapping_check.fk_img_has_sort in Hs.
        pose proof (sdvt_subst fk_var e1 r Hr _ _ Hs) as Hs'.
        rewrite sdvt_path in Hs'. cbn in Hs'.
        destruct (Vd fk_var fk_var) as [_|C]; [exact Hs'|exfalso; apply C; reflexivity].
    - intros g s H t' Ht.
      destruct (sdvi_gen _ _ _ _ _ _ H) as (en & -> & H2 & _).
      cbn in Ht. injection Ht as <-.
      destruct (Hgen g en H2) as (e2 & He2 & Hm).
      cbn [sdvt_img]. exists e2. split; [exact He2|].
      apply hs_gen; [exact Hm|exact (sdvt_en_decl _ _ He2)].
    - intros k s H t' Ht.
      destruct (sdvi_sk _ _ _ _ _ _ H) as (ty & -> & H2 & Hd).
      cbn in Ht. injection Ht as <-.
      cbn [sdvt_img]. apply hs_sk; [exact (Hsk _ _ H2)|exact (sdvt_decl_ty _ Hd)].
    - intros o ty s H t' Ht.
      destruct (sdvi_obj _ _ _ _ _ _ _ H) as (-> & (c & Hc & Ho) & Hd).
      cbn in Ht. injection Ht as <-.
      cbn [sdvt_img]. apply hs_obj with (c := c).
      + rewrite <- H1java. exact Hc.
      + exact Ho.
      + exact (sdvt_decl_ty _ Hd).
  Qed.

End SdvcTr.

(* ------------------------------------------------------------------ *)
(* Part 3a, OPEN: the equations of delta_M(J)'s presentation are well  *)
(* sorted over its own declarations. Stated as a Prop; NOT proved.     *)
(* ------------------------------------------------------------------ *)

Definition sdvc_delta_eqs_sorted : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dvJ : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    (* M is a schema mapping S -> T *)
    Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
    (* M respects S's equations *)
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* JP is an instance presentation on T *)
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    (* J's decider and Sigma's decider answer rightly *)
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    Spec.sd_valid.sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec d ->
    (* the counit finishes *)
    Spec.sd_counit.sd_counit_pres V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dvJ dJ fuelJ dv d fuel M JP
    = Spec.sd_counit.sdr_ok o ->
  forall e, In e (inst_eqs (Spec.delta_inst.dlo_pres (Spec.sd_counit.sdo_delta o))) ->
    exists s,
      has_sort obj_test
        (Spec.base_instance_check.ic_decls java_tys
           (Spec.delta_inst.dlo_pres (Spec.sd_counit.sdo_delta o))) [] []
        (ieq_lhs e) s
      /\ has_sort obj_test
        (Spec.base_instance_check.ic_decls java_tys
           (Spec.delta_inst.dlo_pres (Spec.sd_counit.sdo_delta o))) [] []
        (ieq_rhs e) s.

(* Generators keep their keys along a Forall2 that renames entities. *)
Lemma sdvc_f2_maps {G E1 E2 : Type} (Gd : forall x y : G, {x = y} + {x <> y})
  (f : E1 -> option E2) (l : list (G * E1)) (l' : list (G * E2)) :
  Forall2 (fun p p' => fst p' = fst p /\ f (snd p) = Some (snd p')) l l' ->
  forall g en, maps_to l g en -> exists en2, f en = Some en2 /\ maps_to l' g en2.
Proof.
  intros HF g en Hm. apply (Proofs.base_term_type.maps_to_lookup Gd) in Hm.
  revert Hm.
  induction HF as [|[a b] [a' b'] l l' [Fa Fb] _ IH]; cbn in *; intros Hm;
    [discriminate Hm|].
  subst a'.
  destruct (Gd g a) as [->|n].
  - injection Hm as <-. exists b'. split; [exact Fb|].
    apply (Proofs.base_term_type.lk_some Gd). cbn.
    destruct (Gd a a) as [_|C]; [reflexivity|exfalso; apply C; reflexivity].
  - destruct (IH Hm) as (e2 & He & Hm'). exists e2. split; [exact He|].
    apply (Proofs.base_term_type.lk_some Gd). cbn.
    destruct (Gd g a) as [C|_]; [contradiction|].
    exact (Proofs.base_term_type.maps_to_lookup Gd _ _ _ Hm').
Qed.

(* The schema of delta's presentation is M's source. *)
Lemma sdvc_delta_sch {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M J A
  (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) :
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M J A
  = Spec.delta_inst.dl_ok out ->
  inst_sch (Spec.delta_inst.dlo_pres out) = map_src M.
Proof.
  intro H. unfold delta_inst in H.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [rows [Er H1]].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e1 [E1 H3]].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e2 [E2 H4]].
  cbv beta zeta in H4. injection H4 as <-. reflexivity.
Qed.

(* sdvc_core from 3a, the sibling's sdvcc_core and the translation lemma. *)
Lemma sdvc_core_of_delta : sdvc_delta_eqs_sorted -> sdvc_core.
Proof.
  intros H3a V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
    H1 H2 H3 H4 H5 H6 H7.
  pose proof (H3a V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
    H1 H2 H3 H4 H5 H6 H7) as HD3.
  destruct (Proofs.sd_valid_counit_shape.sdvcc_core
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
              H1 H3 H4 H5 H7)
    as (Hdst & Hsch & Hag & Hak & Hgk & Hgs & Hsk & Hss & Hgr & Hsr).
  pose proof H1 as Hmok. destruct Hmok as (_ & _ & Hts & Hwf).
  split.
  { rewrite Hdst, Hsch, H3. reflexivity. }
  split.
  { (* equation sorts *)
    unfold sd_counit_pres in H7.
    destruct (saturate_inst_guarded En2d Fk2d Gend dvJ dJ fuelJ JP)
      as [fk|[JT|w]] eqn:Hgd; try discriminate H7.
    cbv beta iota zeta in H7.
    destruct (talg_of Vd Tyd En2d Symd Fk2d Att2d Gend Skd Objd (inst_sch JP)
                (inst_collage JP) JT) as [JA|w] eqn:HJA; [|discriminate H7].
    destruct (Proofs.sd_counit.sd_counit_inv H7)
      as (HD & Hs & HFg & HFk & Hsrc & Hdst').
    destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hs)
      as [Hsp _].
    destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
                _ _ _ _ _ _ _ _ _ _ _ _ Vd En1d Fk1d Att1d M
                (dlo_pres (sdo_delta o)) (sgt_out_pres (sdo_sigma o))) Hsp)
      as (Hsch' & Hsks & HGen & Heqs).
    assert (EsD : inst_sch (dlo_pres (sdo_delta o)) = map_src M) by (eapply sdvc_delta_sch; exact HD).
    intros e He. rewrite Hsrc in He.
    destruct (Proofs.sd_counit.F2_in_r _ _ _ _ _ Heqs e He) as [q [Hq [Tl Tr]]].
    destruct (HD3 q Hq) as [s [Hl Hr]].
    assert (Hgen : forall g en,
      maps_to (td_gens (ic_decls java_tys (dlo_pres (sdo_delta o)))) g en ->
      exists en2, map_en_img En1d M en = Some en2 /\
        maps_to (td_gens (tfc_src_decls java_tys (sdo_trans o))) g en2).
    { intros g en Hm. cbn in Hm |- *. rewrite Hsrc.
      exact (sdvc_f2_maps (delta_row_eq_dec En1d) _ _ _ HGen g en Hm). }
    assert (Hsk' : forall k ty,
      maps_to (td_sks (ic_decls java_tys (dlo_pres (sdo_delta o)))) k ty ->
      maps_to (td_sks (tfc_src_decls java_tys (sdo_trans o))) k ty).
    { intros k ty Hm. cbn in Hm |- *. rewrite Hsrc, Hsks. exact Hm. }
    assert (EP : inst_sch (tf_src (sdo_trans o)) = map_dst M) by exact Hsch.
    pose proof (sdvt_trans Vd En1d Fk1d Att1d java_tys obj_test fk_var M Hwf
      (ic_decls java_tys (dlo_pres (sdo_delta o)))
      (tfc_src_decls java_tys (sdo_trans o))
      ltac:(cbn; rewrite EsD, EP, Hts; reflexivity)
      eq_refl
      ltac:(cbn; rewrite EsD; reflexivity)
      ltac:(cbn; rewrite EsD; reflexivity)
      ltac:(cbn; rewrite EP; reflexivity)
      eq_refl
      ltac:(cbn; rewrite EP; reflexivity)
      ltac:(cbn; rewrite EP; reflexivity)
      ltac:(cbn; rewrite EP; reflexivity)
      Hgen Hsk') as Htr.
    pose proof (Htr _ _ Hl _ Tl) as Il.
    pose proof (Htr _ _ Hr _ Tr) as Ir.
    destruct s as [ty|en]; cbn [sdvt_img] in Il, Ir.
    - exists (s_ty ty). split; assumption.
    - destruct Il as (e2 & He2 & Il). destruct Ir as (e3 & He3 & Ir).
      rewrite He2 in He3. injection He3 as <-.
      exists (s_en e2). split; assumption. }
  split.
  { intros g en Hm.
    destruct (Hgr g en (Proofs.base_term_type.maps_to_in _ _ _ Hm)) as [w0 Hw0].
    destruct (Proofs.base_term_type.has_key_lookup (delta_row_eq_dec En1d)
                _ _ (ex_intro _ w0 Hw0)) as [w Ew].
    exists w. split; [exact Ew|].
    pose proof (Hgs g w en (Proofs.base_term_type.maps_to_in _ _ _
                  (Proofs.base_term_type.lk_some _ _ _ _ Ew)) Hm) as H.
    unfold tsh_decls. rewrite Hdst. exact H. }
  { intros k ty Hm.
    destruct (Hsr k ty (Proofs.base_term_type.maps_to_in _ _ _ Hm)) as [w0 Hw0].
    destruct (Proofs.base_term_type.has_key_lookup (talg_gen_eq_dec Att2d Skd)
                _ _ (ex_intro _ w0 Hw0)) as [w Ew].
    exists w. split; [exact Ew|].
    pose proof (Hss k w ty (Proofs.base_term_type.maps_to_in _ _ _
                  (Proofs.base_term_type.lk_some _ _ _ _ Ew)) Hm) as H.
    unfold tsh_decls. rewrite Hdst. exact H. }
Qed.

Print Assumptions sdvc_gap_of_core.
Print Assumptions sdvc_core_of_delta.
