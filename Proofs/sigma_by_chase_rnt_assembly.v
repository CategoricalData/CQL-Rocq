(* Assembly of Part E of the sub-step sbc2_rules_of_no_triggers
   (piece sigma-by-chase): the pieces of
   Proofs/sigma_by_chase_rnt_iface.v give
   Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_typed_goal, and
   with rnt_main_of_typed the sub-step itself.
   Here: the syntax lemmas (lift and substitution commute; the image
   path of a foreign key as a substitution into the mapping check's path
   term; the literals of a substituted, lifted term), then the case
   split of rnt_rule_cases. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_query Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2
  Proofs.sigma_by_chase_rnt_iface.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_translate Spec.base_mapping_check
  Spec.base_schema_check Proofs.base_term Proofs.base_schema_check
  Proofs.sigma_by_chase_sub_rules_of_no_triggers.
Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* ------------------------------------------------------------------ *)
(* Syntax.                                                             *)
(* ------------------------------------------------------------------ *)

Section Syntax.
  Context {V Ty Sym Fk Att Obj : Type} (V_eq_dec : EqDec V).

  (* Lifting a schema term commutes with substitution. *)
  Lemma rnta_lift_subst {Gen Sk : Type} (v : V) (w : sch_term V Ty Sym Fk Att Obj) :
    forall u : sch_term V Ty Sym Fk Att Obj,
    Spec.base_translate.sch_term_lift (Gen := Gen) (Sk := Sk)
      (Spec.base_translate.term_subst1 V_eq_dec v w u)
    = Spec.base_translate.term_subst1 V_eq_dec v
        (Spec.base_translate.sch_term_lift w) (Spec.base_translate.sch_term_lift u).
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att
              Empty_set Empty_set Obj _ _ _ _ _ _ _ _).
    - intros y. cbn. destruct (V_eq_dec v y); reflexivity.
    - intros f args IH. cbn [Spec.base_translate.term_subst1
        Spec.base_translate.sch_term_lift].
      f_equal. rewrite !map_map. apply map_ext_in. intros a Ha.
      rewrite Forall_forall in IH. exact (IH a Ha).
    - intros a u IH. cbn [Spec.base_translate.term_subst1
        Spec.base_translate.sch_term_lift]. rewrite IH. reflexivity.
    - intros k u IH. cbn [Spec.base_translate.term_subst1
        Spec.base_translate.sch_term_lift]. rewrite IH. reflexivity.
    - intros [].
    - intros [].
    - intros o ty. reflexivity.
  Qed.

  (* Substitution goes inside a path. *)
  Lemma rnta_subst_path {Gen Sk : Type} (v : V)
      (w : term V Ty Sym Fk Att Gen Sk Obj) (q : list Fk) :
    forall u,
    Spec.base_translate.term_subst1 V_eq_dec v w (Spec.base_translate.apply_path q u)
    = Spec.base_translate.apply_path q (Spec.base_translate.term_subst1 V_eq_dec v w u).
  Proof.
    unfold Spec.base_translate.apply_path.
    induction q as [|k q IH]; intros u; [reflexivity|].
    cbn [fold_left]. rewrite IH. reflexivity.
  Qed.

  (* Substitution keeps the literals of a term. *)
  Lemma rnta_objs_subst {Gen Sk : Type} (v : V) (w : term V Ty Sym Fk Att Gen Sk Obj) :
    forall t p, In p (term_objs t) ->
    In p (term_objs (Spec.base_translate.term_subst1 V_eq_dec v w t)).
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att
              Gen Sk Obj _ _ _ _ _ _ _ _).
    - intros y p H. destruct H.
    - intros f args IH p H. cbn [Spec.base_translate.term_subst1 term_objs] in *.
      apply in_flat_map in H. destruct H as (a & Ha & Hp).
      apply in_flat_map. exists (Spec.base_translate.term_subst1 V_eq_dec v w a).
      split; [apply in_map; exact Ha|].
      rewrite Forall_forall in IH. exact (IH a Ha p Hp).
    - intros a u IH p H. exact (IH p H).
    - intros k u IH p H. exact (IH p H).
    - intros g p H. exact H.
    - intros s p H. exact H.
    - intros o ty p H. exact H.
  Qed.
End Syntax.

Section Lift.
  Context {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Gen Sk Obj : Type}.

  (* Renaming keeps the literals. *)
  Lemma rnta_objs_map :
    forall t : term V Ty Sym Fk2 Att2 Gen Sk Obj,
    term_objs (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) t)
    = term_objs t.
  Proof.
    unfold sbc_lift_dst.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2
              Gen Sk Obj _ _ _ _ _ _ _ _).
    - intros y. reflexivity.
    - intros f args IH. cbn [sbc_term_map term_objs].
      induction IH as [|a l Ha Hl IHl]; [reflexivity|].
      cbn [map flat_map]. rewrite Ha, IHl. reflexivity.
    - intros a u IH. exact IH.
    - intros k u IH. exact IH.
    - intros g. reflexivity.
    - intros s. reflexivity.
    - intros o ty. reflexivity.
  Qed.

  (* The mapping check's path term, lifted: the image path. *)
  Lemma rnta_lift_fpt (p : list Fk2) :
    forall arg : sch_term V Ty Sym Fk2 Att2 Obj,
    sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1)
      (Spec.base_mapping_check.fk_path_term p arg)
    = Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) p)
        (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) arg).
  Proof.
    unfold Spec.base_translate.apply_path.
    induction p as [|k p IH]; intros arg; [reflexivity|].
    cbn [Spec.base_mapping_check.fk_path_term map fold_left].
    rewrite IH. reflexivity.
  Qed.

  Lemma rnta_objs_fpt (p : list Fk2) :
    forall arg : sch_term V Ty Sym Fk2 Att2 Obj,
    term_objs (Spec.base_mapping_check.fk_path_term p arg) = term_objs arg.
  Proof.
    induction p as [|k p IH]; intros arg; [reflexivity|].
    cbn [Spec.base_mapping_check.fk_path_term]. rewrite IH. reflexivity.
  Qed.
End Lift.

(* The right side of a foreign-key rule as a substitution. *)
Lemma rnta_path_subst {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj : Type}
    (V_eq_dec : EqDec V) (x : V)
    (w : sch_term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    (path : list Fk2) :
  Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path) w
  = Spec.base_translate.term_subst1 V_eq_dec x w
      (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1)
         (Spec.base_mapping_check.fk_path_term (Ty := Ty) (Sym := Sym)
            (Att2 := Att2) (Obj := Obj) path (t_var x))).
Proof.
  rewrite rnta_lift_fpt, rnta_subst_path. cbn.
  destruct (V_eq_dec x x) as [_|Hn]; [reflexivity|contradiction].
Qed.

(* ------------------------------------------------------------------ *)
(* The assembly.                                                       *)
(* ------------------------------------------------------------------ *)

Theorem rnt_assembly :
  rnt_map_att -> rnt_map_fk -> rnt_C_sorts -> rnt_lit_sort ->
  rnt_lift_sort -> rnt_subst_sort ->
  Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_typed_goal.
Proof.
  intros HMA HMF HCS HLIT HLS HSS.
  unfold Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_typed_goal.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t.
  cbv zeta. intros Hpre e0 s l r He0 Hs Hlr.
  destruct Hpre as (Hhyps & HC & Heds & Hshape & Hsat & _ & Hdecl).
  destruct Hhyps as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmap & _).
  destruct Hshape as (HQC & _).
  destruct Hsat as (Hsch & _).
  pose proof (proj1 (Proofs.base_schema_check.sch_check_correct_proof
                       _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsch) as Hwf.
  rewrite HQC in Hwf. destruct Hwf as (_ & HKF & HKA & _).
  pose proof (HCS V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec G_eq_dec S_eq_dec Obj_eq_dec M C (chi_pres J)) as HC1.
  cbv zeta in HC1. specialize (HC1 HC HQC HKF HKA). clear HCS.
  pose proof (HLS V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec Obj_eq_dec M C (chi_pres J)) as HL1.
  cbv zeta in HL1. clear HLS.
  assert (Hx : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
            (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
            (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec
            (sbc_sum_eq_dec En1_eq_dec En2_eq_dec)
            (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J)))
            [(x, inr (inl s))] (t_var x) = Some (inr (inl s))).
  { unfold Spec.base_decide_sound.sort_of. cbn.
    destruct (V_eq_dec x x) as [_|Hn]; [reflexivity|contradiction]. }
  destruct (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_rule_cases
              V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec x M eds0 e0 s l r
              Heds He0 Hs Hlr)
    as [(k & b & st & path & Hk & Hki & -> & ->)|(a & ty & i & Ha & Hai & -> & ->)].
  - (* foreign key *)
    destruct (HMF V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test x
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M k s b st path
                Hmap Hk Hki) as (Hst & Hs_in & e2 & Hb & Hb_in & Hpath).
    pose proof (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_dedup_by_sub
                  _ _ _ Hk) as Hk'.
    assert (Hw : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
              (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
              (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec
              (sbc_sum_eq_dec En1_eq_dec En2_eq_dec)
              (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J)))
              [(x, inr (inl s))] (t_fk (sbcf_link s) (t_var x))
            = Some (inr (inr st))).
    { destruct (HC1 [(x, inr (inl s))] (t_var x)) as (_ & HLk & _).
      exact (HLk s st Hs_in Hst Hx). }
    exists (inr (inr e2)). split.
    + cbn [Spec.base_translate.sch_term_lift].
      destruct (HC1 [(x, inr (inl s))] (t_fk (sbcf_src k) (t_var x)))
        as (_ & HLk & _).
      apply (HLk b e2 Hb_in Hb).
      destruct (HC1 [(x, inr (inl s))] (t_var x)) as (HSr & _ & _).
      exact (HSr k s b Hk' Hx).
    + rewrite (rnta_path_subst V_eq_dec x).
      rewrite rnta_lift_subst. cbn [Spec.base_translate.sch_term_lift].
      unfold Spec.base_decide_sound.sort_of in *.
      rewrite (HSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hw).
      apply (HL1 x st _ (s_en e2) HC HQC HKF HKA Hpath).
      * cbn. destruct (V_eq_dec x x) as [_|Hn]; [reflexivity|contradiction].
      * intros o0 ty0 Hin. rewrite rnta_objs_fpt in Hin. destruct Hin.
  - (* attribute *)
    destruct (HMA V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test x
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M a s ty i
                Hmap Ha Hai) as (Hen & Hs_in & Hty).
    pose proof (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_dedup_by_sub
                  _ _ _ Ha) as Ha'.
    assert (Hw : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
              (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
              (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec
              (sbc_sum_eq_dec En1_eq_dec En2_eq_dec)
              (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J)))
              [(x, inr (inl s))] (t_fk (sbcf_link s) (t_var x))
            = Some (inr (inr (ai_en i)))).
    { destruct (HC1 [(x, inr (inl s))] (t_var x)) as (_ & HLk & _).
      exact (HLk s (ai_en i) Hs_in Hen Hx). }
    exists (inl ty). split.
    + cbn [Spec.base_translate.sch_term_lift].
      destruct (HC1 [(x, inr (inl s))] (t_var x)) as (_ & _ & HAt).
      exact (HAt a s ty Ha' Hx).
    + rewrite rnta_lift_subst. cbn [Spec.base_translate.sch_term_lift].
      unfold Spec.base_decide_sound.sort_of in Hw |- *.
      rewrite (HSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hw).
      apply (HL1 (ai_var i) (ai_en i) (ai_term i) (s_ty ty) HC HQC HKF HKA Hty).
      * cbn. destruct (V_eq_dec (ai_var i) (ai_var i)) as [_|Hn];
          [reflexivity|contradiction].
      * intros o0 ty0 Hin. apply HLIT. apply Hdecl.
        unfold sbc_rule_lits. apply in_flat_map. exists e0.
        split; [exact He0|]. apply in_flat_map. eexists. split; [exact Hlr|].
        cbn [fst snd]. apply in_or_app. right.
        apply rnta_objs_subst. rewrite rnta_objs_map. exact Hin.
Qed.

Print Assumptions rnt_assembly.

Theorem sbc2_rules_of_no_triggers_proof_of :
  rnt_map_att -> rnt_map_fk -> rnt_C_sorts -> rnt_lit_sort ->
  rnt_lift_sort -> rnt_subst_sort ->
  Proofs.sigma_by_chase_iface2.sbc2_rules_of_no_triggers.
Proof.
  intros H1 H2 H3 H4 H5 H6.
  apply Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_main_of_typed.
  exact (rnt_assembly H1 H2 H3 H4 H5 H6).
Qed.

Print Assumptions sbc2_rules_of_no_triggers_proof_of.
