(* Proofs for piece check-sort-to-sort-of. Statements: Spec/check_sort_to_sort_of.v
  . For each proposition <thm>, a closed proof <thm>_proof.
   Helper lemmas (prefix csso_) go above the proofs. No axioms.

   Route: term_type_correct turns the check's answer into has_sort over
   tsh_decls T; csso_complete (induction on the term, inversion of
   has_sort) shows kb_sort on any table meeting csso_tbl_ok gives the
   same sort; csso_tbl_inst shows kb_syms_of (pi_dec_collage P J) meets
   csso_tbl_ok for the instance's declarations when every external value
   of u is in J. The per-head first-entry lookups swc_lk_* and swc_lk_obj
   are reused from Proofs/sort_with_check_agree.v. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.check_sort_to_sort_of.
From CqlCoq Require Import Spec.base_term Spec.base_term_type.
From CqlCoq Require Spec.base_sig Spec.base_typeside Spec.base_schema
  Spec.base_instance Spec.base_instance_check Spec.base_collage
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_transform Spec.base_transform_shape Spec.base_transform_check
  Spec.pi_inst Spec.pi_universal Spec.sort_with_check_agree.
From CqlCoq Require Proofs.base_term Proofs.base_term_type Proofs.base_collage
  Proofs.sort_with_check_agree.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* The other direction of sws_sort. *)
Definition csso_osw {Ty En : Type} (s : sort Ty En) : Ty + En :=
  match s with
  | s_ty ty => inl ty
  | s_en en => inr en
  end.

Lemma csso_osw_sws {Ty En : Type} (s : Ty + En) :
  csso_osw (Spec.sort_with_check_agree.sws_sort s) = s.
Proof. destruct s; reflexivity. Qed.

Lemma csso_sig_lookup {Ty Sym : Type}
    (dec : forall x y : Sym, {x = y} + {x <> y}) (l : list (Sym * (list Ty * Ty))) f d :
  maps_to l f d -> Spec.base_sig.sym_lookup Ty Sym dec f l = Some d.
Proof.
  intro H. apply (Proofs.base_term_type.maps_to_lookup dec) in H. rewrite <- H.
  clear H. induction l as [|[g e] l IH]; simpl; [reflexivity|].
  destruct (dec f g); [reflexivity|exact IH].
Qed.

Section Compl.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation entry := (hd * (list srt * srt))%type.
  Local Abbreviation lk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation heq := (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ks := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma csso_heq_refl (h : hd) : heq h h = true.
  Proof.
    destruct h; simpl;
      repeat match goal with |- context [if ?d then _ else _] => destruct d end;
      congruence.
  Qed.

  Lemma csso_srt_eqb_refl (s : srt) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s = true.
  Proof.
    destruct s as [a|a]; simpl; [destruct (Ty_eq_dec a a)|destruct (En_eq_dec a a)];
      congruence.
  Qed.

  Ltac csso_refl :=
    first [ rewrite csso_srt_eqb_refl
          | match goal with |- context [if ?d ?a ?a then _ else _] =>
              destruct (d a a) as [_|csso_n]; [|congruence] end ].

  Lemma csso_lk_in h e (l : list entry) : In (h, e) l -> exists e', lk h l = Some e'.
  Proof.
    induction l as [|[h' e'] l IH]; simpl; [intros []|].
    intros [E|H].
    - injection E as -> ->. rewrite csso_heq_refl. eexists; reflexivity.
    - destruct (heq h h'); [eexists; reflexivity|exact (IH H)].
  Qed.

  (* What completeness needs of a table against declarations D, with
     objs the external values that must be declared. *)
  Definition csso_tbl_ok (syms : list entry) (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
      (objs : list (Obj * Ty)) : Prop :=
    (forall f dom cod, maps_to (Spec.base_sig.sig_syms (td_sig D)) f (dom, cod) ->
        lk (h_sym f) syms = Some (map inl dom, inl cod))
    /\ (forall a en ty, maps_to (td_atts D) a (en, ty) ->
        lk (h_att a) syms = Some ([inr en], inl ty))
    /\ (forall k en1 en2, maps_to (td_fks D) k (en1, en2) ->
        lk (h_fk k) syms = Some ([inr en1], inr en2))
    /\ (forall g en, maps_to (td_gens D) g en -> lk (h_gen g) syms = Some ([], inr en))
    /\ (forall k ty, maps_to (td_sks D) k ty -> lk (h_sk k) syms = Some ([], inl ty))
    /\ (forall o ty, In (o, ty) objs -> lk (h_obj o ty) syms = Some ([], inl ty)).

  Lemma csso_complete syms D objs :
    csso_tbl_ok syms D objs ->
    forall (t : tm) s, has_sort obj_test D [] [] t s ->
      incl (Spec.base_collage.term_objs t) objs ->
      ks syms [] t = Some (csso_osw s).
  Proof.
    intros (Hsym & Hatt & Hfk & Hgen & Hsk & Hobj) t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, has_sort obj_test D [] [] t s ->
        incl (Spec.base_collage.term_objs t) objs ->
        ks syms [] t = Some (csso_osw s)) _ _ _ _ _ _ _ t); clear t.
    - intros x s H _. inversion H; subst;
        match goal with Hm : maps_to [] _ _ |- _ =>
          destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
    - intros f args IH s H Hi.
      inversion H as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
      rewrite Proofs.sort_with_check_agree.swc_ks_sym, (Hsym f dom cod Hm).
      replace (Proofs.sort_with_check_agree.swc_args_ok _ _ _ _ _ _ _ _ _ _ _ _ _)
        with true; [reflexivity|].
      symmetry. simpl in Hi. clear - IH HF Hi. revert dom HF Hi.
      induction IH as [|a args Ha _ IH']; intros dom HF Hi;
        inversion HF as [|a' d args' dom' Had HF']; subst; [reflexivity|].
      simpl. simpl in Hi.
      rewrite (Ha _ Had (fun p Hp => Hi p (in_or_app _ _ _ (or_introl Hp)))).
      simpl; csso_refl; simpl.
      exact (IH' dom' HF' (fun p Hp => Hi p (in_or_app _ _ _ (or_intror Hp)))).
    - intros a arg IH s H Hi. inversion H; subst. simpl in Hi |- *.
      match goal with
      | Hm : maps_to _ a (?en, ?ty), Ha : has_sort _ _ _ _ arg _ |- _ =>
        rewrite (Hatt a en ty Hm), (IH _ Ha Hi); simpl; csso_refl;
        reflexivity
      end.
    - intros k arg IH s H Hi. inversion H; subst. simpl in Hi |- *.
      match goal with
      | Hm : maps_to _ k (?en1, ?en2), Ha : has_sort _ _ _ _ arg _ |- _ =>
        rewrite (Hfk k en1 en2 Hm), (IH _ Ha Hi); simpl; csso_refl;
        reflexivity
      end.
    - intros g s H _. inversion H; subst. simpl.
      match goal with Hm : maps_to _ g ?en |- _ => rewrite (Hgen g en Hm) end.
      reflexivity.
    - intros k s H _. inversion H; subst. simpl.
      match goal with Hm : maps_to _ k ?ty |- _ => rewrite (Hsk k ty Hm) end.
      reflexivity.
    - intros o ty s H Hi. inversion H; subst. simpl.
      rewrite (Hobj o ty (Hi (o, ty) (or_introl eq_refl))). reflexivity.
  Qed.

End Compl.

Section Inst.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation IP := (Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj).

  Lemma csso_tbl_inst (P : IP) J :
    csso_tbl_ok Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage P J))
      (Spec.base_instance_check.ic_decls java_tys P) J.
  Proof.
    set (C := Spec.pi_inst.pi_dec_collage P J).
    assert (Esig : Spec.base_collage.col_sig C
                   = Spec.base_typeside.ts_sig
                       (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch P)))
      by (subst C; destruct J; reflexivity).
    assert (Eatts : Spec.base_collage.col_atts C
                    = Spec.base_schema.sch_atts (Spec.base_instance.inst_sch P))
      by (subst C; destruct J; reflexivity).
    assert (Efks : Spec.base_collage.col_fks C
                   = Spec.base_schema.sch_fks (Spec.base_instance.inst_sch P))
      by (subst C; destruct J; reflexivity).
    assert (Egens : Spec.base_collage.col_gens C = Spec.base_instance.inst_gens P)
      by (subst C; destruct J; reflexivity).
    assert (Esks : Spec.base_collage.col_sks C = Spec.base_instance.inst_sks P)
      by (subst C; destruct J; reflexivity).
    split; [|split; [|split; [|split; [|split]]]].
    - intros f dom cod Hm.
      unfold Spec.base_instance_check.ic_decls in Hm;
        cbn [td_sig td_atts td_fks td_gens td_sks] in Hm.
      rewrite Proofs.sort_with_check_agree.swc_lk_sym, Esig.
      rewrite (csso_sig_lookup Sym_eq_dec _ f _ Hm). reflexivity.
    - intros a en ty Hm.
      unfold Spec.base_instance_check.ic_decls in Hm;
        cbn [td_sig td_atts td_fks td_gens td_sks] in Hm.
      rewrite Proofs.sort_with_check_agree.swc_lk_att, Eatts.
      rewrite (Proofs.base_term_type.maps_to_lookup Att_eq_dec _ _ _ Hm). reflexivity.
    - intros k en1 en2 Hm.
      unfold Spec.base_instance_check.ic_decls in Hm;
        cbn [td_sig td_atts td_fks td_gens td_sks] in Hm.
      rewrite Proofs.sort_with_check_agree.swc_lk_fk, Efks.
      rewrite (Proofs.base_term_type.maps_to_lookup Fk_eq_dec _ _ _ Hm). reflexivity.
    - intros g en Hm.
      unfold Spec.base_instance_check.ic_decls in Hm;
        cbn [td_sig td_atts td_fks td_gens td_sks] in Hm.
      rewrite Proofs.sort_with_check_agree.swc_lk_gen, Egens.
      rewrite (Proofs.base_term_type.maps_to_lookup Gen_eq_dec _ _ _ Hm). reflexivity.
    - intros k ty Hm.
      unfold Spec.base_instance_check.ic_decls in Hm;
        cbn [td_sig td_atts td_fks td_gens td_sks] in Hm.
      rewrite Proofs.sort_with_check_agree.swc_lk_sk, Esks.
      rewrite (Proofs.base_term_type.maps_to_lookup Sk_eq_dec _ _ _ Hm). reflexivity.
    - intros o ty HJ.
      assert (Hin : In (h_obj o ty, ([], inl ty))
                      (Spec.base_collage.kb_syms_of C)).
      { destruct J as [|j J']; [destruct HJ|].
        apply (Proofs.base_collage.col_to_kb_objs_declared_proof _ _ _ _ _ _ _ _ _ C
                 (Spec.base_collage.Build_col_eq [] (t_obj o ty) (t_obj o ty))).
        - subst C. simpl. apply in_or_app. right.
          apply (in_map (fun p : Obj * Ty =>
                    Spec.base_collage.Build_col_eq [] (t_obj (fst p) (snd p))
                      (t_obj (fst p) (snd p))) _ (o, ty) HJ).
        - simpl. left. reflexivity. }
      destruct (csso_lk_in Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec _ _ _ Hin) as (e & He).
      rewrite He. apply Proofs.sort_with_check_agree.swc_lk_obj in He.
      rewrite (proj1 He). reflexivity.
  Qed.

End Inst.

Definition check_sort_to_sort_of_proof : check_sort_to_sort_of.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec T js us u s Hu H.
  unfold Spec.base_transform_check.tfc_dst_type, Spec.base_transform_shape.tsh_type in H.
  apply (proj1 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _
    obj_test _ [] [] V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen2_eq_dec Sk2_eq_dec u _)) in H.
  set (P := Spec.base_transform.tf_dst T).
  set (J := js ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
              (Spec.base_sig.sig_sorts
                 (Spec.base_collage.col_sig (Spec.base_collage.inst_collage P))) us).
  unfold Spec.base_decide_sound.sort_of, Spec.pi_universal.pu_th_with.
  change (Spec.base_decide_free.kb_syms
            (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage P J)))
    with (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage P J)).
  rewrite <- (csso_osw_sws s).
  apply (csso_complete obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
           Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec _
           (Spec.base_instance_check.ic_decls java_tys P) J).
  - apply csso_tbl_inst.
  - exact H.
  - intros [o ty] Hp. subst J. apply in_or_app. right.
    unfold Spec.pi_universal.pu_term_values. apply filter_In. split.
    + apply in_flat_map. exists u. split; [exact Hu|exact Hp].
    + destruct (Proofs.sort_with_check_agree.swc_objs_ok obj_test _ _ _ u _ H (o, ty) Hp)
        as (c & Hc & Hok & Hd).
      unfold Spec.pi_universal.pu_obj_accepted. simpl in Hc, Hok, Hd |- *.
      destruct (mem_dec Ty_eq_dec ty _) eqn:Em;
        [|apply Proofs.base_term_type.mem_false in Em; contradiction].
      rewrite (Proofs.base_term_type.maps_to_lookup Ty_eq_dec _ _ _ Hc), Hok.
      reflexivity.
Qed.

Definition check_sort_to_sort_with_proof : check_sort_to_sort_with.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec T js u s H.
  exact (check_sort_to_sort_of_proof V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls
    java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen2_eq_dec Sk2_eq_dec Obj_eq_dec T js [u] u s (or_introl eq_refl) H).
Qed.

Print Assumptions check_sort_to_sort_of_proof.
Print Assumptions check_sort_to_sort_with_proof.
