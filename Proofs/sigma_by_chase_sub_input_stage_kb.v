(* Helper for sub-step sbc2_input_stage (piece sigma-by-chase):
   has_sort over an instance's declarations gives sort_of in the
   instance's collage theory (with literals added), hence reflexivity
   and axiom instances of lit_provable. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type.
From CqlCoq Require Spec.base_sig Spec.base_schema Spec.base_instance
  Spec.base_instance_check Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate_correct
  Spec.sigma_pointwise.
From CqlCoq Require Proofs.base_term_type Proofs.base_collage
  Proofs.sort_with_check_agree Proofs.check_sort_to_sort_of.

#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section KB.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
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
  Local Abbreviation IP := (Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation lk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation heq := (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation th P := (Spec.base_saturate_correct.col_theory
     (Spec.base_collage.inst_collage P)).

  Lemma sbik_lk_app_some h (l1 l2 : list entry) e :
    lk h l1 = Some e -> lk h (l1 ++ l2) = Some e.
  Proof.
    induction l1 as [|[h' e'] l1 IH]; simpl; [discriminate|].
    destruct (heq h h'); [exact (fun x => x)|exact IH].
  Qed.

  Lemma sbik_lk_app_none h (l1 l2 : list entry) :
    lk h l1 = None -> lk h (l1 ++ l2) = lk h l2.
  Proof.
    induction l1 as [|[h' e'] l1 IH]; simpl; [reflexivity|].
    destruct (heq h h'); [discriminate|exact IH].
  Qed.

  Lemma sbik_with_lits_nil (t : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    Spec.sigma_pointwise.with_lits t [] = t.
  Proof.
    destruct t. unfold Spec.sigma_pointwise.with_lits. cbn. rewrite app_nil_r. reflexivity.
  Qed.

  Definition sbik_eqobjs (P : IP) : list (Obj * Ty) :=
    flat_map (fun q => Spec.base_collage.term_objs (Spec.base_collage.ceq_lhs q)
                       ++ Spec.base_collage.term_objs (Spec.base_collage.ceq_rhs q))
             (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage P)).

  Lemma sbik_tbl (P : IP) (L : list (Obj * Ty)) :
    Proofs.check_sort_to_sort_of.csso_tbl_ok Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits (th P) L))
      (Spec.base_instance_check.ic_decls java_tys P) (sbik_eqobjs P ++ L).
  Proof.
    set (C := Spec.base_collage.inst_collage P).
    unfold Spec.sigma_pointwise.with_lits, Spec.base_saturate_correct.col_theory,
      Spec.base_collage.col_to_kb.
    cbn [Spec.base_decide_free.kb_syms].
    split; [|split; [|split; [|split; [|split]]]].
    - intros f dom cod Hm. apply sbik_lk_app_some.
      unfold Spec.base_instance_check.ic_decls in Hm;
        cbn [td_sig td_atts td_fks td_gens td_sks] in Hm.
      rewrite Proofs.sort_with_check_agree.swc_lk_sym.
      cbn [C Spec.base_collage.inst_collage Spec.base_collage.col_sig Spec.base_collage.col_atts Spec.base_collage.col_fks Spec.base_collage.sch_collage].
      rewrite (Proofs.check_sort_to_sort_of.csso_sig_lookup Sym_eq_dec _ f _ Hm). reflexivity.
    - intros a en ty Hm. apply sbik_lk_app_some.
      unfold Spec.base_instance_check.ic_decls in Hm;
        cbn [td_sig td_atts td_fks td_gens td_sks] in Hm.
      rewrite Proofs.sort_with_check_agree.swc_lk_att.
      cbn [C Spec.base_collage.inst_collage Spec.base_collage.col_sig Spec.base_collage.col_atts Spec.base_collage.col_fks Spec.base_collage.sch_collage].
      rewrite (Proofs.base_term_type.maps_to_lookup Att_eq_dec _ _ _ Hm). reflexivity.
    - intros k en1 en2 Hm. apply sbik_lk_app_some.
      unfold Spec.base_instance_check.ic_decls in Hm;
        cbn [td_sig td_atts td_fks td_gens td_sks] in Hm.
      rewrite Proofs.sort_with_check_agree.swc_lk_fk.
      cbn [C Spec.base_collage.inst_collage Spec.base_collage.col_sig Spec.base_collage.col_atts Spec.base_collage.col_fks Spec.base_collage.sch_collage].
      rewrite (Proofs.base_term_type.maps_to_lookup Fk_eq_dec _ _ _ Hm). reflexivity.
    - intros g en Hm. apply sbik_lk_app_some.
      unfold Spec.base_instance_check.ic_decls in Hm;
        cbn [td_sig td_atts td_fks td_gens td_sks] in Hm.
      rewrite Proofs.sort_with_check_agree.swc_lk_gen.
      cbn [C Spec.base_collage.inst_collage Spec.base_collage.col_gens
           Spec.base_collage.sch_collage app].
      rewrite (Proofs.base_term_type.maps_to_lookup Gen_eq_dec _ _ _ Hm). reflexivity.
    - intros k ty Hm. apply sbik_lk_app_some.
      unfold Spec.base_instance_check.ic_decls in Hm;
        cbn [td_sig td_atts td_fks td_gens td_sks] in Hm.
      rewrite Proofs.sort_with_check_agree.swc_lk_sk.
      cbn [C Spec.base_collage.inst_collage Spec.base_collage.col_sks
           Spec.base_collage.sch_collage app].
      rewrite (Proofs.base_term_type.maps_to_lookup Sk_eq_dec _ _ _ Hm). reflexivity.
    - intros o ty Hin.
      destruct (lk (h_obj o ty) (Spec.base_collage.kb_syms_of C)) as [e|] eqn:He.
      + rewrite (sbik_lk_app_some _ _ _ _ He).
        apply Proofs.sort_with_check_agree.swc_lk_obj in He.
        rewrite (proj1 He). reflexivity.
      + rewrite (sbik_lk_app_none _ _ _ He).
        apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
        * exfalso.
          apply in_flat_map in Hin. destruct Hin as (q & Hq & Hp).
          pose proof (Proofs.base_collage.col_to_kb_objs_declared_proof _ _ _ _ _ _ _ _ _
                        C q o ty Hq Hp) as Hd.
          destruct (Proofs.check_sort_to_sort_of.csso_lk_in Ty_eq_dec Sym_eq_dec
                      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec _ _ _ Hd)
            as (e & He').
          change (lk (h_obj o ty) (Spec.base_collage.kb_syms_of C) = Some e) in He'.
          rewrite He in He'. discriminate.
        * assert (Hd : In (h_obj (Sym:=Sym) (Fk:=Fk) (Att:=Att) (Gen:=Gen) (Sk:=Sk) o ty,
                           (@nil (Ty + En), @inl Ty En ty))
                       (map (fun p : Obj * Ty =>
                          (h_obj (Sym:=Sym) (Fk:=Fk) (Att:=Att) (Gen:=Gen) (Sk:=Sk)
                             (fst p) (snd p), (@nil (Ty + En), @inl Ty En (snd p)))) L))
            by exact (in_map (fun p : Obj * Ty =>
                          (h_obj (Sym:=Sym) (Fk:=Fk) (Att:=Att) (Gen:=Gen) (Sk:=Sk)
                             (fst p) (snd p), (@nil (Ty + En), @inl Ty En (snd p)))) L
                          (o, ty) Hin).
          destruct (Proofs.check_sort_to_sort_of.csso_lk_in Ty_eq_dec Sym_eq_dec
                      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec _ _ _ Hd)
            as (e & He').
          rewrite He'.
          apply (Proofs.sort_with_check_agree.swc_lk_in Ty_eq_dec Sym_eq_dec
                   Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) in He'.
          apply in_map_iff in He'. destruct He' as ([o' ty'] & Eq & _).
          cbn in Eq. injection Eq as E1 E2 E3. subst. reflexivity.
  Qed.

  Lemma sbik_sort (P : IP) L (t : tm) s :
    has_sort obj_test (Spec.base_instance_check.ic_decls java_tys P) [] [] t s ->
    incl (Spec.base_collage.term_objs t) (sbik_eqobjs P ++ L) ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.sigma_pointwise.with_lits (th P) L) [] t
    = Some (Proofs.check_sort_to_sort_of.csso_osw s).
  Proof.
    intros H Hi. unfold Spec.base_decide_sound.sort_of.
    exact (Proofs.check_sort_to_sort_of.csso_complete obj_test V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec _ _ _
      (sbik_tbl P L) t s H Hi).
  Qed.

  Lemma sbik_sort0 (P : IP) (t : tm) s :
    has_sort obj_test (Spec.base_instance_check.ic_decls java_tys P) [] [] t s ->
    incl (Spec.base_collage.term_objs t) (sbik_eqobjs P) ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec (th P) [] t
    = Some (Proofs.check_sort_to_sort_of.csso_osw s).
  Proof.
    intros H Hi. rewrite <- (sbik_with_lits_nil (th P)).
    apply (sbik_sort P [] t s H). rewrite app_nil_r. exact Hi.
  Qed.

  Lemma sbik_litp_refl (P : IP) (lok : Obj * Ty -> Prop) L (t : tm) s :
    Forall lok L ->
    has_sort obj_test (Spec.base_instance_check.ic_decls java_tys P) [] [] t s ->
    incl (Spec.base_collage.term_objs t) (sbik_eqobjs P ++ L) ->
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec (th P) lok [] t t.
  Proof.
    intros HL H Hi. exists L. split; [exact HL|].
    eapply Spec.base_decide_sound.pv_refl.
    - intros y s' [].
    - exact (sbik_sort P L t s H Hi).
  Qed.

  Lemma sbik_inst_eq_in (P : IP) q :
    In q (Spec.base_instance.inst_eqs P) ->
    In (Spec.base_collage.inst_eq_to_col q)
       (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage P)).
  Proof.
    intro Hq. cbn [Spec.base_collage.inst_collage Spec.base_collage.col_eqs].
    apply in_or_app. right. apply in_map. exact Hq.
  Qed.

  Lemma sbik_litp_ax (P : IP) (lok : Obj * Ty -> Prop) q s :
    In q (Spec.base_instance.inst_eqs P) ->
    has_sort obj_test (Spec.base_instance_check.ic_decls java_tys P) [] []
      (Spec.base_instance.ieq_lhs q) s ->
    has_sort obj_test (Spec.base_instance_check.ic_decls java_tys P) [] []
      (Spec.base_instance.ieq_rhs q) s ->
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec (th P) lok []
      (Spec.base_instance.ieq_lhs q) (Spec.base_instance.ieq_rhs q).
  Proof.
    intros Hq Hl Hr. exists []. split; [constructor|].
    rewrite sbik_with_lits_nil.
    pose proof (sbik_inst_eq_in P q Hq) as Hc.
    eapply Spec.base_decide_sound.pv_ax.
    - cbn [Spec.base_saturate_correct.col_theory Spec.base_collage.col_to_kb
           Spec.base_decide_free.kb_eqs].
      exact (in_map Spec.base_collage.col_eq_to_kb _ _ Hc).
    - intros y s' [].
    - apply (sbik_sort0 P _ s Hl). intros p Hp. apply in_flat_map.
      exists (Spec.base_collage.inst_eq_to_col q). split; [exact Hc|].
      apply in_or_app. left. exact Hp.
    - apply (sbik_sort0 P _ s Hr). intros p Hp. apply in_flat_map.
      exists (Spec.base_collage.inst_eq_to_col q). split; [exact Hc|].
      apply in_or_app. right. exact Hp.
  Qed.

End KB.
