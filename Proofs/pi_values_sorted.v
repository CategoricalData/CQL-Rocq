(* Proofs for piece pi-values-sorted. Statement: Spec/pi_values_sorted.v.
   Route: the run invariant pvc_sorted of pi-values-complete
   (Proofs/pi_values_complete.v, Part E: pvc_add_java, pvc_add_gens,
   pvc_rounds), started from the sorts of the external values, the
   labelled nulls and the attribute values computed directly from the
   symbol table (no sch_wf, no inst_wf, no pu_enum_complete).
   Uses proved rows pi-values-complete (helpers only) and
   base-saturate-correct. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.pi_values_sorted.
From CqlCoq Require Spec.base_sig Spec.base_typeside Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate
  Spec.base_talg Spec.base_saturate_correct Spec.pi_inst Spec.pi_universal.
From CqlCoq Require Import Proofs.pi_values_complete Proofs.pi_values_complete_lemmas.
From CqlCoq Require Proofs.sort_with_check_agree Proofs.base_saturate_correct.

Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Sorted.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
  Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Notation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Notation IPT := (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Notation ITT := (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Notation COL := (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Notation TH := Spec.base_saturate_correct.col_theory.
  Local Notation PDC := Spec.pi_inst.pi_dec_collage.
  Local Notation SOT th t := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th [] t).
  Local Notation TGENS := (Spec.pi_inst.pi_talg_gens V Ty Sym En1 Fk1 Att1 Gen Sk Obj
     En1_eq_dec Att1_eq_dec Sk_eq_dec).
  Local Notation TALGV := (Spec.pi_inst.pi_talg_value V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation PRES := (Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec).
  Local Notation valsT := (list (Ty * list tmI)).
  Local Notation SORTED T vs := (pvc_sorted V Ty Sym En1 Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec
     Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T vs).

  (* A declared external value has its own type as its sort. *)
  Lemma pvs_so_obj (P : IPT) (J : list (Obj * Ty)) o t :
    In (o, t) J -> SOT (TH (PDC P J)) (t_obj o t) = Some (inl t).
  Proof.
    intro H.
    pose proof (pvc_lk_obj_found Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec _ o t (pvc_pdc_objs P J _ H)) as E.
    unfold Spec.base_decide_sound.sort_of, Spec.base_saturate_correct.col_theory,
      Spec.base_collage.col_to_kb.
    cbn [Spec.base_decide_free.kb_syms].
    revert E. generalize (Spec.base_collage.kb_syms_of (PDC P J)). intros syms E.
    simpl. rewrite E. reflexivity.
  Qed.

  (* A labelled null has the type of its first declaration. *)
  Lemma pvs_so_sk (P : IPT) (J : list (Obj * Ty)) s ty :
    In (s, ty) (Spec.base_saturate.first_keys Sk_eq_dec
                  (Spec.base_collage.col_sks (Spec.base_collage.inst_collage P))) ->
    SOT (TH (PDC P J)) (t_sk s) = Some (inl ty).
  Proof.
    intro H.
    pose proof (Proofs.sort_with_check_agree.swc_lk_sk Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                  Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec (PDC P J) s) as E.
    assert (Esks : Spec.base_collage.col_sks (PDC P J)
                   = Spec.base_collage.col_sks (Spec.base_collage.inst_collage P))
      by (destruct J; reflexivity).
    rewrite Esks, <- pvc_kl_assoc, (pvc_fk_kl Sk_eq_dec _ _ _ H) in E.
    cbn [option_map] in E.
    unfold Spec.base_decide_sound.sort_of, Spec.base_saturate_correct.col_theory,
      Spec.base_collage.col_to_kb.
    cbn [Spec.base_decide_free.kb_syms].
    revert E. generalize (Spec.base_collage.kb_syms_of (PDC P J)). intros syms E.
    simpl. rewrite E. reflexivity.
  Qed.

  (* The generators of the type algebra pi_values adds have their types. *)
  Lemma pvs_talg_sorted (P : IPT) (IT : ITT) (HP : PRES P IT) (J : list (Obj * Ty)) :
    forall g ty u, In (g, ty) (TGENS P IT) -> TALGV IT g = Spec.pi_inst.pi_ok u ->
      SOT (TH (PDC P J)) u = Some (inl ty).
  Proof.
    intros g ty u Hg Hu. destruct HP as (HN & HR & _).
    destruct (pvc_talg_inv V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec Att1_eq_dec Sk_eq_dec
                P IT g ty Hg) as [(s & -> & Hs)|(en & x & a & -> & Hen & Hx & Ha)].
    - cbv beta iota delta [Spec.pi_inst.pi_talg_value] in Hu. injection Hu as <-.
      exact (pvs_so_sk P J s ty Hs).
    - cbv beta iota delta [Spec.pi_inst.pi_talg_value] in Hu.
      destruct (pvc_en_rows V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT x en Hx) as (r & Hr).
      unfold Spec.base_saturate.sat_repr in Hu.
      rewrite (pvc_kl_nodup _ _ _ HN Hr) in Hu. injection Hu as <-.
      apply (pvc_so_att V_eq_dec Ty_eq_dec En1_eq_dec
               Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P J a en ty r).
      + exact (pvc_kl_maps Att1_eq_dec _ _ _
                 (pvc_fk_kl Att1_eq_dec _ _ _
                    (pvc_atts_from_inv V Ty Sym En1 Fk1 Att1 Obj En1_eq_dec Att1_eq_dec
                       _ a en ty Ha))).
      + eapply pvc_so_mono; [|exact (HR x en r Hr)].
        apply pvc_col_le_th. apply pvc_le_pdc.
  Qed.

  (* Every value pi_values lists has the type it is listed at. *)
  Lemma pvs_main
    (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj COL)
    (HdR : Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
       Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI)
    (P : IPT) (IT : ITT) (HP : PRES P IT) (js : list (Obj * Ty))
    (fuel : nat) (vs : valsT)
    (Hv : Spec.pi_inst.pi_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
            Ty_eq_dec Sym_eq_dec En1_eq_dec Att1_eq_dec Sk_eq_dec fuel P IT
            (dI fuel (PDC P js)) js = Spec.pi_inst.pi_ok vs) :
    SORTED (TH (PDC P js)) vs.
  Proof.
    pose proof (pvc_dq_T0 V Ty Sym En1 Fk1 Att1 Gen Sk Obj Cls java_tys obj_test V_eq_dec
                  Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec dI HdR fuel (PDC P js)) as Hdq.
    unfold Spec.pi_inst.pi_values in Hv. cbv zeta in Hv.
    destruct (pvc_pib_inv _ _ _ Hv) as (vs1 & Hj & Hv1). cbv beta in Hv1.
    destruct (pvc_pib_inv _ _ _ Hv1) as (vs2 & Hg & Hv2). cbv beta in Hv2.
    assert (S0 : SORTED (TH (PDC P js))
                   (map (fun t => (t, @nil tmI))
                      (Spec.pi_inst.pi_tys V Ty Sym En1 Fk1 Att1 Gen Sk Obj P))).
    { intros a l w E Hw.
      rewrite (pvc_kl_init V Ty Sym Fk1 Att1 Gen Sk Obj Ty_eq_dec _ _ _ E) in Hw.
      destruct Hw. }
    destruct (pvc_add_java V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                _ _ Hdq _ _ _ Hj S0 (fun o t Hin => pvs_so_obj P js o t Hin)) as (S1 & _ & _).
    destruct (pvc_add_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                _ _ Hdq IT _ _ _ Hg S1 (pvs_talg_sorted P IT HP js)) as (S2 & _ & _).
    destruct (pvc_rounds V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                _ _ Hdq _ _ _ _
                (pvc_syms_T0 V Ty Sym En1 Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                   En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P js)
                Hv2 S2) as (S3 & _ & _).
    exact S3.
  Qed.
End Sorted.

Theorem pi_values_sorted_proof : Spec.pi_values_sorted.pi_values_sorted.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o vs ty us u
    HdR H Hvs Hk Hin.
  unfold Spec.pi_inst.pi_inst in H.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HSat; [|cbn in H; discriminate H].
  assert (HP : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
                 Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP IT).
  { pose proof HSat as HS'.
    unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in HS'.
    destruct (Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch IP)
                (Spec.base_collage.inst_collage IP)) as [Zs|w] eqn:HZ;
      [|cbn in HS'; discriminate HS'].
    destruct (dI fuel Zs) as [q|w] eqn:Hq; [|cbn in HS'; discriminate HS'].
    pose proof (HdR fuel Zs q [] Hq (fun p Hp => False_ind _ Hp)) as HA.
    rewrite pvc_declare_nil in HA.
    exact (Proofs.base_saturate_correct.saturate_correct_proof V Ty En1 Sym Fk1 Att1 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI fuel IP Zs q IT HZ Hq HA HSat). }
  unfold Spec.pi_inst.pi_of_tables in H.
  destruct (pvc_pib_inv _ _ _ H) as (pres & _ & H1). cbv beta in H1.
  destruct (pvc_pib_inv _ _ _ H1) as (js & Hjs & H2). cbv beta zeta in H2.
  destruct (pvc_pib_inv _ _ _ H2) as (ovs & HO & H3). cbv beta zeta in H3.
  destruct (pvc_pib_inv _ _ _ H3) as (parts & _ & H4). cbv beta zeta in H4.
  destruct (pvc_pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
  destruct (pvc_pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
  injection H6 as Ho. subst o. cbn [Spec.pi_inst.po_values Spec.pi_inst.po_declared] in *.
  subst ovs.
  match type of HO with context [if ?b then _ else _] => destruct b eqn:Hany end;
    [|cbn in HO; discriminate HO].
  destruct (pvc_pib_inv _ _ _ HO) as (vs0 & Hv & E). injection E as Ev. subst vs0.
  exact (pvs_main V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
           V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec dI HdR IP IT HP js fuel vs Hv ty us u Hk Hin).
Qed.

Theorem pi_values_question_ok_proof : Spec.pi_values_sorted.pi_values_question_ok.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o vs ty us u u'
    HdR H Hvs Hk Hin Hin'.
  unfold Spec.base_decide_sound.question_ok, Spec.base_decide_sound.ctx_declared.
  split; [intros x s []|].
  exists (inl ty). split.
  - exact (pi_values_sorted_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
             obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
             M IP o vs ty us u HdR H Hvs Hk Hin).
  - exact (pi_values_sorted_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
             obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
             M IP o vs ty us u' HdR H Hvs Hk Hin').
Qed.

Print Assumptions pi_values_sorted_proof.
Print Assumptions pi_values_question_ok_proof.
