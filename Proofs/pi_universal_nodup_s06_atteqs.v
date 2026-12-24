(* Proofs for pi-universal-nodup, step pun_step_onto_HB, part (d):
   pun6_HB_atteqs (T respects D's attribute equations).
   Plan: for the equation att((s,x')) = em of D = Delta_M(y t), take the
   J row x of g.(repr x') (TG_gens), the equation att((s,x)) = eJ of
   Delta_M(J) (p6a_att_eq), f's images (l0, r0) of it with pic_eq l0 r0
   (f valid); T's left image is l0 (T and f agree at (s,x') / (s,x)),
   T's right image is r0 (pun6a_core: T(em) = f(eJ)). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.delta_inst Spec.base_transform.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_onto
  Proofs.pi_universal_nodup_s06_parts
  Spec.pi_universal_nodup Spec.pi_universal Spec.pi_inst_complete Spec.pi_inst
  Spec.base_term Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_decide Spec.base_collage Spec.base_term_type
  Spec.base_talg Spec.base_transform Spec.base_transform_check Spec.delta_inst
  Spec.delta_inst_valid Proofs.delta_inst_valid Proofs.delta_functor
  Proofs.delta_pres_obs_eqs Proofs.base_term Proofs.base_term_type
  Proofs.pi_universal_nodup_natural.
From CqlCoq Require Proofs.pi_universal_nodup_s06_fkeqs Proofs.pi_universal_nodup_yon1
  Proofs.pi_universal_nodup_yon2 Proofs.pi_universal_nodup_yon3 Proofs.pi_universal_nodup_s07
  Proofs.pi_fk_path_comp_reduce Proofs.pi_repr Proofs.pu_eq_with_trans
  Proofs.delta_comp_nested_finishes Proofs.delta_id_comp Proofs.sd_nat_gap_counit_ty
  Proofs.talg_nf_sorts Spec.talg_nf_sorts Proofs.eval_query_read Proofs.base_talg
  Spec.base_saturate_correct Spec.pi_repr.
Set Warnings "-register-all,-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Delta_M(J) has the equation att(r) = embed(value) for each row r and *)
(* attribute att of r's entity.                                         *)
(* ------------------------------------------------------------------ *)
Section AttEq.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation TM1 := (term V Ty Sym Fk1 Att1 (delta_row En1)
                               (Spec.base_talg.talg_gen Sk Att2) Obj).
  Local Abbreviation DI := (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation EMB := (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  (* An embedded value is never an attribute term. *)
  Lemma p6a_emb_not_att (v : Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj) (e : TM1) a b :
    EMB v = dl_ok e -> e <> t_att a b.
  Proof.
    intro H. destruct v; cbn in H; try discriminate H;
      try (injection H as <-; discriminate);
      try (match goal with x : Empty_set |- _ => destruct x end);
      try (destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [a' [_ H']];
           injection H' as <-; discriminate);
      try contradiction.
  Qed.

  Lemma p6a_att_eq M J A out r en att ty :
    DI M J A = dl_ok out ->
    In (r, en) (dlo_rows out) ->
    In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                    (Spec.base_mapping.map_src M) en) ->
    exists v (e : TM1),
      delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec M J A att r = dl_ok v /\
      EMB v = dl_ok e /\
      In (Spec.base_instance.Build_inst_eq (t_att att (t_gen r)) e)
         (Spec.base_instance.inst_eqs (dlo_pres out)).
  Proof.
    intros H Hr Hat. unfold delta_inst in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [rows [Er H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e1 [E1 H3]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e2 [E2 H4]].
    cbv beta zeta in H4. injection H4 as <-.
    cbn [dlo_pres dlo_rows Spec.base_instance.inst_eqs] in Hr |- *.
    destruct (Proofs.delta_pres_obs_eqs.dpo_dl_map_in _ _ _ (r, en) Ed Hr) as [d [Ed1 Hd]].
    cbn [fst snd] in Ed1. unfold delta_row_data in Ed1.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ed1) as [fks [Efk R1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ R1) as [atts [Eat R2]].
    cbv beta zeta in R2. injection R2 as <-.
    destruct (Proofs.delta_pres_obs_eqs.dpo_dl_map_in _ _ _ (att, ty) Eat Hat) as [q [Eq Hq]].
    cbn [fst] in Eq.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eq) as [v' [Ev Q1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Q1) as [e' [Ee Q2]].
    injection Q2 as <-.
    exists v', e'. split; [exact Ev|]. split; [exact Ee|].
    apply in_or_app. right. apply in_or_app. left.
    apply in_flat_map. eexists. split; [exact Hd|]. cbn [snd].
    apply in_or_app. right. apply in_flat_map. exists ((att, v'), e').
    split; [exact Hq|]. cbn [fst snd].
    unfold delta_eq_if.
    destruct (delta_term_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) eqn:EQ.
    - exfalso. unfold delta_term_eqb in EQ.
      apply Proofs.base_term.term_eqb_correct_proof in EQ.
      exact (p6a_emb_not_att v' e' att (t_gen r) Ee (eq_sym EQ)).
    - left. reflexivity.
  Qed.
End AttEq.

Print Assumptions p6a_att_eq.

(* The remaining core: T's image of D's value em is f's image of J's
   value eJ, for J's row xJ of g.(repr x'). *)
Definition pun6a_core : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (g : GenJ) (t : En2)
      (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) (YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj) (T : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Gen Sk Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ)) f ->
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
    Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec M (Spec.pi_inst.pp_ytab P) YA
      = Spec.delta_inst.dl_ok (Spec.pi_inst.pp_delta P) ->
    Spec.base_transform.tf_src T = Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P) ->
    Spec.base_transform.tf_dst T = IP ->
    Proofs.pi_universal_nodup_s06_parts.pun6_TG_gens java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g ->
    Proofs.pi_universal_nodup_s06_parts.pun6_TG_sks java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g ->
    forall en x' xJ e w u' rJ att ty v vJ em eJ z,
      In ((en, x'), en) (Spec.delta_inst.dlo_rows (Spec.pi_inst.pp_delta P)) ->
      In ((en, xJ), en) (Spec.delta_inst.dlo_rows DJ) ->
      In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                      (Spec.base_mapping.map_src M) en) ->
      In (x', (e, w)) (Spec.base_saturate.sat_rows (Spec.pi_inst.pp_ytab P)) ->
      Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P) x' = Some w ->
      Proofs.pi_universal_nodup_iface.pun_graft (t_gen g) w = Some u' ->
      In (xJ, (e, rJ)) (Spec.base_saturate.sat_rows JT) ->
      Spec.base_saturate.sat_repr JT xJ = Some rJ ->
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u' rJ ->
      Spec.delta_inst.delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
        Att1_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
        Spec.base_talg.empty_set_eq_dec M (Spec.pi_inst.pp_ytab P) YA att (en, x')
        = Spec.delta_inst.dl_ok v ->
      Spec.delta_inst.delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
        Att1_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec M JT JA att (en, xJ)
        = Spec.delta_inst.dl_ok vJ ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj v
        = Spec.delta_inst.dl_ok em ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj vJ
        = Spec.delta_inst.dl_ok eJ ->
      Spec.base_transform.tf_apply (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
        (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f eJ = inl z ->
      Spec.base_transform.tf_apply (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) T em = inl z.


Lemma pun6a_reduce : pun6a_core -> Proofs.pi_universal_nodup_s06_parts.pun6_HB_atteqs.
Proof.
  intros Hcore. unfold Proofs.pi_universal_nodup_s06_parts.pun6_HB_atteqs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P YA T
    Hen Hpi Hnd1 Hnd2 HJ Hf Hg Hpart Hdelta HTs HTd HTG HTS.
  intros r en att ty v em Hr Hat Hv Hem.
  pose proof HJ as (_ & _ & _ & _ & _ & HJdl).
  (* r = (en, x') *)
  pose proof (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ en Hdelta) Hr) as [_ [en2 [x' [Hen2 [Hx' Er]]]]].
  subst r.
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hdelta)
    as [HgD _].
  destruct (Proofs.pi_universal_nodup_natural.pnn_in_maps
              (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) _ _ _ Hr) as [en' Hm].
  assert (Een : en' = en).
  { pose proof Hm as Hm'. apply Proofs.base_term_type.maps_to_in in Hm'.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ en' Hdelta) Hm') as [_ [en3 [x3 [_ [_ E]]]]].
    injection E as E. exact (eq_sym E). }
  subst en'.
  rewrite <- HgD in Hm.
  destruct (HTG en x' en Hm) as (e & w & u' & xJ & rJ & u2 & HYr & HYw & Hgr & HJr & HJw
    & Heq & HmJ & Hfu & HTu).
  apply Proofs.base_term_type.maps_to_in in HmJ.
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HJdl)
    as [HgJ _].
  rewrite HgJ in HmJ.
  destruct (p6a_att_eq V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    M JT JA DJ (en, xJ) en att ty HJdl HmJ Hat) as (vJ & eJ & HvJ & HeJ & Hin).
  pose proof Hf as (Hfs & _ & _ & _ & Hresp).
  rewrite <- Hfs in Hin.
  destruct (Hresp _ Hin) as (l0 & r0 & (Hl & Hrr) & Hpic).
  exists l0, r0. split; [split|exact Hpic].
  - unfold Spec.base_transform_check.tfc_trans in Hl |- *.
    cbn [Spec.base_instance.ieq_lhs Spec.base_transform.tf_apply] in Hl |- *.
    match type of Hl with context [Spec.base_transform.tf_gen_img ?d f ?q] =>
      replace (Spec.base_transform.tf_gen_img d f q) with (Some u2) in Hl
        by (symmetry; exact Hfu) end.
    match goal with |- context [Spec.base_transform.tf_gen_img ?d T ?q] =>
      replace (Spec.base_transform.tf_gen_img d T q) with (Some u2)
        by (symmetry; exact HTu) end.
    injection Hl as <-. reflexivity.
  - unfold Spec.base_transform_check.tfc_trans in Hrr |- *.
    cbn [Spec.base_instance.ieq_rhs] in Hrr |- *.
    exact (Hcore V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
      java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P YA T
      Hen Hpi Hnd1 Hnd2 HJ Hf Hg Hpart Hdelta HTs HTd HTG HTS
      en x' xJ e w u' rJ att ty v vJ em eJ r0 Hr HmJ Hat HYr HYw Hgr HJr HJw Heq Hv HvJ Hem HeJ Hrr).
Qed.

Print Assumptions pun6a_reduce.

(* ------------------------------------------------------------------ *)
(* pun6a_core holds as stated (syntactic equality): with               *)
(* talg_reduction = 0 every attribute value is the generator itself    *)
(* (talg_att_value), so the value of att at (en, x') is M's term for   *)
(* att with each leaf a(path(x)) replaced by the generator inr (y, a), *)
(* y the row the path reaches; T and f agree at those generators       *)
(* (TG_sks) once the Y row and the J row are matched along the path.   *)
(* ------------------------------------------------------------------ *)

(* Generic list helpers. *)
Fixpoint p6a_mapr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X Y : Type}
    (F : X -> Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Y)
    (ts : list X)
    : Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (list Y) :=
  match ts with
  | [] => Spec.delta_inst.dl_ok []
  | u :: us =>
      Spec.delta_inst.dl_bind (F u) (fun u' =>
        Spec.delta_inst.dl_bind (p6a_mapr F us) (fun us' =>
          Spec.delta_inst.dl_ok (u' :: us')))
  end.

Fixpoint p6a_tfl {X Y E : Type} (F : X -> Y + E) (xs : list X) : list Y + E :=
  match xs with
  | [] => inl []
  | x :: xs' =>
      match F x with
      | inr e => inr e
      | inl y =>
          match p6a_tfl F xs' with
          | inl ys => inl (y :: ys)
          | inr e => inr e
          end
      end
  end.

Lemma p6a_aty_sym {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Fk2d : forall x y : Fk2, {x = y} + {x <> y})
    (Att2d : forall x y : Att2, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    g (args : list (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj)) x :
  Spec.delta_inst.delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk2d Att2d Skd A J (t_sym g args) x
  = Spec.delta_inst.dl_bind
      (p6a_mapr (fun u => Spec.delta_inst.delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                            Gen Sk Obj Fk2d Att2d Skd A J u x) args)
      (fun a => Spec.delta_inst.dl_ok (t_sym g a)).
Proof.
  cbn [Spec.delta_inst.delta_att_y].
  first [reflexivity
        | f_equal; induction args as [|a args IH];
          [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma p6a_rt_sym {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    g (args : list (Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj)) :
  Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj J (t_sym g args)
  = Spec.delta_inst.dl_bind
      (p6a_mapr (Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   Gen Sk Obj J) args)
      (fun a => Spec.delta_inst.dl_ok (t_sym g a)).
Proof.
  cbn [Spec.delta_inst.delta_reprT].
  first [reflexivity
        | f_equal; induction args as [|a args IH];
          [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma p6a_iy_sym {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Fk2d : forall x y : Fk2, {x = y} + {x <> y})
    (Att2d : forall x y : Att2, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    g (args : list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) :
  Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk2d Att2d Gend Skd A J (t_sym g args)
  = Spec.delta_inst.dl_bind
      (p6a_mapr (Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   Gen Sk Obj Fk2d Att2d Gend Skd A J) args)
      (fun a => Spec.delta_inst.dl_ok (t_sym g a)).
Proof.
  cbn [Spec.delta_inst.delta_intoY].
  first [reflexivity
        | f_equal; induction args as [|a args IH];
          [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma p6a_emb_sym {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    g (args : list (Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj)) :
  Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (t_sym g args)
  = Spec.delta_inst.dl_bind
      (p6a_mapr (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   Gen Sk Obj) args)
      (fun a => Spec.delta_inst.dl_ok (t_sym g a)).
Proof.
  cbn [Spec.delta_inst.delta_embed].
  first [reflexivity
        | f_equal; induction args as [|a args IH];
          [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma p6a_tf_sym {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Gd : forall x y : Gen1, {x = y} + {x <> y})
    (Sd : forall x y : Sk1, {x = y} + {x <> y})
    (T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    g (us : list (term V Ty Sym Fk Att Gen1 Sk1 Obj)) :
  Spec.base_transform.tf_apply Gd Sd T (t_sym g us) =
  match p6a_tfl (Spec.base_transform.tf_apply Gd Sd T) us with
  | inl ys => inl (t_sym g ys)
  | inr e => inr e
  end.
Proof.
  cbn [Spec.base_transform.tf_apply].
  first [reflexivity
        | lazymatch goal with |- context [match ?X with _ => _ end] =>
            replace X with (p6a_tfl (Spec.base_transform.tf_apply Gd Sd T) us);
            [reflexivity|] end;
          induction us as [|a us IH];
          [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

(* Paths of M's attribute arguments. *)
Lemma p6a_pe_app {V Ty En Sym Fk Att Obj : Type}
    (End : forall x y : En, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (p q : list Fk) :
  forall e e1 e2,
  Spec.delta_inst_valid.path_end End Fkd S e p = Some e1 ->
  Spec.delta_inst_valid.path_end End Fkd S e1 q = Some e2 ->
  Spec.delta_inst_valid.path_end End Fkd S e (p ++ q) = Some e2.
Proof.
  induction p as [|k p IH]; intros e e1 e2 H1 H2; cbn in H1 |- *.
  - injection H1 as <-. exact H2.
  - destruct (Spec.base_saturate.key_lookup Fkd k (Spec.base_schema.sch_fks S))
      as [[a b]|]; [|discriminate H1].
    destruct (End a e); [|discriminate H1].
    exact (IH b e1 e2 H1 H2).
Qed.

Fixpoint p6a_path {V Ty Sym Fk Att Obj : Type}
    (t : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) : list Fk :=
  match t with
  | t_fk k a => p6a_path a ++ [k]
  | _ => []
  end.

Lemma p6a_path_end {V Ty En Sym Fk Att Obj : Type}
    (End : forall x y : En, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (en : En)
    (t : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) :
  forall e0, Spec.delta_inst_valid.ent_sort End Fkd Attd S en t = Some (Some e0) ->
  Spec.delta_inst_valid.path_end End Fkd S en (p6a_path t) = Some e0.
Proof.
  induction t as [x| f args| a arg IH| k arg IH| g| s| ob ty]; intros e0 H;
    cbn [Spec.delta_inst_valid.ent_sort] in H; cbn [p6a_path].
  - injection H as <-. reflexivity.
  - match type of H with (if ?b then _ else _) = _ => destruct b end; discriminate H.
  - destruct (Spec.delta_inst_valid.ent_sort End Fkd Attd S en arg) as [[e|]|];
      try discriminate H.
    destruct (Spec.base_saturate.key_lookup Attd a (Spec.base_schema.sch_atts S))
      as [[a0 b0]|]; try discriminate H.
    destruct (End a0 e); discriminate H.
  - destruct (Spec.delta_inst_valid.ent_sort End Fkd Attd S en arg) as [[e|]|] eqn:E;
      try discriminate H.
    destruct (Spec.base_saturate.key_lookup Fkd k (Spec.base_schema.sch_fks S))
      as [[a0 b0]|] eqn:K; try discriminate H.
    destruct (End a0 e) as [<-|n]; [|discriminate H].
    injection H as <-.
    apply (p6a_pe_app End Fkd S _ [k] en a0 b0 (IH a0 ltac:(first [exact E | reflexivity]))).
    cbn. rewrite K. destruct (End a0 a0) as [_|n]; [reflexivity|congruence].
  - destruct g.
  - destruct s.
  - discriminate H.
Qed.

Lemma p6a_ax_path {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (t : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) :
  forall x y,
  Spec.delta_inst.delta_att_x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk2_eq_dec J t x = Spec.delta_inst.dl_ok y ->
  Spec.delta_inst_valid.tables_path Fk2_eq_dec J (p6a_path t) x = Some y.
Proof.
  induction t as [v| f args| a arg IH| k arg IH| g| s| ob ty]; intros x y H;
    try (destruct g); try (destruct s);
    cbn [Spec.delta_inst.delta_att_x] in H; cbn [p6a_path]; try discriminate H.
  - injection H as <-. reflexivity.
  - destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [y0 [H1 H2]].
    apply Proofs.delta_inst_valid.dl_of_option_ok in H2.
    rewrite Proofs.delta_id_comp.dic_tables_path_app, (IH x y0 H1).
    cbn [Spec.delta_inst_valid.tables_path]. rewrite H2. reflexivity.
Qed.

(* Round trip: J's reading back of an attribute value is the value. *)
Section RT6.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj.
  Hypothesis HNF : forall i u, Spec.base_saturate.sat_repr J i = Some u ->
    Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec J u = Some i.

  Local Abbreviation ATY := (Spec.delta_inst.delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               Gen Sk Obj Fk2_eq_dec Att2_eq_dec Sk_eq_dec A J).
  Local Abbreviation RT := (Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               Gen Sk Obj J).
  Local Abbreviation IY := (Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               Gen Sk Obj Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec A J).

  Definition p6a_RP (s : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) : Prop :=
    forall x a b c, ATY s x = Spec.delta_inst.dl_ok a -> RT a = Spec.delta_inst.dl_ok b ->
      IY b = Spec.delta_inst.dl_ok c -> c = a.

  Lemma p6a_rt_list args :
    Forall p6a_RP args ->
    forall x l1 l2 l3,
      p6a_mapr (fun u => ATY u x) args = Spec.delta_inst.dl_ok l1 ->
      p6a_mapr RT l1 = Spec.delta_inst.dl_ok l2 ->
      p6a_mapr IY l2 = Spec.delta_inst.dl_ok l3 -> l3 = l1.
  Proof.
    induction args as [|s args IH]; intros HF x l1 l2 l3 H1 H2 H3.
    - cbn in H1. injection H1 as <-. cbn in H2. injection H2 as <-.
      cbn in H3. injection H3 as <-. reflexivity.
    - cbn [p6a_mapr] in H1.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [a [Ea H1a]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1a) as [l1' [El1 H1b]].
      injection H1b as <-.
      cbn [p6a_mapr] in H2.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [b [Eb H2a]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2a) as [l2' [El2 H2b]].
      injection H2b as <-.
      cbn [p6a_mapr] in H3.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [c [Ec H3a]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3a) as [l3' [El3 H3b]].
      injection H3b as <-.
      rewrite (Forall_inv HF x a b c Ea Eb Ec),
        (IH (Forall_inv_tail HF) x l1' l2' l3' El1 El2 El3).
      reflexivity.
  Qed.

  Lemma p6a_rt : forall s, p6a_RP s.
  Proof.
    apply Proofs.sd_nat_gap_counit_ty.sdng8_term_ind.
    - intros v. unfold p6a_RP. intros x a b c Ha.
      cbn [Spec.delta_inst.delta_att_y] in Ha. discriminate Ha.
    - intros g args IH. unfold p6a_RP. intros x a b c Ha Hb Hc.
      rewrite p6a_aty_sym in Ha.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ha) as [l1 [El1 Ha']].
      injection Ha' as <-.
      rewrite p6a_rt_sym in Hb.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hb) as [l2 [El2 Hb']].
      injection Hb' as <-.
      rewrite p6a_iy_sym in Hc.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hc) as [l3 [El3 Hc']].
      injection Hc' as <-.
      rewrite (p6a_rt_list args IH x l1 l2 l3 El1 El2 El3). reflexivity.
    - intros b0 arg _. unfold p6a_RP. intros x a b c Ha Hb Hc.
      cbn [Spec.delta_inst.delta_att_y] in Ha.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ha) as [y [Hy Ha1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Ha1.
      pose proof Ha1 as Ha2.
      apply (proj1 (Proofs.base_talg.talg_att_value_spec_proof _ _ _ _ _ _ _ _ _ _ _ _))
        in Ha2.
      destruct Ha2 as [-> _].
      cbn [Spec.delta_inst.delta_reprT] in Hb.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hb) as [r [Hr Hb1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Hr.
      injection Hb1 as <-.
      cbn [Spec.delta_inst.delta_intoY] in Hc.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hc) as [y' [Hy' Hc1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Hy', Hc1.
      rewrite (HNF y r Hr) in Hy'. injection Hy' as <-.
      rewrite Ha1 in Hc1. injection Hc1 as <-. reflexivity.
    - intros k arg _. unfold p6a_RP. intros x a b c Ha.
      cbn [Spec.delta_inst.delta_att_y] in Ha. discriminate Ha.
    - intros g0. destruct g0.
    - intros s0. destruct s0.
    - intros ob ty. unfold p6a_RP. intros x a b c Ha Hb Hc.
      cbn [Spec.delta_inst.delta_att_y] in Ha. injection Ha as <-.
      cbn [Spec.delta_inst.delta_reprT] in Hb. injection Hb as <-.
      cbn [Spec.delta_inst.delta_intoY] in Hc. injection Hc as <-. reflexivity.
  Qed.
End RT6.

(* The two values, leaf by leaf. *)
Section D6.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GY SY GJ SJ Gen Sk Obj : Type}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable SY_eq_dec   : forall x y : SY,   {x = y} + {x <> y}.
  Variable SJ_eq_dec   : forall x y : SJ,   {x = y} + {x <> y}.
  Variable RdY : forall x y : Spec.delta_inst.delta_row En1, {x = y} + {x <> y}.
  Variable RdJ : forall x y : Spec.delta_inst.delta_row En1, {x = y} + {x <> y}.
  Variable GdY : forall x y : Spec.base_talg.talg_gen SY Att2, {x = y} + {x <> y}.
  Variable GdJ : forall x y : Spec.base_talg.talg_gen SJ Att2, {x = y} + {x <> y}.
  Variable S : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj.
  Variable fM : En2.
  Variable JY : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GY SY Obj.
  Variable AY : Spec.base_talg.talg V Ty Sym SY Att2 Obj.
  Variable JJ : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GJ SJ Obj.
  Variable AJ : Spec.base_talg.talg V Ty Sym SJ Att2 Obj.
  Variable T : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SY Att2) Gen Sk Obj.
  Variable f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SJ Att2) Gen Sk Obj.
  Variable xY xJ : nat.
  Hypothesis Leaf : forall p e0 yY yJ b u,
    Spec.delta_inst_valid.path_end En2_eq_dec Fk2_eq_dec S fM p = Some e0 ->
    Spec.delta_inst_valid.tables_path Fk2_eq_dec JY p xY = Some yY ->
    Spec.delta_inst_valid.tables_path Fk2_eq_dec JJ p xJ = Some yJ ->
    (exists ty, In (inr (yY, b), ty) (Spec.base_talg.talg_sks AY)) ->
    Spec.base_transform.tf_sk_img GdJ f (inr (yJ, b)) = Some u ->
    Spec.base_transform.tf_sk_img GdY T (inr (yY, b)) = Some u.

  Local Abbreviation ATYY := (Spec.delta_inst.delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               GY SY Obj Fk2_eq_dec Att2_eq_dec SY_eq_dec AY JY).
  Local Abbreviation ATYJ := (Spec.delta_inst.delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               GJ SJ Obj Fk2_eq_dec Att2_eq_dec SJ_eq_dec AJ JJ).
  Local Abbreviation EMBY := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               GY SY Obj).
  Local Abbreviation EMBJ := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               GJ SJ Obj).
  Local Abbreviation TFT := (Spec.base_transform.tf_apply RdY GdY T).
  Local Abbreviation TFf := (Spec.base_transform.tf_apply RdJ GdJ f).
  Local Abbreviation ES := (Spec.delta_inst_valid.ent_sort En2_eq_dec Fk2_eq_dec Att2_eq_dec S fM).

  Definition p6a_DP (s : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) : Prop :=
    ES s = Some None ->
    forall a aJ ea eaJ z,
      ATYY s xY = Spec.delta_inst.dl_ok a -> ATYJ s xJ = Spec.delta_inst.dl_ok aJ ->
      EMBY a = Spec.delta_inst.dl_ok ea -> EMBJ aJ = Spec.delta_inst.dl_ok eaJ ->
      TFf eaJ = inl z -> TFT ea = inl z.

  Lemma p6a_D_list args :
    Forall p6a_DP args -> Forall (fun u => ES u = Some None) args ->
    forall l1 l1J l2 l2J zs,
      p6a_mapr (fun u => ATYY u xY) args = Spec.delta_inst.dl_ok l1 ->
      p6a_mapr (fun u => ATYJ u xJ) args = Spec.delta_inst.dl_ok l1J ->
      p6a_mapr EMBY l1 = Spec.delta_inst.dl_ok l2 ->
      p6a_mapr EMBJ l1J = Spec.delta_inst.dl_ok l2J ->
      p6a_tfl TFf l2J = inl zs -> p6a_tfl TFT l2 = inl zs.
  Proof.
    induction args as [|s args IH]; intros HP HE l1 l1J l2 l2J zs H1 H2 H3 H4 H5.
    - cbn in H1. injection H1 as <-. cbn in H2. injection H2 as <-.
      cbn in H3. injection H3 as <-. cbn in H4. injection H4 as <-.
      cbn in H5 |- *. injection H5 as <-. reflexivity.
    - cbn [p6a_mapr] in H1, H2.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [a [Ea H1a]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1a) as [l1' [El1 H1b]].
      injection H1b as <-.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [aJ [EaJ H2a]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2a) as [l1J' [El1J H2b]].
      injection H2b as <-.
      cbn [p6a_mapr] in H3, H4.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [ea [Eea H3a]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3a) as [l2' [El2 H3b]].
      injection H3b as <-.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H4) as [eaJ [EeaJ H4a]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H4a) as [l2J' [El2J H4b]].
      injection H4b as <-.
      cbn [p6a_tfl] in H5 |- *.
      destruct (TFf eaJ) as [zj|er] eqn:Ez; [|discriminate H5].
      destruct (p6a_tfl TFf l2J') as [zs'|er] eqn:Ezs; [|discriminate H5].
      injection H5 as <-.
      rewrite (Forall_inv HP (Forall_inv HE) a aJ ea eaJ zj Ea EaJ Eea EeaJ Ez).
      rewrite (IH (Forall_inv_tail HP) (Forall_inv_tail HE) l1' l1J' l2' l2J' zs'
                 El1 El1J El2 El2J Ezs).
      reflexivity.
  Qed.

  Lemma p6a_D : forall s, p6a_DP s.
  Proof.
    apply Proofs.sd_nat_gap_counit_ty.sdng8_term_ind.
    - intros v. unfold p6a_DP. intros HE.
      cbn [Spec.delta_inst_valid.ent_sort] in HE. discriminate HE.
    - intros g args IH. unfold p6a_DP. intros HE a aJ ea eaJ z Ha HaJ Hea HeaJ Hz.
      cbn [Spec.delta_inst_valid.ent_sort] in HE.
      assert (HF : Forall (fun u => ES u = Some None) args).
      { match type of HE with (if ?b then _ else _) = _ => destruct b eqn:Eb end;
          [|discriminate HE].
        apply Forall_forall. intros u Hu.
        pose proof (proj1 (forallb_forall _ _) Eb u Hu) as Hu'. cbv beta in Hu'.
        destruct (ES u) as [[?|]|]; first [reflexivity | discriminate Hu']. }
      rewrite p6a_aty_sym in Ha. rewrite p6a_aty_sym in HaJ.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ha) as [l1 [El1 Ha']].
      injection Ha' as <-.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HaJ) as [l1J [El1J HaJ']].
      injection HaJ' as <-.
      rewrite p6a_emb_sym in Hea. rewrite p6a_emb_sym in HeaJ.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hea) as [l2 [El2 Hea']].
      injection Hea' as <-.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HeaJ) as [l2J [El2J HeaJ']].
      injection HeaJ' as <-.
      rewrite p6a_tf_sym in Hz. rewrite p6a_tf_sym.
      destruct (p6a_tfl TFf l2J) as [zs|er] eqn:Ezs; [|discriminate Hz].
      injection Hz as <-.
      rewrite (p6a_D_list args IH HF l1 l1J l2 l2J zs El1 El1J El2 El2J Ezs).
      reflexivity.
    - intros b arg _. unfold p6a_DP. intros HE a aJ ea eaJ z Ha HaJ Hea HeaJ Hz.
      cbn [Spec.delta_inst_valid.ent_sort] in HE.
      destruct (Spec.delta_inst_valid.ent_sort En2_eq_dec Fk2_eq_dec Att2_eq_dec S fM arg)
        as [[e0|]|] eqn:Es; try discriminate HE.
      pose proof (p6a_path_end En2_eq_dec Fk2_eq_dec Att2_eq_dec S fM arg e0 Es) as Hpe.
      cbn [Spec.delta_inst.delta_att_y] in Ha, HaJ.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ha) as [yY [HyY Ha1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in Ha1.
      apply (proj1 (Proofs.base_talg.talg_att_value_spec_proof _ _ _ _ _ _ _ _ _ _ _ _))
        in Ha1.
      destruct Ha1 as [-> Hmem].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HaJ) as [yJ [HyJ HaJ1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in HaJ1.
      apply (proj1 (Proofs.base_talg.talg_att_value_spec_proof _ _ _ _ _ _ _ _ _ _ _ _))
        in HaJ1.
      destruct HaJ1 as [-> _].
      cbn [Spec.delta_inst.delta_embed] in Hea, HeaJ.
      injection Hea as <-. injection HeaJ as <-.
      cbn [Spec.base_transform.tf_apply] in Hz |- *.
      destruct (Spec.base_transform.tf_sk_img GdJ f (inr (yJ, b))) as [u|] eqn:Eu;
        [|discriminate Hz].
      injection Hz as <-.
      rewrite (Leaf (p6a_path arg) e0 yY yJ b u Hpe
                 (p6a_ax_path Fk2_eq_dec JY arg xY yY HyY)
                 (p6a_ax_path Fk2_eq_dec JJ arg xJ yJ HyJ) Hmem Eu).
      reflexivity.
    - intros k arg _. unfold p6a_DP. intros HE a aJ ea eaJ z Ha.
      cbn [Spec.delta_inst.delta_att_y] in Ha. discriminate Ha.
    - intros g0. destruct g0.
    - intros s0. destruct s0.
    - intros ob ty. unfold p6a_DP. intros _ a aJ ea eaJ z Ha HaJ Hea HeaJ Hz.
      cbn [Spec.delta_inst.delta_att_y] in Ha, HaJ.
      injection Ha as <-. injection HaJ as <-.
      cbn [Spec.delta_inst.delta_embed] in Hea, HeaJ.
      injection Hea as <-. injection HeaJ as <-.
      cbn [Spec.base_transform.tf_apply] in Hz |- *. injection Hz as <-. reflexivity.
  Qed.
End D6.

Print Assumptions p6a_D.
Print Assumptions p6a_rt.

Lemma pun6a_core_proof : pun6a_core.
Proof.
  unfold pun6a_core.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P YA T
    Henum Hset Hn1 Hn2 HJ Hf Hg HP HDI Hsrc Hdst HTg HTs
    en x' xJ e w u' rJ att ty v vJ em eJ z
    Hr HrJ Hat HxY HwY Hgr HxJ HrxJ Heq1 Hv HvJ Hem HeJ Hz.
  (* ---- settings (as in pun6_HB_fkeqs_proof) ---- *)
  pose proof HJ as (HschJ & _ & HdJ & HSJ & _ & HDJ).
  pose proof Hset as (HSs & _ & _ & HW & _ & _ & _ & _ & _ & Hpi).
  assert (HP' := HP). unfold Spec.pi_universal.pu_part in HP'.
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts _ _ _ _ _ _ _ _ _ _ _ _ _
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpi HP')
    as (_ & _ & HYT & _).
  destruct (Proofs.pi_repr.repr_ok_is_saturation_proof _ _ _ _ _ _ _ _ _ En2_eq_dec
              Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel _ tt t _ HYT) as [_ HSYi].
  pose proof (Proofs.pi_universal_nodup_yon1.pyo_sat_presents java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec En2_eq_dec dJ fuelJ JP JT HdJ HSJ) as (HN & _ & HC & _).
  pose proof (fun x1 x2 e1 e2 r1 r2 =>
    Proofs.pi_universal_nodup_yon3.pun_yon_J_rows_unique_proof _ _ _ _ _ _ _ _ _ _ _ _ _
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      M dJ fuelJ JP JT JA DJ x1 x2 e1 e2 r1 r2 HJ) as Y3.
  pose proof (fun u v H => Proofs.pu_eq_with_trans.pu_eq_with_symm_proof
    _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u v H) as EqS.
  pose proof (fun u v w => Proofs.pi_universal_nodup_s07.pun_s07_eqJ_trans java_tys
    obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec En2_eq_dec JP u v w) as EqT.
  pose proof (fun i u0 =>
    Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      i u0 HSYi) as HNFY.
  pose proof (fun i u0 =>
    Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      i u0 HSJ) as HNFJ.
  (* ---- the rows: x' and xJ at fM = M(en) ---- *)
  destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDI) Hr)
    as (_ & fM & x0 & HfM & Hx' & Er).
  assert (x0 = x') by congruence. subst x0.
  destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDJ) HrJ)
    as (_ & fM' & x1 & HfM' & HxJs & ErJ).
  assert (x1 = xJ) by congruence. subst x1.
  rewrite HfM in HfM'. injection HfM' as <-.
  pose proof (Proofs.pi_universal_nodup_s06_fkeqs.fk6_row_en En2_eq_dec JT xJ e fM rJ
                HN HxJs HxJ) as ->.
  (* ---- paths: w = p0(tt), u' = p0(g); u' has J row xJ ---- *)
  destruct (Proofs.pi_universal_nodup_yon1.pyo_yrow_paths java_tys obj_test cls_enum
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
              o t P x' fM w Hpi HP HxY) as (p0 & Ew & Hp0end).
  assert (Eu' : u' = Spec.pi_repr.fk_path p0 (Spec.base_term.t_gen g)).
  { rewrite Ew in Hgr.
    rewrite (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (Spec.base_term.t_gen g) p0
               (Spec.base_term.t_gen tt) (Spec.base_term.t_gen g) eq_refl) in Hgr.
    injection Hgr as <-. reflexivity. }
  assert (Ob' : Spec.base_collage.term_objs u' = []).
  { rewrite Eu', Proofs.pi_universal_nodup_s07.pun_s07_objs_path. reflexivity. }
  assert (Hpg : Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP
                  (Spec.base_term.t_gen g) t)
    by (apply Proofs.pi_universal_nodup_onto.pun_path_gen; exact Hg).
  assert (Hpu' : Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u' fM).
  { rewrite Eu'. eapply Proofs.pi_universal_nodup_yon1.pyo_path_fk_path;
      [exact Hpg|exact Hp0end]. }
  assert (He' : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP fM u').
  { eapply Proofs.pi_universal_nodup_yon1.pyo_path_en; [exact HschJ|exact Hpu']. }
  destruct (HC fM u' He') as (x0 & r0 & Hnf0 & Hrow0 & Hprov0).
  assert (Hq0 : Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                  En2_eq_dec JP [] u' r0).
  { eapply Proofs.pi_universal_nodup_yon1.pyo_provable_eq_with. exact Hprov0. }
  pose proof (Y3 x0 xJ fM fM r0 rJ Hrow0 HxJ (EqT r0 u' rJ Ob' (EqS u' r0 Hq0) Heq1)) as ->.
  pose proof (HNFY x' w HwY) as Hnfw.
  (* ---- D's labelled nulls are YA's ---- *)
  assert (Hsks : Spec.base_instance.inst_sks
                   (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))
                 = Spec.base_talg.talg_sks YA).
  { pose proof HDI as HD. unfold Spec.delta_inst.delta_inst in HD.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HD) as [rows [Er0 H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e7 [E7 H3]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e9 [E9 H4]].
    cbv beta zeta in H4. injection H4 as H4. rewrite <- H4. reflexivity. }
  (* ---- the leaves: T and f agree at y.b, y the rows a path reaches ---- *)
  assert (Leaf : forall p e0 yY yJ b u,
    Spec.delta_inst_valid.path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) fM p
      = Some e0 ->
    Spec.delta_inst_valid.tables_path Fk2_eq_dec (Spec.pi_inst.pp_ytab P) p x' = Some yY ->
    Spec.delta_inst_valid.tables_path Fk2_eq_dec JT p xJ = Some yJ ->
    (exists ty0, In (inr (yY, b), ty0) (Spec.base_talg.talg_sks YA)) ->
    Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec)
      f (inr (yJ, b)) = Some u ->
    Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
      T (inr (yY, b)) = Some u).
  { intros p e0 yY yJ b u Hpe HpY HpJ [ty0 Hin0] Hu.
    rewrite <- Hsks in Hin0.
    destruct (Proofs.eval_query_read.has_first
                (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) _ _ _ Hin0) as [ty1 Hm].
    destruct (HTs yY b ty1 Hm)
      as (e2 & w2 & u2' & x2 & rx2 & u2 & HyYr & Hw2 & Hgr2 & Hx2 & Hrx2 & Heq2 & _
          & Hfu2 & HTu2).
    enough (Ex2 : yJ = x2).
    { subst x2. rewrite Hfu2 in Hu. injection Hu as <-. exact HTu2. }
    destruct (Proofs.pi_universal_nodup_yon1.pyo_yrow_paths java_tys obj_test cls_enum
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
                o t P yY e2 w2 Hpi HP HyYr) as (p2 & Ew2 & _).
    assert (Eu'2 : u2' = Spec.pi_repr.fk_path p2 (Spec.base_term.t_gen g)).
    { rewrite Ew2 in Hgr2.
      rewrite (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (Spec.base_term.t_gen g) p2
                 (Spec.base_term.t_gen tt) (Spec.base_term.t_gen g) eq_refl) in Hgr2.
      injection Hgr2 as <-. reflexivity. }
    assert (Ob'2 : Spec.base_collage.term_objs u2' = []).
    { rewrite Eu'2, Proofs.pi_universal_nodup_s07.pun_s07_objs_path. reflexivity. }
    assert (HpeF : Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec
                     (Spec.base_mapping.map_dst M) fM p = Some e0).
    { rewrite <- Proofs.pi_universal_nodup_s06_fkeqs.fk6_path_end. exact Hpe. }
    assert (Hpu'' : Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP
                      (Spec.pi_repr.fk_path p u') e0).
    { eapply Proofs.pi_universal_nodup_yon1.pyo_path_fk_path; [exact Hpu'|exact HpeF]. }
    assert (He'' : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
                    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP e0
                    (Spec.pi_repr.fk_path p u')).
    { eapply Proofs.pi_universal_nodup_yon1.pyo_path_en; [exact HschJ|exact Hpu'']. }
    destruct (HC e0 _ He'') as (z0 & rz & Hnfz & Hrowz & Hprovz).
    rewrite (Proofs.pi_universal_nodup_s06_fkeqs.fk6_sat_nf_path Fk2_eq_dec GenJ_eq_dec JT
               p u' xJ yJ Hnf0 HpJ) in Hnfz.
    injection Hnfz as <-.
    assert (Hqz : Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
                    Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                    En2_eq_dec JP [] (Spec.pi_repr.fk_path p u') rz).
    { eapply Proofs.pi_universal_nodup_yon1.pyo_provable_eq_with. exact Hprovz. }
    assert (Hend : Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec
                     (Spec.base_mapping.map_dst M) t (p0 ++ p) = Some e0)
      by exact (Proofs.pi_universal_nodup_s06_fkeqs.fk6_path_end_app En2_eq_dec Fk2_eq_dec
                  _ p0 p t fM e0 Hp0end HpeF).
    assert (Hnf2 : Spec.base_talg.talg_nf Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                     (Spec.pi_inst.pp_ytab P)
                     (Spec.pi_repr.fk_path (p0 ++ p)
                        (@Spec.base_term.t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt))
                   = Some yY).
    { rewrite Proofs.pi_universal_nodup_s06_fkeqs.fk6_fk_path_app, <- Ew.
      exact (Proofs.pi_universal_nodup_s06_fkeqs.fk6_talg_nf_path Fk2_eq_dec
               Spec.pi_inst.pi_unit_eq_dec _ p w x' yY Hnfw HpY). }
    destruct (Proofs.pi_universal_nodup_yon2.pun_yon_nf_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size
                M IP o dJ fuelJ JP JT JA DJ (Spec.base_term.t_gen g) t P (p0 ++ p) e0 yY w2
                Hset HJ Hpg HP Hend Hnf2 Hw2) as (u1 & u3 & G1 & G2 & Heq12).
    rewrite Proofs.pi_universal_nodup_s06_fkeqs.fk6_fk_path_app in G1.
    rewrite (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (Spec.base_term.t_gen g) p
               _ _ (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (Spec.base_term.t_gen g) p0
                      (Spec.base_term.t_gen tt) (Spec.base_term.t_gen g) eq_refl)) in G1.
    injection G1 as <-. rewrite <- Eu' in Heq12.
    rewrite Hgr2 in G2. injection G2 as <-.
    assert (Ob'' : Spec.base_collage.term_objs (Spec.pi_repr.fk_path p u') = []).
    { rewrite Proofs.pi_universal_nodup_s07.pun_s07_objs_path. exact Ob'. }
    exact (Y3 yJ x2 e0 e2 rz rx2 Hrowz Hx2
      (EqT rz (Spec.pi_repr.fk_path p u') rx2 Ob'' (EqS _ rz Hqz)
         (EqT _ u2' rx2 Ob'2 Heq12 Heq2))). }
  (* ---- M's term for att, and the two values ---- *)
  assert (Hat1 : In (att, (en, ty)) (Spec.base_saturate.first_keys Att1_eq_dec
                   (Spec.base_schema.sch_atts (Spec.base_mapping.map_src M)))).
  { unfold Spec.base_talg.atts_from in Hat. apply in_map_iff in Hat.
    destruct Hat as ([a0 [e0 t0]] & E0 & H0). apply filter_In in H0.
    destruct H0 as [H0 H1]. cbn [fst snd] in E0, H1. injection E0 as -> ->.
    destruct (En1_eq_dec e0 en) as [->|_]; [exact H0|discriminate H1]. }
  destruct (Proofs.delta_comp_nested_finishes.dcn_A1 En1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec java_tys obj_test fk_var M HW
              (Spec.base_mapping.map_dst M) (fun _ _ => iff_refl _) (fun _ _ => iff_refl _)
              att en ty Hat1) as (fM0 & img & HfM0 & Himg & HEs).
  rewrite HfM in HfM0. injection HfM0 as <-.
  unfold Spec.delta_inst.delta_att in Hv, HvJ.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv) as [i1 [Ei1 Hv0]].
  apply Proofs.delta_inst_valid.dl_of_option_ok in Ei1.
  rewrite Himg in Ei1. injection Ei1 as <-. cbv beta in Hv0. cbn [snd] in Hv0.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HvJ) as [i2 [Ei2 HvJ0]].
  apply Proofs.delta_inst_valid.dl_of_option_ok in Ei2.
  rewrite Himg in Ei2. injection Ei2 as <-. cbv beta in HvJ0. cbn [snd] in HvJ0.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv0) as [a [Ha Hv1]].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv1) as [b [Hb Hv2]].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HvJ0) as [aJ [HaJ HvJ1]].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HvJ1) as [bJ [HbJ HvJ2]].
  pose proof (p6a_rt Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                Spec.base_talg.empty_set_eq_dec (Spec.pi_inst.pp_ytab P) YA HNFY
                (Spec.base_mapping.ai_term img) x' a b v Ha Hb Hv2) as ->.
  pose proof (p6a_rt Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec JT JA HNFJ
                (Spec.base_mapping.ai_term img) xJ aJ bJ vJ HaJ HbJ HvJ2) as ->.
  exact (p6a_D En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.base_talg.empty_set_eq_dec SkJ_eq_dec
           (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
           (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
           (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec)
           (Spec.base_mapping.map_dst M) fM (Spec.pi_inst.pp_ytab P) YA JT JA T f x' xJ Leaf
           (Spec.base_mapping.ai_term img) HEs a aJ em eJ z Ha HaJ Hem HeJ Hz).
Qed.

Print Assumptions pun6a_core_proof.

Lemma pun6_HB_atteqs_proof : Proofs.pi_universal_nodup_s06_parts.pun6_HB_atteqs.
Proof. exact (pun6a_reduce pun6a_core_proof). Qed.

Print Assumptions pun6_HB_atteqs_proof.
