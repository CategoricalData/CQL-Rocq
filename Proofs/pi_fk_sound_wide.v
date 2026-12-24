(* Proofs for pi_fk_sound_wide (piece pi-fk-sound-wide).

   pi_fk_sound_wide_proof is at the end, from pi_fk_path_comp_wide_proof,
   pfsw_obs_eval_side_proof (Proofs/pi_fk_sound_wide_evalside.v) and
   pfsw_obs_D_proof (Proofs/pi_fk_sound_wide_obsD.v). The steps:
   - pfsw_obs_case is reduced (Qed) in Proofs/pi_fk_sound_wide_obs.v to
       pfsw_obs_eval_side (route steps 1-3) and pfsw_obs_D (route step 4,
       the D-side equation); the transport D -> I (pfsw_obs_ref_eq_from)
       and the chaining are Qed.
       Assembly: pi_fk_sound_wide_of_parts_D: pi_fk_path_comp_wide ->
       pfsw_obs_eval_side -> pfsw_obs_D -> pi_fk_sound_wide (Qed).
   - The reduction (Qed, closed, no axioms):
       pi_fk_sound_wide_from: pi_fk_path_comp_wide -> pfsw_rows_unique
         -> pfsw_obs_case -> pi_fk_sound_wide
       Its path-equation half is the sibling's
       pi_fk_sound_from_parts (Proofs/pi_fk_sound.v) with the wide
       statements of pi_fk_path_comp_wide and of the observation case;
       U1 (pfs_ytab_eq_paths_proof, Qed in Proofs/pi_fk_sound.v) is reused.
   - Premise 1: pfsw_rows_unique_proof, via Proofs/pi_fk_sound_wide_uniq.v.
       Wide analogue of the sibling's pfs_rows_unique
       (Proofs/pi_fk_sound_uniq.v): two rows of one part with the same
       assignment and provably equal free-null images (wide: lit_provable,
       not pu_eqI) are the same row. Uses the lit_bridge facts
       (pu_decider_right gives d_not_equal excludes lit_provable too).
   - Premise 2: pi_fk_path_comp_wide (Proofs/pi_fk_path_comp_wide.v).
   - Premise 3: pfsw_obs_case, from the parts above.
   No Admitted, no Axiom, no Parameter, no Section Variable. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.pi_fk_sound_wide.
From CqlCoq Require Spec.pi_universal Spec.pi_inst Spec.pi_fk_path_comp
  Spec.pi_fk_path_comp_wide Spec.pi_fk_sound Spec.base_term Spec.base_schema
  Spec.base_saturate Spec.base_schema_check Spec.base_term_type
  Spec.base_transform Spec.base_mapping Spec.base_decide Spec.base_collage
  Spec.base_instance Spec.sigma_pointwise Spec.base_saturate_correct.
From CqlCoq Require Proofs.pi_fk_sound Proofs.pi_fk_sound_path Proofs.pi_fk_sound_wide_uniq
  Proofs.pi_fk_sound_wide_obs.
From CqlCoq Require Proofs.pi_fk_path_comp_wide Proofs.pi_fk_sound_wide_evalside
  Proofs.pi_fk_sound_wide_obsD.

(* ------------------------------------------------------------------ *)
(* Premise 1: rows of one part, wide reading.                         *)
(* ------------------------------------------------------------------ *)

(* Wide analogue of pi_fk_sound_uniq.v's pfs_rows_unique: the free-null
   images are provably equal (sigma_pointwise.v's lit_provable, on I's
   collage theory, empty context, accepted values) instead of pu_eqI. *)
Definition pfsw_rows_unique : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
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
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (m n : nat)
         (e e' : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj),
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI ->
    In P (Spec.pi_inst.po_parts o) ->
    nth_error (Spec.pi_inst.pp_elems P) m = Some e ->
    nth_error (Spec.pi_inst.pp_elems P) n = Some e' ->
    Spec.pi_inst.pe_assign e = Spec.pi_inst.pe_assign e' ->
    (forall g wa we,
       In g (Spec.pi_inst.pi_free _ _ _ _ _ _ _ _ (Spec.pi_inst.pp_plan P)) ->
       Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
         (Spec.pi_inst.pe_tf e) g = Some wa ->
       Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
         (Spec.pi_inst.pe_tf e') g = Some we ->
       exists v,
         Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
           (Spec.base_saturate_correct.col_theory
              (Spec.base_collage.inst_collage IP))
           (Spec.sigma_pointwise.lit_ok java_tys obj_test
              (Spec.base_instance.inst_sch IP))
           [] wa v
         /\ Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
              (Spec.base_saturate_correct.col_theory
                 (Spec.base_collage.inst_collage IP))
              (Spec.sigma_pointwise.lit_ok java_tys obj_test
                 (Spec.base_instance.inst_sch IP))
              [] we v) ->
    m = n.

Lemma pfsw_rows_unique_proof : pfsw_rows_unique.
Proof. exact @Proofs.pi_fk_sound_wide_uniq.pfsw_rows_unique_lemma. Qed.

Print Assumptions pfsw_rows_unique_proof.

(* ------------------------------------------------------------------ *)
(* Premise 3: the observation half, wide reading.                     *)
(* ------------------------------------------------------------------ *)

(* pfs_obs_case of Proofs/pi_fk_sound.v with the same hypotheses, and
   the conclusion pfsw_val_same (wide) in place of pu_val_same. *)
Definition pfsw_obs_case : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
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
         (fk_var : V)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (t : En2) (j : nat)
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
         (e : Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj),
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
    In e (Spec.base_schema.sch_eqs (Spec.base_mapping.map_dst M)) ->
    Spec.base_schema.sch_eq_en e = t ->
    (exists ty,
       Spec.base_schema_check.sch_has_sort java_tys obj_test
         (Spec.base_mapping.map_dst M) e (Spec.base_schema.sch_eq_lhs e)
         (Spec.base_term_type.s_ty ty)
       /\ Spec.base_schema_check.sch_has_sort java_tys obj_test
            (Spec.base_mapping.map_dst M) e (Spec.base_schema.sch_eq_rhs e)
            (Spec.base_term_type.s_ty ty)) ->
    exists a b,
      Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o
        (Spec.base_schema.sch_eq_var e) (t, j)
        (Spec.base_schema.sch_eq_lhs e) = Spec.pi_universal.pu_ok a
      /\ Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o
           (Spec.base_schema.sch_eq_var e) (t, j)
           (Spec.base_schema.sch_eq_rhs e) = Spec.pi_universal.pu_ok b
      /\ Spec.pi_fk_sound_wide.pfsw_val_same java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec IP a b.

(* ------------------------------------------------------------------ *)
(* The reduction (Qed, closed, given the three premises above).        *)
(* ------------------------------------------------------------------ *)

(* Copy of Proofs/pi_fk_sound.v's pi_fk_sound_from_parts. Differences:
   pi_fk_path_comp_wide for pi_fk_path_comp; pfsw_rows_unique for
   pfs_rows_unique; pfsw_obs_case for pfs_obs_case; the goal is
   pi_fk_sound_wide; U1 is Proofs.pi_fk_sound.pfs_ytab_eq_paths_proof. *)
Theorem pi_fk_sound_wide_from :
  Spec.pi_fk_path_comp_wide.pi_fk_path_comp_wide ->
  pfsw_rows_unique ->
  pfsw_obs_case ->
  Spec.pi_fk_sound_wide.pi_fk_sound_wide.
Proof.
  intros Hpfc Hru Hobs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size
    M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen.
  pose proof Hset as Hset'.
  destruct Hset' as (_ & Hwf2 & _ & _ & _ & _ & _ & HdI & _ & Hpi).
  destruct Hwf2 as (_ & _ & _ & _ & _ & Heqs).
  destruct (Heqs e Hin) as (_ & s & Hl & Hr).
  destruct s as [ty | en].
  { exact (Hobs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
             cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
             dI dY fuel size M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen
             (ex_intro _ ty (conj Hl Hr))). }
  unfold Spec.base_schema_check.sch_has_sort, Spec.base_schema_check.eq_ctxt,
    Spec.base_schema_check.eq_ctxe in Hl, Hr.
  rewrite Hen in Hl, Hr.
  destruct (Proofs.pi_fk_sound_path.pfs_classify _ _ _ _ _ _ _ _ V_eq_dec En2_eq_dec
              Fk2_eq_dec java_tys obj_test _ _ _ _ _ Hl) as (ks1 & Hf1 & He1).
  destruct (Proofs.pi_fk_sound_path.pfs_classify _ _ _ _ _ _ _ _ V_eq_dec En2_eq_dec
              Fk2_eq_dec java_tys obj_test _ _ _ _ _ Hr) as (ks2 & Hf2 & He2).
  destruct (Hpfc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
              cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
              dI dY fuel size M IP o t j alpha _ _ ks1 en Hset Hnd1 Hrow Hf1 He1)
    as (j1 & beta1 & P & P1 & a1 & want1 &
        Hev1 & Hrow1 & HP & HP1 & Ha1 & Hass1 & Hw1 & Hwv1).
  destruct (Hpfc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
              cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
              dI dY fuel size M IP o t j alpha _ _ ks2 en Hset Hnd1 Hrow Hf2 He2)
    as (j2 & beta2 & Q & Q1 & a2 & want2 &
        Hev2 & Hrow2 & HQ & HQ1 & Ha2 & Hass2 & Hw2 & Hwv2).
  rewrite HP in HQ. injection HQ as <-.
  rewrite HP1 in HQ1. injection HQ1 as <-.
  pose proof (Proofs.pi_fk_sound.pfs_ytab_eq_paths_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
              cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
              dI dY fuel size M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen
              ks1 ks2 en P P1 Hf1 Hf2 He1 He2 HP HP1) as Hrows.
  (* The two precomposites agree. *)
  assert (Hpa : Spec.pi_fk_path_comp.pfc_pre_assign En1_eq_dec Fk2_eq_dec P P1 ks1 alpha
                = Spec.pi_fk_path_comp.pfc_pre_assign En1_eq_dec Fk2_eq_dec P P1 ks2 alpha).
  { unfold Spec.pi_fk_path_comp.pfc_pre_assign.
    apply Proofs.pi_fk_sound_path.pfs_omap_ext. intro gp. cbv beta.
    rewrite (Hrows (snd (fst gp))). reflexivity. }
  assert (Hpw : Spec.pi_fk_path_comp.pfc_pre_want Fk2_eq_dec Att2_eq_dec P P1 ks1 alpha
                = Spec.pi_fk_path_comp.pfc_pre_want Fk2_eq_dec Att2_eq_dec P P1 ks2 alpha).
  { unfold Spec.pi_fk_path_comp.pfc_pre_want.
    apply Proofs.pi_fk_sound_path.pfs_omap_ext. intros [g0 | [x' att]].
    - destruct g0.
    - cbv beta iota. rewrite (Hrows x'). reflexivity. }
  rewrite Hpa, Ha2 in Ha1. injection Ha1 as Ha12.
  rewrite Hpw, Hw2 in Hw1. injection Hw1 as Hw12. subst want2.
  (* Rows of the part P1. *)
  assert (HinP1 : In P1 (Spec.pi_inst.po_parts o)).
  { unfold Spec.pi_universal.pu_part in HP1.
    apply Proofs.pi_fk_sound.pfs_key_lookup_in in HP1. apply in_map_iff in HP1.
    destruct HP1 as (q & Hq & Hq'). injection Hq as _ <-. exact Hq'. }
  assert (Hn1 : nth_error (Spec.pi_inst.pp_elems P1) j1 = Some beta1).
  { unfold Spec.pi_universal.pu_row in Hrow1. cbn [fst snd] in Hrow1.
    rewrite HP1 in Hrow1. exact Hrow1. }
  assert (Hn2 : nth_error (Spec.pi_inst.pp_elems P1) j2 = Some beta2).
  { unfold Spec.pi_universal.pu_row in Hrow2. cbn [fst snd] in Hrow2.
    rewrite HP1 in Hrow2. exact Hrow2. }
  assert (Hj : j1 = j2).
  { apply (Hru _ _ _ _ _ _ _ _ _ _ _ _ _
             java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
             Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P1 j1 j2 beta1 beta2
             Hpi Hnd2 HdI HinP1 Hn1 Hn2).
    - rewrite Hass1, Hass2. symmetry. exact Ha12.
    - intros g wa we Hg Hga Hge.
      assert (Hex : exists v, In (g, v) want1).
      { eapply Proofs.pi_fk_sound_path.pfs_omap_fst; [| exact Hw2 | exact Hg].
        intros [g0 | [x' att]] b Hb.
        - destruct g0.
        - cbv beta iota in Hb.
          destruct (Spec.pi_fk_path_comp.pfc_path_row Fk2_eq_dec P P1 ks2 x');
            [| discriminate Hb].
          destruct (Spec.base_transform.tf_sk_img
                      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                      (Spec.pi_inst.pe_tf alpha) _); [| discriminate Hb].
          injection Hb as <-. reflexivity. }
      destruct Hex as (v & Hv).
      destruct (Hwv1 g v Hv) as (w1 & Hi1 & Hq1).
      destruct (Hwv2 g v Hv) as (w2 & Hi2 & Hq2).
      rewrite Hga in Hi1. injection Hi1 as <-.
      rewrite Hge in Hi2. injection Hi2 as <-.
      exists v. split; assumption. }
  subst j2.
  exists (Spec.pi_universal.pv_row (en, j1)), (Spec.pi_universal.pv_row (en, j1)).
  split; [exact Hev1 |]. split; [exact Hev2 |]. reflexivity.
Qed.

Print Assumptions pi_fk_sound_wide_from.

(* pi_fk_sound_wide_proof, at the end of the file, is
   pi_fk_sound_wide_from applied to pi_fk_path_comp_wide_proof,
   pfsw_rows_unique_proof and a proof of pfsw_obs_case built below. *)

(* ------------------------------------------------------------------ *)
(* Premise 3 reduced (Proofs/pi_fk_sound_wide_obs.v).                *)
(* ------------------------------------------------------------------ *)

Lemma pfsw_obs_case_of_parts :
  Proofs.pi_fk_sound_wide_obs.pfsw_obs_eval_side ->
  Proofs.pi_fk_sound_wide_obs.pfsw_obs_ref_eq ->
  pfsw_obs_case.
Proof.
  intros H1 H2. exact (Proofs.pi_fk_sound_wide_obs.pfsw_obs_case_from H1 H2).
Qed.

Print Assumptions pfsw_obs_case_of_parts.

(* The whole theorem from the three facts. *)
Theorem pi_fk_sound_wide_of_parts :
  Spec.pi_fk_path_comp_wide.pi_fk_path_comp_wide ->
  Proofs.pi_fk_sound_wide_obs.pfsw_obs_eval_side ->
  Proofs.pi_fk_sound_wide_obs.pfsw_obs_ref_eq ->
  Spec.pi_fk_sound_wide.pi_fk_sound_wide.
Proof.
  intros Hpfc H1 H2.
  exact (pi_fk_sound_wide_from Hpfc pfsw_rows_unique_proof
           (pfsw_obs_case_of_parts H1 H2)).
Qed.

Print Assumptions pi_fk_sound_wide_of_parts.

(* The same assembly with step 4 reduced to its D-side fact. *)
Theorem pi_fk_sound_wide_of_parts_D :
  Spec.pi_fk_path_comp_wide.pi_fk_path_comp_wide ->
  Proofs.pi_fk_sound_wide_obs.pfsw_obs_eval_side ->
  Proofs.pi_fk_sound_wide_obs.pfsw_obs_D ->
  Spec.pi_fk_sound_wide.pi_fk_sound_wide.
Proof.
  intros Hpfc H1 HD.
  exact (pi_fk_sound_wide_of_parts Hpfc H1
           (Proofs.pi_fk_sound_wide_obs.pfsw_obs_ref_eq_from HD)).
Qed.

Print Assumptions pi_fk_sound_wide_of_parts_D.

Theorem pi_fk_sound_wide_proof : pi_fk_sound_wide.
Proof.
  exact (pi_fk_sound_wide_of_parts_D
    Proofs.pi_fk_path_comp_wide.pi_fk_path_comp_wide_proof
    Proofs.pi_fk_sound_wide_evalside.pfsw_obs_eval_side_proof
    Proofs.pi_fk_sound_wide_obsD.pfsw_obs_D_proof).
Qed.

Print Assumptions pi_fk_sound_wide_proof.
