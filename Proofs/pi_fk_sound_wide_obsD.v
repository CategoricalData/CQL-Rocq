(* pfsw_obs_D (route step 4, D side).
   From delta_pres_obs_eqs_prep_proof (2) at w = t_gen tt, the part's
   pi_prep (from pi_parts_by_prep_proof), and the sort of bl in D from
   lit_bridge_pu_eq / lit_provable_well_sorted / lit_bridge_pu_sort. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type.
From CqlCoq Require Spec.pi_fk_sound_wide Spec.pi_universal Spec.pi_inst
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_decide
  Spec.base_collage Spec.base_schema_check Spec.base_talg Spec.delta_inst
  Spec.pi_repr Spec.base_saturate Spec.delta_pres_obs_eqs Spec.sigma_pointwise
  Spec.pi_parts_by_prep.
From CqlCoq Require Proofs.pi_fk_sound_wide_obs Proofs.lit_bridge
  Proofs.pi_repr Proofs.delta_pres_obs_eqs Proofs.pi_parts_by_prep
  Proofs.pi_fk_target_sound Proofs.pi_inst Proofs.pi_fk_path_comp_reduce.

Set Warnings "-register-all".

(* y(t)'s generator tt has a row x of entity t. *)
Lemma pfsw_gen_row
    {V Ty En Sym Fk Att Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En Sym Fk Att unit Empty_set Obj
           (Spec.base_collage.collage V Ty En Sym Fk Att unit Empty_set Obj))
    (fuel : nat) (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (t : En) (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att unit Empty_set Obj) :
  Spec.pi_repr.repr_tables En_eq_dec Fk_eq_dec Spec.pi_inst.pi_unit_eq_dec d fuel S tt t
    = Spec.pi_repr.rr_ok T ->
  exists x,
    Spec.base_talg.talg_nf Fk_eq_dec Spec.pi_inst.pi_unit_eq_dec T
      (@t_gen V Ty Sym Fk Att unit Empty_set Obj tt) = Some x
    /\ In x (Spec.base_saturate.sat_en En_eq_dec T t).
Proof.
  intro H.
  destruct (Proofs.pi_repr.repr_gen_has_row_proof V Ty En Sym Fk Att unit Empty_set Obj
              En_eq_dec Fk_eq_dec Spec.pi_inst.pi_unit_eq_dec d fuel S tt t T H)
    as (x & tg & Hg & Hin).
  exists x. split; [exact Hg|].
  unfold Spec.base_saturate.sat_en.
  apply in_map_iff. exists (x, tg). split; [reflexivity|].
  unfold Spec.base_saturate.rows_of.
  apply in_map_iff. exists (x, (t, tg)). split; [reflexivity|].
  apply filter_In. split; [exact Hin|].
  cbn [fst snd]. destruct (En_eq_dec t t) as [_|n]; [reflexivity|exfalso; apply n; reflexivity].
Qed.

(* A side of an equation (context: one entity variable) that has a type
   sort is not entity-sorted. *)
Lemma pfsw_side_not_entity
    {V Ty Sym En Fk Att Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls)
    (ctxe : list (V * En))
    (s : term V Ty Sym Fk Att Empty_set Empty_set Obj) (ty : Ty) :
  has_sort obj_test D [] ctxe s (s_ty ty) ->
  Spec.base_saturate.sch_side_is_entity s = false.
Proof.
  intro H.
  destruct s as [y|f args|a arg|k arg|g|s0|o ty0]; cbn; try reflexivity.
  - inversion H; subst.
    match goal with Hm : maps_to [] _ _ |- _ =>
      destruct Hm as (l1 & l2 & Hl & _); destruct l1; discriminate Hl end.
  - inversion H.
Qed.

(* A provable-in-D equation (pu_eq_with, js = []) gives its left side a
   sort in D. *)
Lemma pfsw_D_sort
    {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> obj_verdict)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (a b : term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    En_eq_dec P [] a b ->
  exists s, Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    En_eq_dec P [] a = Some s.
Proof.
  intro H.
  assert (Hp : Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage P))
      (Spec.sigma_pointwise.lit_ok java_tys obj_test (Spec.base_instance.inst_sch P))
      [] a b).
  { apply (proj2 (Proofs.lit_bridge.lit_bridge_pu_eq_proof _ _ _ _ _ _ _ _ _ _
             java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
             Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P a b)).
    exists []. split; [constructor | exact H]. }
  destruct (Proofs.lit_bridge.lit_provable_well_sorted_proof _ _ _ _ _ _ _ _ _
              V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec En_eq_dec _ _ _ _ _ Hp) as (_ & s & Hs & _).
  exists s.
  apply (proj1 (Proofs.lit_bridge.lit_bridge_pu_sort_proof _ _ _ _ _ _ _ _ _ _
           java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
           Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P [] a s
           (Forall_nil _))).
  exact Hs.
Qed.

Lemma pfsw_obs_D_holds : Proofs.pi_fk_sound_wide_obs.pfsw_obs_D.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size
    M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen (ty & Hsl & _)
    P ll bl lr br HP HtL HeL HtR HeR.
  destruct Hset as (_ & Hwf2 & Hts & _ & _ & _ & _ & _ & _ & Hpi).
  unfold Spec.pi_universal.pu_part in HP.
  (* the part's pi_prep *)
  assert (Hprep : Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
            V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
            Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t
          = Spec.pi_inst.pi_ok (Spec.pi_inst.pp_ytab P,
              (Spec.pi_inst.pp_delta P, Spec.pi_inst.pp_plan P))).
  { apply Proofs.pi_fk_target_sound.pft_key_lookup_in in HP.
    apply in_map_iff in HP.
    destruct HP as (q & Hq & Hin0). injection Hq as Hen0 Hq. subst q.
    destruct (Proofs.pi_parts_by_prep.pi_parts_by_prep_proof _ _ _ _ _ _ _ _ _ _ _ _ _
                java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o Hpi) as [Hfix _].
    destruct (Proofs.pi_parts_by_prep.forall2_in_r _ _ _ Hfix P Hin0)
      as (t0 & _ & Ht0 & Hp0).
    rewrite <- Ht0 in Hp0. rewrite Hen0 in Hp0. exact Hp0. }
  (* the row of tt *)
  assert (Hrt : Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                  dY fuel (Spec.base_mapping.map_dst M) tt t
                = Spec.pi_repr.rr_ok (Spec.pi_inst.pp_ytab P)).
  { exact (Proofs.pi_fk_path_comp_reduce.pfc_prep_ytab _ _ _ _ _ _ _ _ _ _ _ _ _
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
             Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t _ _ _ Hprep). }
  destruct (pfsw_gen_row En2_eq_dec Fk2_eq_dec dY fuel _ t _ Hrt) as (x & Hnf & Hx).
  assert (Hne : Spec.base_saturate.sch_side_is_entity (Spec.base_schema.sch_eq_lhs e) = false).
  { exact (pfsw_side_not_entity obj_test _ _ _ ty Hsl). }
  destruct (proj2 (Proofs.delta_pres_obs_eqs.delta_pres_obs_eqs_prep_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t _ _ _
              Hwf2 Hts Hprep)
            e (@t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt) x Hin Hne Hnf
            (eq_rect_r (fun z => In x (Spec.base_saturate.sat_en En2_eq_dec _ z)) Hx Hen))
    as (l & r & HtL' & HtR' & a & b & HeL' & HeR' & Hpe).
  rewrite HtL in HtL'. injection HtL' as <-.
  rewrite HtR in HtR'. injection HtR' as <-.
  rewrite HeL in HeL'. injection HeL' as <-.
  rewrite HeR in HeR'. injection HeR' as <-.
  split.
  - exact (pfsw_D_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
             Att1_eq_dec _ _ Obj_eq_dec En1_eq_dec _ _ _ Hpe).
  - exact Hpe.
Qed.

Theorem pfsw_obs_D_proof : Proofs.pi_fk_sound_wide_obs.pfsw_obs_D.
Proof. exact pfsw_obs_D_holds. Qed.

Print Assumptions pfsw_obs_D_proof.
