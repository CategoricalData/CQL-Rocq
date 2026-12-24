(* sd-universal reduction, in its own file so that the gap files can
   import it.

   sd_universal_from_sigma, sd_universal_from_delta and
   sd_universal are reduced (Qed) to the two named gaps below,
   sdu_gap_fs_tail and sdu_gap_fd_tail.  Both gaps are proved
   (Proofs/sd_univ_gap_fs.v and Proofs/sd_universal.v), and the _proof
   terms of the three statements are in Proofs/sd_universal.v.

   What the reduction discharges: the unit u (both directions), the
   counit k at J (both directions), and delta_M(g) (from_sigma).  Each
   gap keeps every hypothesis of the statement and adds the runs this
   file proves finish; it asks for the remaining runs and the round-trip
   equality. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform
  Spec.delta_inst Spec.sigma_tables Spec.sd_unit
  Spec.sigma_pres Spec.sigma_trans Spec.base_translate Spec.sd_counit.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_saturate_correct
  Spec.sd_natural Spec.delta_trans Spec.talg_gens_exact Spec.sat_repr_total
  Spec.sigma_sat_presents Spec.delta_inst_valid Spec.sd_universal.
From CqlCoq Require Proofs.sigma_tables Proofs.sigma_trans Proofs.sigma_pres
  Proofs.delta_functor Proofs.delta_inst_valid Proofs.sat_repr_total
  Proofs.sigma_sat_presents Proofs.talg_gens_exact
  Proofs.sd_triangles Proofs.sd_natural Proofs.sd_nat_gap_dt_finishes.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The counit at any J finishes once Delta_M(J) and Sigma_M(Delta_M J) *)
(* do (generalises sdt_l_counit_gens / _sks of Proofs/sd_triangles.v). *)
(* ------------------------------------------------------------------ *)

Lemma sdu_counit_exists {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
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
    (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
    (D : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
    (s2 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
            (Spec.delta_inst.delta_row En1)
            (Spec.base_talg.talg_gen Sk Att2) Obj)
    (sc : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
    (Z : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj) :
  Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec sc Z JT
  = Spec.base_talg.ta_ok JA ->
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M JT JA = Spec.delta_inst.dl_ok D ->
  Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
    (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
    Obj_eq_dec dv d fuel M (Spec.delta_inst.dlo_pres D)
    = Spec.sigma_tables.sgt_ok s2 ->
  exists k,
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv d fuel M JP JT JA = Spec.sd_counit.sdr_ok k.
Proof.
  intros HA HD Hs2.
  assert (Hn2 :
    map fst (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s2))
      = map fst (Spec.delta_inst.dlo_rows D) /\
    Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s2)
      = Spec.base_talg.talg_sks JA).
  { destruct (Proofs.delta_functor.df_delta_inst_pres
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ D HD)
      as [EKg EKs].
    rewrite <- EKg, <- EKs.
    exact (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
             Att1_eq_dec M (Spec.delta_inst.dlo_pres D) _
             (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                Obj_eq_dec dv d fuel M (Spec.delta_inst.dlo_pres D) s2 Hs2)). }
  assert (HG : forall p, In p (Spec.base_instance.inst_gens
                      (Spec.sigma_tables.sgt_out_pres s2)) ->
      exists t, Spec.base_saturate.sat_repr JT (snd (fst p)) = Some t).
  { intros [r e2] Hin. cbn [fst].
    destruct Hn2 as [Hg2 _].
    assert (Hr : In r (map fst (Spec.delta_inst.dlo_rows D))).
    { rewrite <- Hg2. apply in_map_iff. exists (r, e2). split; [reflexivity|exact Hin]. }
    apply in_map_iff in Hr. destruct Hr as [[r' en] [Er Hrin]]. cbn [fst] in Er. subst r'.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ D r en HD) Hrin)
      as [_ [en2 [x [_ [Hx Er]]]]].
    subst r. cbn [snd].
    exact (Proofs.sat_repr_total.sat_repr_total_proof _ _ _ _ _ _ _ _ _ _ _ _ _ Hx). }
  assert (HS : forall p, In p (Spec.base_instance.inst_sks
                      (Spec.sigma_tables.sgt_out_pres s2)) ->
      (exists s, fst p = inl s) \/
      (exists x a t, fst p = inr (x, a) /\
         Spec.base_saturate.sat_repr JT x = Some t)).
  { intros [y ty] Hin. cbn [fst].
    destruct Hn2 as [_ Hk2]. rewrite Hk2 in Hin.
    destruct (Proofs.talg_gens_exact.talg_of_gens_exact_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA) as [Hdecl _].
    pose proof (Hdecl y ty Hin) as Hy.
    destruct y as [s|[x a]].
    - left. exists s. reflexivity.
    - right. unfold Spec.talg_gens_exact.talg_gen_declared in Hy.
      destruct Hy as [en [_ [Hx _]]].
      destruct (Proofs.sat_repr_total.sat_repr_total_proof
                  _ _ _ _ _ _ _ _ _ _ _ _ _ Hx) as [t0 Ht0].
      exists x, a, t0. split; [reflexivity|exact Ht0]. }
  destruct (Proofs.sd_triangles.sdt_counit_finishes V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              dv d fuel M JP JT JA D s2 HD Hs2 HG HS) as [k [Hk _]].
  exists k. exact Hk.
Qed.

(* ------------------------------------------------------------------ *)
(* The two gaps.  Each keeps all hypotheses of the statement    *)
(* (copied verbatim) and adds the runs proved to finish below.         *)
(* ------------------------------------------------------------------ *)

(* sdu_gap_fs_tail: given the unit u at I, delta_M(g) and the counit k
   at J (all proved to finish, see sd_universal_from_sigma_from), the
   composite f = u; delta_M(g) exists, sigma_M(f) finishes, the
   composite g' = sigma_M(f); k exists, and g' is g. *)
Definition sdu_gap_fs_tail : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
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
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (* equality of the middle presentation of unit(I); delta_M(g):
            delta_M(sigma_M(I)) *)
         (PresDS_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen Sk Att2) Obj,
              {P = Q} + {P <> Q})
         (* equality of the middle presentation of sigma_M(f); counit(J):
            sigma_M(delta_M(J)) *)
         (PresSD_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen SkJ Att2) Obj,
              {P = Q} + {P <> Q})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (* J's own decider and step limit *)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ
                    Obj))
         (fuelJ : nat)
         (* block A: sigma_M(I) *)
         (oA : Spec.base_diverge_guard.diverge_opts)
         (dA : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelA : nat)
         (* block B: sigma_M(delta_M(J)) *)
         (oB : Spec.base_diverge_guard.diverge_opts)
         (dB : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen SkJ Att2) Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen SkJ Att2) Obj))
         (fuelB : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ
                 Obj)
         (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
         (D : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
         (s1 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 Gen Sk Obj)
         (K : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (s2 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen SkJ Att2) Obj)
         (g : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen Sk
                GenJ SkJ Obj),
    (* M is a schema mapping S -> T that respects S's equations *)
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    (* I is an instance presentation on S, J one on T *)
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_src M) I ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_dst M) J ->
    (* all deciders answer rightly *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
      dJ ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dA ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec En2_eq_dec dB ->
    (* J's tables and type algebra *)
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec GenJ_eq_dec
      dJ fuelJ J
    = Spec.base_saturate.run_ok JT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch J) (Spec.base_collage.inst_collage J) JT
    = Spec.base_talg.ta_ok JA ->
    (* D = delta_M(J), on J's tables and type algebra *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      M JT JA
    = Spec.delta_inst.dl_ok D ->
    (* sigma_M(I) finishes, with block A *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I
    = Spec.sigma_tables.sgt_ok s1 ->
    (* K = delta_M(sigma_M(I)), on the tables and type algebra s1 built *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M (Spec.sigma_tables.sgt_out_tables s1)
      (Spec.sigma_tables.sgt_out_talg s1)
    = Spec.delta_inst.dl_ok K ->
    (* sigma_M(delta_M(J)) finishes, with block B *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec oB dB fuelB M (Spec.delta_inst.dlo_pres D)
    = Spec.sigma_tables.sgt_ok s2 ->
    (* g is a transform sigma_M(I) -> J *)
    Spec.base_transform.tf_src g = Spec.sigma_tables.sgt_out_pres s1 ->
    Spec.base_transform.tf_dst g = J ->
    Spec.sd_natural.sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec g ->
    forall u dg k,
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M I
      = Spec.sd_unit.sdu_ok u ->
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables s1)
        (Spec.sigma_tables.sgt_out_talg s1)
        JT JA
      = Spec.delta_trans.dtr_ok dg ->
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
        SkJ_eq_dec Obj_eq_dec oB dB fuelB M J JT JA
      = Spec.sd_counit.sdr_ok k ->
    exists f sf g',
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        PresDS_eq_dec
        (Spec.sd_unit.sdu_out_trans u) (Spec.delta_trans.dto_trans dg)
      = inl f /\
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf /\
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g' /\
      Spec.sd_natural.tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        En2_eq_dec g' g.

(* sdu_gap_fd_tail: given the unit u at I and the counit k at J (both
   proved to finish, see sd_universal_from_delta_from), sigma_M(f)
   finishes, the composite g = sigma_M(f); k exists, delta_M(g)
   finishes, the composite f' = u; delta_M(g) exists, and f' is f. *)
Definition sdu_gap_fd_tail : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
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
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (* equality of the middle presentation of unit(I); delta_M(g):
            delta_M(sigma_M(I)) *)
         (PresDS_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen Sk Att2) Obj,
              {P = Q} + {P <> Q})
         (* equality of the middle presentation of sigma_M(f); counit(J):
            sigma_M(delta_M(J)) *)
         (PresSD_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen SkJ Att2) Obj,
              {P = Q} + {P <> Q})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (* J's own decider and step limit *)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ
                    Obj))
         (fuelJ : nat)
         (* block A: sigma_M(I) *)
         (oA : Spec.base_diverge_guard.diverge_opts)
         (dA : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelA : nat)
         (* block B: sigma_M(delta_M(J)) *)
         (oB : Spec.base_diverge_guard.diverge_opts)
         (dB : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen SkJ Att2) Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen SkJ Att2) Obj))
         (fuelB : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ
                 Obj)
         (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
         (D : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
         (s1 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 Gen Sk Obj)
         (K : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (s2 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen SkJ Att2) Obj)
         (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen Sk
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen SkJ Att2) Obj),
    (* M is a schema mapping S -> T that respects S's equations *)
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    (* I is an instance presentation on S, J one on T *)
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_src M) I ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_dst M) J ->
    (* all deciders answer rightly *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
      dJ ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dA ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec En2_eq_dec dB ->
    (* J's tables and type algebra *)
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec GenJ_eq_dec
      dJ fuelJ J
    = Spec.base_saturate.run_ok JT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch J) (Spec.base_collage.inst_collage J) JT
    = Spec.base_talg.ta_ok JA ->
    (* D = delta_M(J), on J's tables and type algebra *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      M JT JA
    = Spec.delta_inst.dl_ok D ->
    (* sigma_M(I) finishes, with block A *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I
    = Spec.sigma_tables.sgt_ok s1 ->
    (* K = delta_M(sigma_M(I)), on the tables and type algebra s1 built *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M (Spec.sigma_tables.sgt_out_tables s1)
      (Spec.sigma_tables.sgt_out_talg s1)
    = Spec.delta_inst.dl_ok K ->
    (* sigma_M(delta_M(J)) finishes, with block B *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec oB dB fuelB M (Spec.delta_inst.dlo_pres D)
    = Spec.sigma_tables.sgt_ok s2 ->
    (* f is a transform I -> delta_M(J) *)
    Spec.base_transform.tf_src f = I ->
    Spec.base_transform.tf_dst f = Spec.delta_inst.dlo_pres D ->
    Spec.sd_natural.sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec En1_eq_dec f ->
    forall u k,
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M I
      = Spec.sd_unit.sdu_ok u ->
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
        SkJ_eq_dec Obj_eq_dec oB dB fuelB M J JT JA
      = Spec.sd_counit.sdr_ok k ->
    exists sf g dg f',
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf /\
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g /\
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src sf))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src sf))
        JT JA
      = Spec.delta_trans.dtr_ok dg /\
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        PresDS_eq_dec
        (Spec.sd_unit.sdu_out_trans u) (Spec.delta_trans.dto_trans dg)
      = inl f' /\
      Spec.sd_natural.tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec En1_eq_dec f' f.

(* ------------------------------------------------------------------ *)
(* The reductions.                                                     *)
(* ------------------------------------------------------------------ *)

Lemma sd_universal_from_sigma_from :
  sdu_gap_fs_tail -> Spec.sd_universal.sd_universal_from_sigma.
Proof.
  intros Gap. unfold Spec.sd_universal.sd_universal_from_sigma.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 g
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hgs Hgd Hgv.
  (* the unit *)
  destruct (Proofs.sd_triangles.sd_unit_after_sigma V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              oA dA fuelA M I s1 K Hs1 HK) as [u Hu].
  (* the counit at J *)
  destruct (sdu_counit_exists V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              GenJ_eq_dec SkJ_eq_dec Obj_eq_dec oB dB fuelB M J JT JA D s2
              _ _ HJA HD Hs2) as [k Hk].
  (* delta_M(g) *)
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hs1)
    as [Hsp [Ecol [_ [_ Htalg]]]].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M I (Spec.sigma_tables.sgt_out_pres s1)) Hsp)
    as [EPsch _].
  assert (Hdg : exists dg,
    Spec.delta_trans.delta_trans
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M g
      (Spec.sigma_tables.sgt_out_tables s1)
      (Spec.sigma_tables.sgt_out_talg s1) JT JA
    = Spec.delta_trans.dtr_ok dg).
  { eapply (Proofs.sd_nat_gap_dt_finishes.sdg_dt_finishes_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              GenJ_eq_dec SkJ_eq_dec Obj_eq_dec java_tys obj_test fk_var
              M g (Spec.sigma_tables.sgt_out_tables s1)
              (Spec.sigma_tables.sgt_out_talg s1) JT JA
              (Spec.sigma_tables.sgt_out_col s1)
              (Spec.base_collage.inst_collage J) K D HM).
    - rewrite Hgs. exact EPsch.
    - rewrite Hgd. exact (proj1 HJon).
    - rewrite Hgs.
      exact (Proofs.sigma_sat_presents.sigma_sat_presents_proof
               _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
               oA dA fuelA M I s1 HdA Hs1).
    - rewrite Hgd.
      exact (Proofs.sd_natural.sdn_presents_of_saturate
               _ _ _ _ _ _ _ _ _ _ _ _ _ HdJ HJT).
    - exact Hgv.
    - right. rewrite Hgs. exact Ecol.
    - left. rewrite Hgd. reflexivity.
    - exact Htalg.
    - rewrite <- (proj1 HJon). exact HJA.
    - exact HK.
    - exact HD. }
  destruct Hdg as [dg Hdg].
  destruct (Gap V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 g
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hgs Hgd Hgv
    u dg k Hu Hdg Hk) as [f [sf [g' [Hf [Hsf [Hg' Hsame]]]]]].
  exists u, dg, f, sf, k, g'.
  exact (conj Hu (conj Hdg (conj Hf (conj Hsf (conj Hk (conj Hg' Hsame)))))).
Qed.

Lemma sd_universal_from_delta_from :
  sdu_gap_fd_tail -> Spec.sd_universal.sd_universal_from_delta.
Proof.
  intros Gap. unfold Spec.sd_universal.sd_universal_from_delta.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hfs Hfd Hfv.
  destruct (Proofs.sd_triangles.sd_unit_after_sigma V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              oA dA fuelA M I s1 K Hs1 HK) as [u Hu].
  destruct (sdu_counit_exists V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              GenJ_eq_dec SkJ_eq_dec Obj_eq_dec oB dB fuelB M J JT JA D s2
              _ _ HJA HD Hs2) as [k Hk].
  destruct (Gap V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hfs Hfd Hfv
    u k Hu Hk) as [sf [g [dg [f' [Hsf [Hg [Hdg [Hf' Hsame]]]]]]]].
  exists sf, k, g, u, dg, f'.
  exact (conj Hsf (conj Hk (conj Hg (conj Hu (conj Hdg (conj Hf' Hsame)))))).
Qed.

Lemma sd_universal_from :
  sdu_gap_fs_tail -> sdu_gap_fd_tail -> Spec.sd_universal.sd_universal.
Proof.
  intros G1 G2. split.
  - exact (sd_universal_from_sigma_from G1).
  - exact (sd_universal_from_delta_from G2).
Qed.
