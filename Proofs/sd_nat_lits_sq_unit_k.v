(* sd-natural (lits), repair r1: copy of
   Proofs/sd_nat_lits_sq_unit.v with G1L, G2L, G3L replaced by their K
   forms (Proofs/sd_nat_lits_wk.v).  Changed: the three gap Variables,
   sdnl_us_sigma_valid (now sdnl_tf_valid_lits_K (sdnl_M_lits M)), the K
   argument at the Gdt and Gtn calls, and the final lemma.  Everything
   else is the original text.
   Original header follows.
   sd-natural (lits): the unit square with literals declared.
   Proves Proofs.sd_nat_lits_sq_iface.sdnl_unit_from.  A port of
   Section UnitSquare of Proofs/sd_natural.v (generic sections reused by
   import).  G3L (sdnl_gap_sigma_valid) is used in exactly one place:
   sdnl_us_sigma_valid.  Conjuncts of sdn_tf_valid_lits (sto_trans s)
   really used by the rest: ONLY the first one (G1L's hypothesis, which
   it passes on) -- see the note. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_free Spec.base_decide_sound
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_diverge_guard
  Spec.base_transform Spec.base_transform_id_comp Spec.base_transform_check
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_mapping_check
  Spec.base_instance_check Spec.base_mapping_eqs Spec.delta_inst
  Spec.sigma_tables Spec.sigma_trans Spec.delta_trans Spec.sd_unit
  Spec.sd_counit Spec.sd_natural.
From CqlCoq Require Proofs.sd_unit Proofs.sd_counit Proofs.sigma_trans
  Proofs.delta_functor Proofs.sd_gaps Proofs.sigma_tables
  Proofs.sigma_sat_presents Proofs.sigma_pres Proofs.delta_inst_valid
  Proofs.sigma_pointwise Proofs.base_talg Proofs.base_transform_id_comp
  Proofs.sigma_types_if_eqs Proofs.base_saturate_correct.
From CqlCoq Require Import Proofs.sd_base.
From CqlCoq Require Proofs.declare_monotone Spec.declare_monotone Proofs.sd_natural Proofs.sd_nat_lits_sq_iface
  Proofs.sd_nat_lits_wk Proofs.sd_nat_lits_sq_iface_k
  Proofs.sd_nat_lits_gaps Proofs.sd_nat_lits_g5 Proofs.sd_nat_lits_bridge
  Proofs.sd_univ_lits_entity Spec.sd_natural_lits Spec.map_respects_lits
  Spec.pi_universal.
Import Proofs.sd_natural.

Set Warnings "-register-all".

(* pu_sort_with at an entity sort is the plain sort. *)
Lemma sdnl_pu_ent {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) t en :
  Spec.pi_universal.pu_sort_with java_tys obj_test Vd Tyd Symd Fkd Attd Gend
    Skd Objd End P [] t = Some (inr en) ->
  Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd
    End P en t.
Proof.
  intro Hv. unfold Spec.pi_universal.pu_sort_with in Hv.
  exact (Proofs.sd_univ_lits_entity.sdule_pu_ent Vd Tyd Symd Fkd Attd
           Gend Skd Objd End Cls java_tys obj_test _ _ _ _ _ _ Hv).
Qed.

(* pu_eq_with is symmetric (the declared values of [u;v] and [v;u] agree). *)
Lemma sdnl_eq_with_sym {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) u v :
  Spec.pi_universal.pu_eq_with java_tys obj_test Vd Tyd Symd Fkd Attd Gend
    Skd Objd End P [] u v ->
  Spec.pi_universal.pu_eq_with java_tys obj_test Vd Tyd Symd Fkd Attd Gend
    Skd Objd End P [] v u.
Proof.
  intro H. unfold Spec.pi_universal.pu_eq_with in *.
  apply Spec.base_decide_sound.pv_symm.
  pose proof Proofs.declare_monotone.declare_monotone_th_with_provable_proof
    as TH.
  unfold Spec.declare_monotone.declare_monotone_th_with_provable in TH.
  refine (TH _ _ _ _ _ _ _ _ _ _ java_tys obj_test Vd Tyd Symd Fkd Attd Gend
    Skd Objd End P [] [] [u; v] [v; u] [] u v _ H).
  unfold Spec.declare_monotone.dm_declared, Spec.pi_universal.pu_term_values.
  intros x Hx. apply in_app_iff in Hx. apply in_app_iff.
  destruct Hx as [Hx|Hx]; [left; exact Hx|right].
  apply filter_In in Hx. apply filter_In. destruct Hx as [Hx Hf].
  split; [|exact Hf].
  apply in_flat_map in Hx. destruct Hx as [t [Ht Hx]].
  apply in_flat_map. exists t. split; [|exact Hx].
  cbn in Ht |- *. tauto.
Qed.

(* sdn_unit_c2, with only the first two conjuncts of validity. *)
Lemma sdnl_unit_c2 {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
  (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
  (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
  (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
  (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
  (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
  (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
  (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
  (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
  (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
  (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
  (PresI2_eq_dec :
    forall P Q : inst_pres V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj, {P = Q} + {P <> Q})
  o2 d2 fuel2 M h u2 :
    tf_total Gen1_eq_dec Sk1_eq_dec h ->
    tf_names_in_dst Gen1_eq_dec Sk1_eq_dec h ->
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec o2 d2 fuel2 M (tf_dst h) = Spec.sd_unit.sdu_ok u2 ->
    exists c2,
      tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec PresI2_eq_dec
        h (Spec.sd_unit.sdu_out_trans u2) = inl c2 /\
      tf_total Gen1_eq_dec Sk1_eq_dec c2.
Proof.
  intros Ht Hn H2.
  destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ H2)
    as [_ [_ [S2 _]]].
  pose proof (sdn_unit_total _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ H2) as Tu.
  pose proof Proofs.base_transform_id_comp.tf_comp_defined_proof as P.
  unfold tf_comp_defined in P.
  destruct (P _ _ _ _ _ _ _ _ _ _ _ _ _ Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec PresI2_eq_dec h (Spec.sd_unit.sdu_out_trans u2)
    (eq_sym S2) Ht Hn Tu) as [c [Hc [Hct _]]].
  exists c. split; assumption.
Qed.

Section UnitSquare.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable PresD1_eq_dec :
    forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk1 Att2) Obj,
      {P = Q} + {P <> Q}.
  Variable PresI2_eq_dec :
    forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                   Gen2 Sk2 Obj,
      {P = Q} + {P <> Q}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable fk_var : V.
  Variable o1 : Spec.base_diverge_guard.diverge_opts.
  Variable d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj).
  Variable fuel1 : nat.
  Variable o2 : Spec.base_diverge_guard.diverge_opts.
  Variable d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj).
  Variable fuel2 : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1
                 Gen2 Sk2 Obj.
  Variable u1 : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  Gen1 Sk1 Obj.
  Variable u2 : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  Gen2 Sk2 Obj.
  Variable s : Spec.sigma_trans.sigma_trans_out V Ty Sym En2 Fk2 Att2
                 Gen1 Sk1 Gen2 Sk2 Obj.

  Variable Gdt : Proofs.sd_nat_lits_wk.sdnl_gap_dt_finishes_K.
  Variable Gtn : Proofs.sd_nat_lits_wk.sdnl_gap_trans_nf_K.
  Variable Gsv : Proofs.sd_nat_lits_wk.sdnl_gap_sigma_valid_K.
  Variable Gue : Proofs.sd_nat_lits_gaps.sdnl_gap_unit_en.
  Variable Gut : Proofs.sd_nat_lits_g5.sdnl_gap_unit_ty_w.

  Variable HM : sdn_mapping_ok java_tys obj_test fk_var M.
  Variable HR : Spec.map_respects_lits.map_respects_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                    Obj_eq_dec M.
  Variable HI1 : sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
                     (Spec.base_transform.tf_src h).
  Variable HI2 : sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
                     (Spec.base_transform.tf_dst h).
  Variable Hh : Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                    Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
                    Obj_eq_dec En1_eq_dec h.
  Variable Hd1 : sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                     Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec d1.
  Variable Hd2 : sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                     Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec d2.
  Variable H1 : Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                    Gen1_eq_dec Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M
                    (Spec.base_transform.tf_src h) = Spec.sd_unit.sdu_ok u1.
  Variable H2 : Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                    Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M
                    (Spec.base_transform.tf_dst h) = Spec.sd_unit.sdu_ok u2.
  Variable Hs : Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
                    Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
                    Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h
                  = Spec.sigma_trans.str_ok s.

  Local Abbreviation S1o := (Spec.sigma_trans.sto_src s).
  Local Abbreviation S2o := (Spec.sigma_trans.sto_dst s).
  Local Abbreviation J1 := (Spec.sigma_tables.sgt_out_tables S1o).
  Local Abbreviation J2 := (Spec.sigma_tables.sgt_out_tables S2o).
  Local Abbreviation A1 := (Spec.sigma_tables.sgt_out_talg S1o).
  Local Abbreviation A2 := (Spec.sigma_tables.sgt_out_talg S2o).

  (* What sigma_M(h) gives. *)
  Lemma sdnl_us_sigma :
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
      Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M (Spec.base_transform.tf_src h)
    = Spec.sigma_tables.sgt_ok S1o /\
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M (Spec.base_transform.tf_dst h)
    = Spec.sigma_tables.sgt_ok S2o /\
    Spec.base_transform.tf_src (Spec.sigma_trans.sto_trans s)
      = Spec.sigma_tables.sgt_out_pres S1o /\
    Spec.base_transform.tf_dst (Spec.sigma_trans.sto_trans s)
      = Spec.sigma_tables.sgt_out_pres S2o.
  Proof.
    pose proof Hs as H. apply Proofs.sigma_trans.sigma_trans_ok_iff_proof in H.
    destruct H as [S1 [S2 [E1 [E2 _]]]]. repeat split; assumption.
  Qed.

  (* The ONE use of G3L. *)
  Lemma sdnl_us_sigma_valid :
    Proofs.sd_nat_lits_wk.sdnl_tf_valid_lits_K java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec
      (Proofs.sd_nat_lits_wk.sdnl_M_lits M) (Spec.sigma_trans.sto_trans s).
  Proof.
    exact (Gsv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
      fk_var o1 d1 fuel1 o2 d2 fuel2 M h s HM HR HI1 HI2 Hh Hd1 Hd2 Hs).
  Qed.

  (* delta_M(sigma_M(h)) finishes (gaps G1 and G3). *)
  Lemma sdnl_us_dh :
    exists dh,
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
        M (Spec.sigma_trans.sto_trans s) J1 A1 J2 A2
      = Spec.delta_trans.dtr_ok dh.
  Proof.
    destruct sdnl_us_sigma as [S1 [S2 [Ets Etd]]].
    destruct (sdn_unit_sigma_match _ _ _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ _ _ _ _ _ H1 H2 Hs) as [M1 M2].
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec _ _ _ _ _ _ H1)
      as [_ [D1 _]].
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ H2)
      as [_ [D2 _]].
    rewrite M1 in D1. rewrite M2 in D2.
    pose proof S1 as T1. apply Proofs.sigma_tables.sigma_tables_ok_iff_proof in T1.
    destruct T1 as [_ [Hc1 [_ [_ Hta1]]]].
    pose proof S2 as T2. apply Proofs.sigma_tables.sigma_tables_ok_iff_proof in T2.
    destruct T2 as [_ [Hc2 [_ [_ Hta2]]]].
    pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ Hd1 S1) as SP1.
    pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ Hd2 S2) as SP2.
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M _ _ S1) as P1.
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M _ _ S2) as P2.
    apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in P1.
    apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in P2.
    destruct P1 as [Sc1 _]. destruct P2 as [Sc2 _].
    pose proof sdnl_us_sigma_valid as Hv.
    apply (Gdt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
      fk_var M (Spec.sigma_trans.sto_trans s) J1 A1 J2 A2
      (Spec.sigma_tables.sgt_out_col S1o) (Spec.sigma_tables.sgt_out_col S2o)
      (Spec.sd_unit.sdu_out_delta u1) (Spec.sd_unit.sdu_out_delta u2)
      (Proofs.sd_nat_lits_wk.sdnl_M_lits M) HM).
    - rewrite Ets. exact Sc1.
    - rewrite Etd. exact Sc2.
    - rewrite Ets. exact SP1.
    - rewrite Etd. exact SP2.
    - exact Hv.
    - right. rewrite Ets. exact Hc1.
    - right. rewrite Etd. exact Hc2.
    - exact Hta1.
    - exact Hta2.
    - exact D1.
    - exact D2.
  Qed.
  Lemma sdnl_us_main :
    exists dh c1 c2,
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
        M (Spec.sigma_trans.sto_trans s) J1 A1 J2 A2
      = Spec.delta_trans.dtr_ok dh /\
      Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        PresD1_eq_dec
        (Spec.sd_unit.sdu_out_trans u1) (Spec.delta_trans.dto_trans dh)
      = inl c1 /\
      Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec PresI2_eq_dec
        h (Spec.sd_unit.sdu_out_trans u2)
      = inl c2 /\
      Spec.sd_natural_lits.tf_prov_same_lits java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen1_eq_dec Sk1_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
        Obj_eq_dec En1_eq_dec c1 c2.
  Proof.
    destruct sdnl_us_dh as [dh Hd].
    destruct sdnl_us_sigma as [S1 [S2 [Ets Etd]]].
    destruct (sdn_unit_sigma_match _ _ _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ _ _ _ _ _ H1 H2 Hs) as [M1 M2].
    destruct (sdn_unit_middles _ _ _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 Hs Hd)
      as [Mid1 [Mid2 _]].
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec _ _ _ _ _ _ H1)
      as [_ [D1 [Esrc1 _]]].
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ H2)
      as [_ [D2 [_ Edst2]]].
    rewrite M1 in D1. rewrite M2 in D2.
    destruct (sdn_dt_ends _ _ _ _ _ _ _ Hd) as [E1 [_ [F1 _]]].
    rewrite D1 in E1. injection E1 as E1d.
    destruct (Proofs.delta_functor.df_delta_inst_pres
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M _ _ _ D1)
      as [EKg1 EKs1].
    pose proof S1 as T1. apply Proofs.sigma_tables.sigma_tables_ok_iff_proof in T1.
    destruct T1 as [_ [Hc1 [_ [_ Hta1]]]].
    pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ Hd1 S1) as SP1.
    pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ Hd2 S2) as SP2.
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M _ _ S1) as P1.
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M _ _ S2) as P2.
    destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec M _ _ P1) as [Hn1 Hk1].
    apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in P1.
    apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in P2.
    destruct P1 as [Sc1 _]. destruct P2 as [Sc2 _].
    pose proof sdnl_us_sigma_valid as Hv.
    assert (Esch : Spec.base_instance.inst_sch
                     (Spec.base_transform.tf_src (Spec.sigma_trans.sto_trans s))
                   = Spec.base_instance.inst_sch
                     (Spec.base_transform.tf_dst (Spec.sigma_trans.sto_trans s)))
      by (rewrite Ets, Etd, Sc1, Sc2; reflexivity).
    rewrite <- Ets in SP1. rewrite <- Etd in SP2.
    pose proof Hh as [_ [_ [Hsg [Hss _]]]].
    pose proof HI1 as [Hsch [_ [_ [Hge _]]]].
    (* generators *)
    assert (HG : forall g,
      Spec.base_term_type.has_key
        (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h)) g ->
      exists v w,
        Spec.base_transform.tf_gen_img Gen1_eq_dec
          (Spec.sd_unit.sdu_out_trans u1) g = Some v /\
        Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
          (Spec.delta_trans.dto_trans dh) v = inl w /\
        forall hv w2,
          Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some hv ->
          Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec
            (Spec.sd_unit.sdu_out_trans u2) hv = inl w2 ->
          Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec) Obj_eq_dec
            En1_eq_dec (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta u2)) []
            w w2).
    { intros g [e Hg].
      destruct (sdb_first_keys_cover Gen1_eq_dec _ g e Hg) as [e0 Hfk].
      destruct (Proofs.sd_unit.sd_unit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                  o1 d1 fuel1 M _ u1 g e0 H1) as [_ [_ Him]].
      destruct (Him Hfk) as [x [Hx Hux]]. rewrite M1 in Hx.
      destruct (Proofs.sigma_tables.sigma_tables_gen_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                  o1 d1 fuel1 M _ _ g e0 S1 Hfk) as [e' [x' [tg [Hme [Hx' Hrow]]]]].
      rewrite Hx in Hx'. injection Hx' as <-.
      assert (Hxe : In x (Spec.base_saturate.sat_en En2_eq_dec J1 e')).
      { apply Proofs.sigma_pointwise.pw_sat_en_in. exists tg. exact Hrow. }
      assert (He0 : In e0 (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
      { rewrite <- Hsch. exact (Hge g e0 (sdb_first_keys_in Gen1_eq_dec _ _ Hfk)). }
      assert (Hrow2 : In ((e0, x), e0)
                        (Spec.delta_inst.dlo_rows (Spec.sd_unit.sdu_out_delta u1))).
      { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
                        _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                        En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                        Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                        M _ _ _ (e0, x) e0 D1)).
        split; [exact He0|]. exists e', x. split; [exact Hme|].
        split; [exact Hxe|reflexivity]. }
      assert (Hin1 : In ((e0, x), e0) (Spec.base_instance.inst_gens
                        (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dh)))).
      { rewrite F1, <- E1d, EKg1. exact Hrow2. }
      destruct (sdn_dt_gen_img _ _ _ _ _ _ _ Hd _ Hin1) as [b [Hb Himg]].
      destruct (Proofs.delta_functor.df_dtg_inv _ _ _ _ _ Hb)
        as [r0 [bt [x2' [Hr0 [Ht0 [Hnf Eb]]]]]].
      subst b. cbn [fst snd] in Himg, Hr0.
      exists (Spec.base_term.t_gen (e0, x)), (Spec.base_term.t_gen (e0, x2')).
      split; [exact Hux|]. split.
      { cbn [Spec.base_transform.tf_apply]. rewrite Himg. reflexivity. }
      intros hv w2 Hhv Hw2.
      destruct (Proofs.sigma_trans.sigma_trans_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
                  Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                  o1 d1 fuel1 o2 d2 fuel2 M h s g Hs)
        as [v1 [u' [Hv1 [Hmv Htv]]]].
      { apply in_map_iff. exists (g, e). split; [reflexivity|exact Hg]. }
      rewrite Hhv in Hv1. injection Hv1 as <-.
      pose proof (Hsg g e0 hv (sdb_first_keys_maps_to Gen1_eq_dec _ _ _ Hfk) Hhv)
        as Hen.
      destruct (Gue _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
                  fk_var o2 d2 fuel2 M _ u2 e0 hv HM HI2 Hd2 H2 (sdnl_pu_ent _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hen))
        as [w' [t' [x2 [Hw' [Hmt [Hnf2 Hpv]]]]]].
      rewrite Hw2 in Hw'. injection Hw' as <-.
      rewrite Hmv in Hmt. injection Hmt as <-.
      rewrite M2 in Hnf2.
      assert (HgI : In g (map fst (Spec.base_instance.inst_gens
                                     (Spec.sigma_tables.sgt_out_pres S1o)))).
      { rewrite Hn1. apply in_map_iff. exists (g, e). split; [reflexivity|exact Hg]. }
      apply in_map_iff in HgI. destruct HgI as [[g0 en] [Eg Hgen]].
      cbn [fst] in Eg. subst g0.
      destruct (sdb_assoc_some Gen1_eq_dec _ g en Hgen) as [en' Ea].
      assert (Hent : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                       Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
                       Obj_eq_dec En2_eq_dec
                       (Spec.base_transform.tf_src (Spec.sigma_trans.sto_trans s))
                       en' (Spec.base_term.t_gen g)).
      { rewrite Ets. exact (sdn_gen_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                              Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                              En2_eq_dec _ g en' Ea). }
      assert (Ha1 : Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec
                      (Spec.sigma_trans.sto_trans s) (Spec.base_term.t_gen g)
                    = inl u').
      { cbn [Spec.base_transform.tf_apply]. rewrite Htv. reflexivity. }
      pose proof (Proofs.delta_functor.df_t0_apply (Sk1_eq_dec := Sk1_eq_dec) _ _ _ Ht0) as Ha2.
      pose proof (Gtn _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                    Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
                    Sk2_eq_dec Obj_eq_dec java_tys obj_test En2_eq_dec (Spec.sigma_trans.sto_trans s)
                    J1 J2 en' x (Spec.base_term.t_gen g) r0 u' bt
                    (Proofs.sd_nat_lits_wk.sdnl_M_lits M)
                    Esch SP1 SP2 Hv Hent Hx Hr0 Ha1 Ha2) as Eq.
      rewrite Hnf2, Hnf in Eq. injection Eq as Eq. subst x2.
      apply Proofs.sd_nat_lits_bridge.sdnl_eq_with_of_plain.
      unfold Spec.base_saturate_correct.pres_provable in *.
      apply Spec.base_decide_sound.pv_symm. exact Hpv. }
    (* labelled nulls *)
    assert (HS : forall s0,
      Spec.base_term_type.has_key
        (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h)) s0 ->
      exists v w,
        Spec.base_transform.tf_sk_img Sk1_eq_dec
          (Spec.sd_unit.sdu_out_trans u1) s0 = Some v /\
        Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
          (Spec.delta_trans.dto_trans dh) v = inl w /\
        forall hv w2,
          Spec.base_transform.tf_sk_img Sk1_eq_dec h s0 = Some hv ->
          Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec
            (Spec.sd_unit.sdu_out_trans u2) hv = inl w2 ->
          Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec) Obj_eq_dec
            En1_eq_dec (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta u2)) []
            w w2).
    { intros s0 [ty Hs0].
      destruct (sdb_first_keys_cover Sk1_eq_dec _ s0 ty Hs0) as [ty0 Hfk].
      pose proof (Proofs.sd_unit.sd_unit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                    o1 d1 fuel1 M _ u1 s0 ty0 H1 Hfk) as Hu1.
      assert (Hin' : In (s0, ty0) (Spec.base_saturate.first_keys Sk1_eq_dec
                       (Spec.base_collage.col_sks (Spec.sigma_tables.sgt_out_col S1o)))).
      { rewrite Hc1. cbn [Spec.base_collage.col_sks Spec.sigma_tables.sigma_collage].
        rewrite Hk1. exact Hfk. }
      pose proof (Proofs.base_talg.talg_of_null_gens_proof
                    _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                    Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                    _ _ _ _ s0 ty0 Hta1 Hin') as Hm.
      assert (Hin1 : In (inl s0, ty0) (Spec.base_instance.inst_sks
                        (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dh)))).
      { rewrite F1, <- E1d, EKs1. exact Hm. }
      destruct (sdn_dt_sk_img _ _ _ _ _ _ _ Hd _ Hin1) as [b [Hb Himg]].
      destruct (Proofs.delta_functor.df_dtk_inv _ _ _ _ _ _ Hb)
        as [a [bt [v [Ha [Hbt [Hvy Eb]]]]]].
      subst b. cbn [fst snd] in Himg, Ha. cbn in Ha. injection Ha as <-.
      exists (Spec.base_term.t_sk (inl s0)),
        (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk2 Obj v).
      split; [exact Hu1|]. split.
      { cbn [Spec.base_transform.tf_apply]. rewrite Himg. reflexivity. }
      intros hv w2 Hhv Hw2.
      destruct (Proofs.sigma_trans.sigma_trans_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
                  Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                  o1 d1 fuel1 o2 d2 fuel2 M h s s0 Hs)
        as [v1 [u' [Hv1 [Hmv Htv]]]].
      { apply in_map_iff. exists (s0, ty). split; [reflexivity|exact Hs0]. }
      rewrite Hhv in Hv1. injection Hv1 as <-.
      cbn [Spec.base_transform.tf_apply] in Hbt. rewrite Htv in Hbt.
      injection Hbt as <-.
      pose proof (Hss s0 ty0 hv (sdb_first_keys_maps_to Sk1_eq_dec _ _ _ Hfk) Hhv)
        as Hty.
      destruct (Gut _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
                  fk_var o2 d2 fuel2 M _ u2 ty0 hv HM HR HI2 Hd2 H2 Hty)
        as [w' [t' [v' [Hw' [Hmt [Hy Hpv]]]]]].
      rewrite Hw2 in Hw'. injection Hw' as <-.
      rewrite Hmv in Hmt. injection Hmt as <-.
      rewrite M2 in Hy. rewrite Hvy in Hy. injection Hy as <-.
      apply sdnl_eq_with_sym; exact Hpv. }
    (* the two composites *)
    destruct (sdn_tf_comp_ok Gen1_eq_dec Sk1_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
                PresD1_eq_dec (Spec.sd_unit.sdu_out_trans u1)
                (Spec.delta_trans.dto_trans dh) Mid1) as [c1 Hc1c].
    { intros [g e] Hp. rewrite Esrc1 in Hp.
      destruct (HG g (ex_intro _ e Hp)) as [v [w [Q1 [Q2 _]]]].
      exists v, w. split; assumption. }
    { intros [s0 ty] Hp. rewrite Esrc1 in Hp.
      destruct (HS s0 (ex_intro _ ty Hp)) as [v [w [Q1 [Q2 _]]]].
      exists v, w. split; assumption. }
    destruct (sdnl_unit_c2
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec PresI2_eq_dec o2 d2 fuel2 M h u2
      (proj1 Hh) (proj1 (proj2 Hh)) H2)
      as [c2 [Hc2c _]].
    exists dh, c1, c2.
    split; [exact Hd|]. split; [exact Hc1c|]. split; [exact Hc2c|].
    destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc1c)
      as [Ecs1 [Ecd1 [Hcg1 Hcs1]]].
    destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc2c)
      as [Ecs2 [Ecd2 [Hcg2 Hcs2]]].
    rewrite Esrc1 in Hcg1, Hcs1.
    unfold Spec.sd_natural_lits.tf_prov_same_lits.
    rewrite Ecs1, Ecs2, Esrc1, Ecd1, Ecd2, Mid2, Edst2.
    refine (conj eq_refl (conj eq_refl (conj _ _))).
    - intros g Hg.
      destruct (Hcg1 g Hg) as [v [w [Q1 [Q2 Q3]]]].
      destruct (Hcg2 g Hg) as [v' [w' [R1 [R2 R3]]]].
      destruct (HG g Hg) as [v0 [w0 [P1 [P2 P3]]]].
      rewrite Q1 in P1. injection P1 as <-.
      rewrite Q2 in P2. injection P2 as <-.
      exists w, w'. split; [exact Q3|]. split; [exact R3|].
      exact (P3 v' w' R1 R2).
    - intros s0 Hs0.
      destruct (Hcs1 s0 Hs0) as [v [w [Q1 [Q2 Q3]]]].
      destruct (Hcs2 s0 Hs0) as [v' [w' [R1 [R2 R3]]]].
      destruct (HS s0 Hs0) as [v0 [w0 [P1 [P2 P3]]]].
      rewrite Q1 in P1. injection P1 as <-.
      rewrite Q2 in P2. injection P2 as <-.
      exists w, w'. split; [exact Q3|]. split; [exact R3|].
      exact (P3 v' w' R1 R2).
  Qed.
End UnitSquare.

Lemma sdnl_unit_from_K_proof : Proofs.sd_nat_lits_sq_iface_k.sdnl_unit_from_K.
Proof.
  unfold Proofs.sd_nat_lits_sq_iface_k.sdnl_unit_from_K.
  intros G1 G2 G3 G4 G5. unfold Spec.sd_natural_lits.sd_unit_natural_lits.
  intros. eapply sdnl_us_main; eassumption.
Qed.

Print Assumptions sdnl_unit_from_K_proof.
