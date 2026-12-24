(* sd-universal-lits: the split of the gap
   Proofs.sd_univ_lits_reduce.sdul_gap_fd_tail into step statements.

   Generated from the plain chain (Proofs/sd_univ_gap_fd.v,
   sd_univ_gap_fd_same.v, sd_univ_gap_fds_sk.v) by replacing
     sdn_mapping_respects  by  map_respects_lits java_tys obj_test,
     sdn_tf_valid          by  sdn_tf_valid_lits java_tys obj_test,
     tf_prov_same          by  tf_prov_same_lits java_tys obj_test,
   renaming sdu_ to sdul_, and reading the conclusion of sdul_fds_sk with
   pu_eq_with... (dlo_pres D) [] (a labelled null of I may go to a
   literal that delta_M(J) never mentions, which has no plain sort).
   sdul_fds_gen keeps the plain conclusion (entity-sorted).

   Steps (statements here, proofs in their own files):
     sdul_fd_sf        sigma_M(f) finishes
     sdul_fd_g         g = sigma_M(f); counit(J) exists
     sdul_fd_dg        delta_M(g) finishes
     sdul_fd_fp        f' = unit(I); delta_M(g) exists
     sdul_fds_gen_row  generator rows (port of sd_univ_gap_fds_gen_row.v,
                       gr_gens, gr_eqs)
     sdul_fds_gen_eval generator values (port of sd_univ_gap_fds_eval_sk.v)
     sdul_sdus_att     attribute case (port of sd_univ_gap_sdus_att.v)
     sdul_fds_sk       labelled nulls, from sdul_sdus_att
   Assembly (proved here): sdul_gap_fd_tail_from, sdul_fd_same_from,
   sdul_fds_gen_from, sdul_fd_same_from3.  Nothing admitted, no axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform
  Spec.delta_inst Spec.sigma_tables Spec.sd_unit
  Spec.sigma_pres Spec.sigma_trans Spec.base_translate Spec.sd_counit.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_saturate_correct
  Spec.base_decide_sound Spec.sd_natural Spec.sd_natural_lits
  Spec.map_respects_lits Spec.pi_universal Spec.delta_trans
  Spec.delta_inst_valid Spec.sd_universal.
From CqlCoq Require Proofs.base_term_type Proofs.base_talg
  Proofs.sigma_tables Proofs.sigma_trans Proofs.sigma_pres
  Proofs.sigma_pointwise Proofs.delta_functor Proofs.delta_inst_valid
  Proofs.sigma_sat_presents Proofs.base_transform_id_comp Proofs.sd_unit
  Proofs.sd_counit Proofs.sd_base Proofs.sd_triangles Proofs.sd_natural
  Proofs.sd_univ_lits_reduce Proofs.sd_univ_lits_fs_tail.

Set Warnings "-register-all".

(* sdul_fd_sf: sigma_M(f) finishes, on s1 and s2. *)
Definition sdul_fd_sf : Prop :=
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
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec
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
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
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
    exists sf,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf /\
      Spec.sigma_trans.sto_src sf = s1 /\ Spec.sigma_trans.sto_dst sf = s2.

(* sdul_fd_g: the composite g = sigma_M(f); counit(J) exists. *)
Definition sdul_fd_g : Prop :=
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
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec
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
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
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
    forall sf,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf ->
      Spec.sigma_trans.sto_src sf = s1 ->
      Spec.sigma_trans.sto_dst sf = s2 ->
    exists g,
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g.

(* sdul_fd_dg: delta_M(g) finishes. *)
Definition sdul_fd_dg : Prop :=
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
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec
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
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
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
    forall sf g,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf ->
      Spec.sigma_trans.sto_src sf = s1 ->
      Spec.sigma_trans.sto_dst sf = s2 ->
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g ->
    exists dg,
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src sf))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src sf))
        JT JA
      = Spec.delta_trans.dtr_ok dg.

(* sdul_fd_f': the composite f' = unit(I); delta_M(g) exists. *)
Definition sdul_fd_fp : Prop :=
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
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec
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
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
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
    forall sf g dg,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf ->
      Spec.sigma_trans.sto_src sf = s1 ->
      Spec.sigma_trans.sto_dst sf = s2 ->
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g ->
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src sf))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src sf))
        JT JA
      = Spec.delta_trans.dtr_ok dg ->
    exists f',
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        PresDS_eq_dec
        (Spec.sd_unit.sdu_out_trans u) (Spec.delta_trans.dto_trans dg)
      = inl f'.

(* sdul_fd_same: f' is f (the triangle-identity part). *)
Definition sdul_fd_same : Prop :=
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
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec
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
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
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
    forall sf g dg f',
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf ->
      Spec.sigma_trans.sto_src sf = s1 ->
      Spec.sigma_trans.sto_dst sf = s2 ->
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g ->
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src sf))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src sf))
        JT JA
      = Spec.delta_trans.dtr_ok dg ->
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        PresDS_eq_dec
        (Spec.sd_unit.sdu_out_trans u) (Spec.delta_trans.dto_trans dg)
      = inl f' ->
      Spec.sd_natural_lits.tf_prov_same_lits java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec En1_eq_dec f' f.

(* ------------------------------------------------------------------ *)
(* The reduction.                                                      *)
(* ------------------------------------------------------------------ *)

Lemma sdul_gap_fd_tail_from :
  sdul_fd_sf -> sdul_fd_g -> sdul_fd_dg -> sdul_fd_fp -> sdul_fd_same ->
  Proofs.sd_univ_lits_reduce.sdul_gap_fd_tail.
Proof.
  intros G1 G2 G3 G4 G5. unfold Proofs.sd_univ_lits_reduce.sdul_gap_fd_tail.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hfs Hfd Hfv u k Hu Hk.
  destruct (G1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hfs Hfd Hfv u k Hu Hk) as [sf [Hsf [Hsrc Hdst]]].
  destruct (G2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hfs Hfd Hfv u k Hu Hk sf Hsf Hsrc Hdst) as [g Hg].
  destruct (G3 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hfs Hfd Hfv u k Hu Hk sf g Hsf Hsrc Hdst Hg) as [dg Hdg].
  destruct (G4 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hfs Hfd Hfv u k Hu Hk sf g dg Hsf Hsrc Hdst Hg Hdg) as [f' Hf'].
  exists sf, g, dg, f'.
  exact (conj Hsf (conj Hg (conj Hdg (conj Hf'
           (G5 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test
    fk_var dJ fuelJ oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HIon HJon HdJ HdA HdB HJT HJA HD Hs1 HK Hs2 Hfs Hfd Hfv u k Hu Hk sf g dg f' Hsf Hsrc Hdst Hg Hdg Hf'))))).
Qed.
(* (gen) a generator a of I, of entity e0: x is its row in s1, tg the
   representative of x, bt = g(tg) and x2 its row in JT. Then f(a) is
   provably t_gen (e0, x2) in delta_M(J). *)
Definition sdul_fds_gen : Prop :=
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
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec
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
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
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
    forall sf g dg,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf ->
      Spec.sigma_trans.sto_src sf = s1 ->
      Spec.sigma_trans.sto_dst sf = s2 ->
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g ->
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src sf))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src sf))
        JT JA
      = Spec.delta_trans.dtr_ok dg ->
      forall a e0 x tg bt x2,
        Spec.base_term_type.maps_to (Spec.base_instance.inst_gens I) a e0 ->
        Spec.base_transform.tf_gen_img Gen_eq_dec
          (Spec.sd_unit.sdu_out_trans u) a
        = Some (Spec.base_term.t_gen (e0, x)) ->
        Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec
          (Spec.sigma_tables.sgt_out_tables s1) (Spec.base_term.t_gen a)
        = Some x ->
        Spec.base_saturate.sat_repr (Spec.sigma_tables.sgt_out_tables s1) x
        = Some tg ->
        Spec.base_transform.tf_apply Gen_eq_dec Sk_eq_dec g tg = inl bt ->
        Spec.base_talg.talg_nf Fk2_eq_dec GenJ_eq_dec JT bt = Some x2 ->
        exists v,
          Spec.base_transform.tf_gen_img Gen_eq_dec f a = Some v /\
          Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk1_eq_dec Att1_eq_dec
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
            Obj_eq_dec En1_eq_dec (Spec.delta_inst.dlo_pres D)
            (Spec.base_term.t_gen (e0, x2)) v.

(* (sk) a labelled null s of I, of type ty0: bt = g(s) and v its reading
   in J's type algebra. Then f(s) is provably dt_convert v in
   delta_M(J). *)
Definition sdul_fds_sk : Prop :=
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
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec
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
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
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
    forall sf g dg,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf ->
      Spec.sigma_trans.sto_src sf = s1 ->
      Spec.sigma_trans.sto_dst sf = s2 ->
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g ->
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src sf))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src sf))
        JT JA
      = Spec.delta_trans.dtr_ok dg ->
      forall s ty0 bt v,
        Spec.base_term_type.maps_to (Spec.base_instance.inst_sks I) s ty0 ->
        Spec.base_transform.tf_sk_img Sk_eq_dec g s = Some bt ->
        Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ
          SkJ Obj Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec JA JT bt
        = Spec.delta_inst.dl_ok v ->
        exists w,
          Spec.base_transform.tf_sk_img Sk_eq_dec f s = Some w /\
          Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk1_eq_dec Att1_eq_dec
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
            Obj_eq_dec En1_eq_dec (Spec.delta_inst.dlo_pres D) []
            (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj v)
            w.

(* ------------------------------------------------------------------ *)
(* The reduction.                                                      *)
(* ------------------------------------------------------------------ *)

Lemma sdul_fd_same_from :
  sdul_fds_gen -> sdul_fds_sk -> sdul_fd_same.
Proof.
  intros GG GS. unfold sdul_fd_same.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg f' Hsf Esf1 Esf2 Hg Hdg Hf'.
  pose proof (GG V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg) as GEN.
  pose proof (GS V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg) as SKG.
  clear GG GS.
  rewrite Esf1 in Hdg.
  (* ---- ends of the given runs ---- *)
  destruct (Proofs.sd_triangles.sdt_unit_shape V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I s1 K
              u Hs1 HK Hu) as [Eus EuK].
  destruct (Proofs.sd_unit.sdu_run_inv Hu) as [Usrc [Udst _]].
  destruct (Proofs.sd_natural.sdn_dt_ends _ _ _ _ _ _ _ Hdg)
    as [F1 [F2 [G1 G2]]].
  rewrite HK in F1. injection F1 as F1.
  rewrite HD in F2. injection F2 as F2.
  rewrite <- F1 in G1. rewrite <- F2 in G2.
  (* ---- names of the presentations ---- *)
  pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 Hs1) as PP1.
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M I _ PP1) as [Hn1 Hk1].
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ K HK)
    as [EKg EKs].
  pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 HdA Hs1) as SP1.
  pose proof SP1 as [ND1 _].
  pose proof HI as [HschI [_ [_ [Hge _]]]].
  pose proof Hs1 as Hs1'.
  apply Proofs.sigma_tables.sigma_tables_ok_iff_proof in Hs1'.
  destruct Hs1' as [_ [Hc1 [_ [_ Hta]]]].
  (* ---- f' = u; delta_M(g) ---- *)
  destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf')
    as [Ecs [Ecd [Hcg Hcs]]].
  rewrite Usrc in Hcg, Hcs.
  unfold Spec.sd_natural_lits.tf_prov_same_lits.
  rewrite Ecs, Ecd, Usrc, Efs, G2, Efd.
  refine (conj eq_refl (conj eq_refl (conj _ _))).
  - (* generators *)
    intros a Ha.
    destruct (Hcg a Ha) as [v1 [w1 [Hv1 [Hw1 Hfw1]]]].
    destruct Ha as [e HinI].
    destruct (Proofs.sd_triangles.sdt_first_keys_cover Gen_eq_dec _ a e HinI)
      as [e0 Hfk].
    destruct (Proofs.sd_unit.sd_unit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec oA dA fuelA M I u a e0 Hu) as [_ [_ Him]].
    destruct (Him Hfk) as [x [Hx Hux]]. rewrite Eus in Hx.
    destruct (Proofs.sigma_tables.sigma_tables_gen_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 a e0 Hs1 Hfk)
      as [e' [x' [tg [Hme [Hx' Hrow]]]]].
    rewrite Hx in Hx'. injection Hx' as <-.
    assert (Hxe : In x (Spec.base_saturate.sat_en En2_eq_dec
                          (Spec.sigma_tables.sgt_out_tables s1) e')).
    { apply Proofs.sigma_pointwise.pw_sat_en_in. exists tg. exact Hrow. }
    assert (Hmt : Spec.base_term_type.maps_to
                    (Spec.base_instance.inst_gens I) a e0)
      by exact (Proofs.sd_base.sdb_first_keys_maps_to Gen_eq_dec _ _ _ Hfk).
    assert (He0 : In e0 (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
    { rewrite <- HschI.
      exact (Hge a e0 (Proofs.sd_triangles.sdt_first_keys_in Gen_eq_dec _ _ Hfk)). }
    assert (Hrow2 : In ((e0, x), e0) (Spec.delta_inst.dlo_rows K)).
    { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
                      _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                      M _ _ K (e0, x) e0 HK)).
      split; [exact He0|]. exists e', x. split; [exact Hme|].
      split; [exact Hxe|reflexivity]. }
    assert (Hin1 : In ((e0, x), e0) (Spec.base_instance.inst_gens
                     (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dg)))).
    { rewrite G1, EKg. exact Hrow2. }
    destruct (Proofs.sd_natural.sdn_dt_gen_img _ _ _ _ _ _ _ Hdg _ Hin1)
      as [bb [Hb Himg]].
    destruct (Proofs.delta_functor.df_dtg_inv _ _ _ _ _ Hb)
      as [r0 [bt [x2 [Hr0 [Ht0 [Hnf Eb]]]]]].
    subst bb. cbn [fst snd] in Himg, Hr0.
    pose proof (Proofs.delta_functor.df_t0_apply (Sk1_eq_dec := Sk_eq_dec)
                  _ _ _ Ht0) as Hap.
    pose proof (Proofs.sd_base.sdb_sat_repr_row _ _ _ _ ND1 Hrow) as Hrep.
    rewrite Hrep in Hr0. injection Hr0 as <-.
    assert (Hnfa : Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec
                     (Spec.sigma_tables.sgt_out_tables s1)
                     (Spec.base_term.t_gen a) = Some x)
      by (cbn [Spec.base_talg.talg_nf]; exact Hx).
    destruct (GEN a e0 x tg bt x2 Hmt Hux Hnfa Hrep Hap Hnf) as [v [Hfa Hpv]].
    rewrite Hux in Hv1. injection Hv1 as <-.
    cbn [Spec.base_transform.tf_apply] in Hw1. rewrite Himg in Hw1.
    injection Hw1 as <-.
    exists (Spec.base_term.t_gen (e0, x2)), v.
    split; [exact Hfw1|]. split; [exact Hfa|].
    apply Proofs.sd_univ_lits_fs_tail.sdulft_pres_to_eq_with. exact Hpv.
  - (* labelled nulls *)
    intros s Hs.
    destruct (Hcs s Hs) as [v1 [w1 [Hv1 [Hw1 Hfw1]]]].
    destruct Hs as [ty HsI].
    destruct (Proofs.sd_triangles.sdt_first_keys_cover Sk_eq_dec _ s ty HsI)
      as [ty0 Hfk].
    pose proof (Proofs.sd_unit.sd_unit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                  Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec oA dA fuelA M I u s ty0 Hu Hfk) as Hu1.
    assert (Hin' : In (s, ty0) (Spec.base_saturate.first_keys Sk_eq_dec
                     (Spec.base_collage.col_sks (Spec.sigma_tables.sgt_out_col s1)))).
    { rewrite Hc1. cbn [Spec.base_collage.col_sks Spec.sigma_tables.sigma_collage].
      rewrite Hk1. exact Hfk. }
    pose proof (Proofs.base_talg.talg_of_null_gens_proof
                  _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  _ _ _ _ s ty0 Hta Hin') as Hm.
    assert (Hin1 : In (inl s, ty0) (Spec.base_instance.inst_sks
                     (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dg))))
      by (rewrite G1, EKs; exact Hm).
    destruct (Proofs.sd_natural.sdn_dt_sk_img _ _ _ _ _ _ _ Hdg _ Hin1)
      as [bb [Hb Himg]].
    destruct (Proofs.delta_functor.df_dtk_inv _ _ _ _ _ _ Hb)
      as [a0 [bt [v [Ha0 [Hbt [Hv Eb]]]]]].
    subst bb. cbn [fst snd] in Himg, Ha0.
    simpl in Ha0. injection Ha0 as <-.
    assert (Hbs : Spec.base_transform.tf_sk_img Sk_eq_dec g s = Some bt).
    { cbn [Spec.base_transform.tf_apply] in Hbt.
      destruct (Spec.base_transform.tf_sk_img Sk_eq_dec g s);
        [injection Hbt as <-; reflexivity|discriminate]. }
    pose proof (Proofs.sd_base.sdb_first_keys_maps_to Sk_eq_dec _ _ _ Hfk) as Hmt.
    destruct (SKG s ty0 bt v Hmt Hbs Hv) as [w [Hfs Hpw]].
    rewrite Hu1 in Hv1. injection Hv1 as <-.
    cbn [Spec.base_transform.tf_apply] in Hw1. rewrite Himg in Hw1.
    injection Hw1 as <-.
    exists (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj v), w.
    split; [exact Hfw1|]. split; [exact Hfs|exact Hpw].
Qed.

(* ------------------------------------------------------------------ *)
(* sdul_fds_gen, split in two.                                          *)
(* ------------------------------------------------------------------ *)

(* (gen-row) g sends the representative tg of a's row x to the row of JT
   that g(a) lies in: a weak sdg_trans_nf for g, which is not known to
   be valid. *)
Definition sdul_fds_gen_row : Prop :=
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
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec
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
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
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
    forall sf g dg,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf ->
      Spec.sigma_trans.sto_src sf = s1 ->
      Spec.sigma_trans.sto_dst sf = s2 ->
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g ->
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src sf))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src sf))
        JT JA
      = Spec.delta_trans.dtr_ok dg ->
      forall a e0 x tg bt,
        Spec.base_term_type.maps_to (Spec.base_instance.inst_gens I) a e0 ->
        Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec
          (Spec.sigma_tables.sgt_out_tables s1) (Spec.base_term.t_gen a)
        = Some x ->
        Spec.base_saturate.sat_repr (Spec.sigma_tables.sgt_out_tables s1) x
        = Some tg ->
        Spec.base_transform.tf_apply Gen_eq_dec Sk_eq_dec g tg = inl bt ->
        exists b,
          Spec.base_transform.tf_gen_img Gen_eq_dec g a = Some b /\
          Spec.base_talg.talg_nf Fk2_eq_dec GenJ_eq_dec JT b
          = Spec.base_talg.talg_nf Fk2_eq_dec GenJ_eq_dec JT bt.

(* (gen-eval) g(a) = counit(sigma_M(f)(a)) lies in row x2 of JT; then
   f(a) is provably t_gen (e0, x2) in delta_M(J). *)
Definition sdul_fds_gen_eval : Prop :=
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
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec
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
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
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
    forall sf g dg,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf ->
      Spec.sigma_trans.sto_src sf = s1 ->
      Spec.sigma_trans.sto_dst sf = s2 ->
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g ->
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src sf))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src sf))
        JT JA
      = Spec.delta_trans.dtr_ok dg ->
      forall a e0 b x2,
        Spec.base_term_type.maps_to (Spec.base_instance.inst_gens I) a e0 ->
        Spec.base_transform.tf_gen_img Gen_eq_dec g a = Some b ->
        Spec.base_talg.talg_nf Fk2_eq_dec GenJ_eq_dec JT b = Some x2 ->
        exists v,
          Spec.base_transform.tf_gen_img Gen_eq_dec f a = Some v /\
          Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk1_eq_dec Att1_eq_dec
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
            Obj_eq_dec En1_eq_dec (Spec.delta_inst.dlo_pres D)
            (Spec.base_term.t_gen (e0, x2)) v.

Lemma sdul_fds_gen_from : sdul_fds_gen_row -> sdul_fds_gen_eval -> sdul_fds_gen.
Proof.
  intros GR GE. unfold sdul_fds_gen.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg a e0 x tg bt x2 Hmt Hux Hnfa Hrep Hap Hnf.
  destruct (GR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg a e0 x tg bt Hmt Hnfa Hrep Hap)
    as [b [Hb Eb]].
  rewrite Hnf in Eb.
  exact (GE V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg a e0 b x2 Hmt Hb Eb).
Qed.

(* The whole reduction in one line. *)
Lemma sdul_fd_same_from3 :
  sdul_fds_gen_row -> sdul_fds_gen_eval -> sdul_fds_sk ->
  sdul_fd_same.
Proof.
  intros GR GE GS. exact (sdul_fd_same_from (sdul_fds_gen_from GR GE) GS).
Qed.
(* The named gap: the attribute case.  Same binders and premises as    *)
(* sdul_fds_sk.  For an attribute a of S      *)
(* applied to a D-term u (of D = delta_M(J)): when M's image of a at    *)
(* u, sent through the counit, has value v in J's type algebra, then    *)
(* a(u) is provably v (cast to a D-term) in D.                          *)
(* ------------------------------------------------------------------ *)

Definition sdul_sdus_att : Prop :=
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
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec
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
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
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
    forall sf g dg,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf ->
      Spec.sigma_trans.sto_src sf = s1 ->
      Spec.sigma_trans.sto_dst sf = s2 ->
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g ->
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src sf))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src sf))
        JT JA
      = Spec.delta_trans.dtr_ok dg ->
      forall a u s t2 bt v,
        Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk1_eq_dec Att1_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
          Obj_eq_dec En1_eq_dec
          (Spec.base_decide_free.kb_syms
             (Spec.base_collage.col_to_kb
                (Spec.base_collage.inst_collage (Spec.delta_inst.dlo_pres D))))
          [] (t_att a u) = Some s ->
        Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
          (t_att a u) = Spec.base_translate.tr_ok t2 ->
        Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
          (Spec.sd_counit.sdo_trans k) t2 = inl bt ->
        Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ
          SkJ Obj Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec JA JT bt
        = Spec.delta_inst.dl_ok v ->
        Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk1_eq_dec Att1_eq_dec
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
          Obj_eq_dec En1_eq_dec (Spec.delta_inst.dlo_pres D)
          (t_att a u)
          (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj v).

(* ------------------------------------------------------------------ *)
(* The whole assembly: the fd tail from the steps.                     *)
(* ------------------------------------------------------------------ *)
Lemma sdul_gap_fd_tail_of_steps :
  sdul_fd_sf -> sdul_fd_g -> sdul_fd_dg -> sdul_fd_fp ->
  sdul_fds_gen_row -> sdul_fds_gen_eval -> sdul_fds_sk ->
  Proofs.sd_univ_lits_reduce.sdul_gap_fd_tail.
Proof.
  intros S1 S2 S3 S4 GR GE GS.
  exact (sdul_gap_fd_tail_from S1 S2 S3 S4 (sdul_fd_same_from3 GR GE GS)).
Qed.
