(* Gaps for sd-natural (reduction run).  Each Definition below
   is ONE fact about the computations (delta_trans, delta_inst,
   sigma_tables / sigma_trans, sd_unit, sd_counit, saturation tables,
   tf_apply, pres_provable), not about the naturality squares.  None is
   proved here; Proofs/sd_natural.v proves the squares FROM them
   (sd_unit_natural_from, sd_counit_natural_from).

   Imports: Spec files and the standard library only. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_sound Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform Spec.base_transform_id_comp
  Spec.base_transform_check Spec.base_saturate_correct Spec.base_translate
  Spec.base_instance_check Spec.delta_inst Spec.delta_trans Spec.sigma_tables
  Spec.sigma_trans Spec.sd_unit Spec.sd_counit Spec.sd_natural.

(* ------------------------------------------------------------------ *)
(* G1. Delta on a transform finishes.                                  *)
(* ------------------------------------------------------------------ *)

(* t: P1 -> P2 is a valid transform of T-instances (T = M's target), J1
   and J2 are tables that present P1 and P2, A1 and A2 are the type
   algebras talg_of reads off them (from P's own collage, or from the
   collage sigma_tables uses), and delta_M finishes on both.  Then
   delta_M(t) finishes. *)
Definition sdg_dt_finishes : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1
                Gen2 Sk2 Obj)
         (J1 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)
         (A1 : Spec.base_talg.talg V Ty Sym Sk1 Att2 Obj)
         (J2 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)
         (A2 : Spec.base_talg.talg V Ty Sym Sk2 Att2 Obj)
         (Z1 : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)
         (Z2 : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)
         (o1 : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk1 Att2 Obj)
         (o2 : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk2 Att2 Obj),
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.base_instance.inst_sch (Spec.base_transform.tf_src t)
      = Spec.base_mapping.map_dst M ->
    Spec.base_instance.inst_sch (Spec.base_transform.tf_dst t)
      = Spec.base_mapping.map_dst M ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.base_transform.tf_src t) J1 ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.base_transform.tf_dst t) J2 ->
    Spec.sd_natural.sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      En2_eq_dec t ->
    (Z1 = Spec.base_collage.inst_collage (Spec.base_transform.tf_src t) \/
     Z1 = Spec.sigma_tables.sigma_collage (Spec.base_transform.tf_src t)) ->
    (Z2 = Spec.base_collage.inst_collage (Spec.base_transform.tf_dst t) \/
     Z2 = Spec.sigma_tables.sigma_collage (Spec.base_transform.tf_dst t)) ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M) Z1 J1 = Spec.base_talg.ta_ok A1 ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M) Z2 J2 = Spec.base_talg.ta_ok A2 ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      M J1 A1 = Spec.delta_inst.dl_ok o1 ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      M J2 A2 = Spec.delta_inst.dl_ok o2 ->
    exists dh,
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec M t J1 A1 J2 A2
      = Spec.delta_trans.dtr_ok dh.

(* ------------------------------------------------------------------ *)
(* G2. A valid transform keeps rows.                                   *)
(* ------------------------------------------------------------------ *)

(* t: P1 -> P2 valid over one schema, J1 and J2 present P1 and P2.  For
   an entity term a of P1 whose row in J1 is x, with representative r:
   t's image of a and t's image of r have the same row in J2. *)
Definition sdg_trans_nf : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (t : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1
                Gen2 Sk2 Obj)
         (J1 : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen1 Sk1 Obj)
         (J2 : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen2 Sk2 Obj)
         (en : En) (x : nat)
         (a r : Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj)
         (b b' : Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj),
    Spec.base_instance.inst_sch (Spec.base_transform.tf_src t)
      = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst t) ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_transform.tf_src t) J1 ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_transform.tf_dst t) J2 ->
    Spec.sd_natural.sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      En_eq_dec t ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_transform.tf_src t) en a ->
    Spec.base_talg.talg_nf Fk_eq_dec Gen1_eq_dec J1 a = Some x ->
    Spec.base_saturate.sat_repr J1 x = Some r ->
    Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec t a = inl b ->
    Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec t r = inl b' ->
    Spec.base_talg.talg_nf Fk_eq_dec Gen2_eq_dec J2 b
    = Spec.base_talg.talg_nf Fk_eq_dec Gen2_eq_dec J2 b'.

(* ------------------------------------------------------------------ *)
(* G3. Sigma on a valid transform is a valid transform.                *)
(* ------------------------------------------------------------------ *)

Definition sdg_sigma_valid : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1
                Gen2 Sk2 Obj)
         (s : Spec.sigma_trans.sigma_trans_out V Ty Sym En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj),
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
      (Spec.base_transform.tf_src h) ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
      (Spec.base_transform.tf_dst h) ->
    Spec.sd_natural.sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      En1_eq_dec h ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec d1 ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec d2 ->
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o1 d1 fuel1 o2 d2 fuel2 M h = Spec.sigma_trans.str_ok s ->
    Spec.sd_natural.sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      En2_eq_dec (Spec.sigma_trans.sto_trans s).

(* ------------------------------------------------------------------ *)
(* G4. The unit on an entity term.                                     *)
(* ------------------------------------------------------------------ *)

(* For a term t of entity e of I, the unit sends t to a term provably
   equal, in delta_M(sigma_M(I)), to the generator (e, x), where x is
   the row that sigma's tables give to t translated along M. *)
Definition sdg_unit_en : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (u : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj)
         (e : En1) (t : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M) I ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec d ->
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I = Spec.sd_unit.sdu_ok u ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I e t ->
    exists w t' x,
      Spec.base_transform.tf_apply Gen_eq_dec Sk_eq_dec
        (Spec.sd_unit.sdu_out_trans u) t = inl w /\
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t
        = Spec.base_translate.tr_ok t' /\
      Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec
        (Spec.sigma_tables.sgt_out_tables (Spec.sd_unit.sdu_out_sigma u)) t'
        = Some x /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
        En1_eq_dec (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta u))
        w (Spec.base_term.t_gen _ _ _ _ _ _ _ _ (e, x)).

(* ------------------------------------------------------------------ *)
(* G5. The unit on a term of a type.                                   *)
(* ------------------------------------------------------------------ *)

(* For a term t of type ty of I, the unit sends t to a term provably
   equal, in delta_M(sigma_M(I)), to the value that sigma's type algebra
   gives to t translated along M (delta_intoY), read as a term of
   delta_M(sigma_M(I)) (dt_convert). *)
Definition sdg_unit_ty : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (u : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj)
         (ty : Ty) (t : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M) I ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec d ->
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I = Spec.sd_unit.sdu_ok u ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage I)) [] t = Some (inl ty) ->
    exists w t' v,
      Spec.base_transform.tf_apply Gen_eq_dec Sk_eq_dec
        (Spec.sd_unit.sdu_out_trans u) t = inl w /\
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t
        = Spec.base_translate.tr_ok t' /\
      Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        (Spec.sigma_tables.sgt_out_talg (Spec.sd_unit.sdu_out_sigma u))
        (Spec.sigma_tables.sgt_out_tables (Spec.sd_unit.sdu_out_sigma u)) t'
        = Spec.delta_inst.dl_ok v /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
        En1_eq_dec (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta u))
        w (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v).

(* ------------------------------------------------------------------ *)
(* G6. A valid transform keeps sorts.                                  *)
(* ------------------------------------------------------------------ *)

(* t: P1 -> P2 valid, both on one schema.  A term a of P1 of sort srt
   (empty context, P1's collage theory) is sent by t to a term of sort
   srt in P2's collage theory. *)
Definition sdg_trans_sort : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (t : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1
                Gen2 Sk2 Obj)
         (a : Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj)
         (b : Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj)
         (srt : (Ty + En)%type),
    Spec.base_instance.inst_sch (Spec.base_transform.tf_src t)
      = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst t) ->
    Spec.sd_natural.sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      En_eq_dec t ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage (Spec.base_transform.tf_src t))) [] a
    = Some srt ->
    Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec t a = inl b ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage (Spec.base_transform.tf_dst t))) [] b
    = Some srt.

(* ------------------------------------------------------------------ *)
(* G7. A labelled null of the type algebra reads back with its type.   *)
(* ------------------------------------------------------------------ *)

(* JT presents JP and JA is JP's type algebra.  A generator y of JA of
   type ty is read back (delta_reprT, CQL J.reprT) as a term of JP of
   type ty. *)
Definition sdg_reprT_sort : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (y : Spec.base_talg.talg_gen Sk Att2) (ty : Ty)
         (a : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj),
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_instance.inst_sch JP) JP ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec JP JT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch JP) (Spec.base_collage.inst_collage JP) JT
    = Spec.base_talg.ta_ok JA ->
    In (y, ty) (Spec.base_talg.talg_sks JA) ->
    Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      JT (Spec.base_term.t_sk _ _ _ _ _ _ _ _ y) = Spec.delta_inst.dl_ok a ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage JP))
      [] a = Some (inl ty).

(* ------------------------------------------------------------------ *)
(* G8. The counit on a term of a type.                                 *)
(* ------------------------------------------------------------------ *)

(* For a term b of type ty of J, read b into J's type algebra
   (delta_intoY, CQL intoY), view the result as a term of delta_M(J)
   (dt_convert), translate it along M (as sigma_trans does): the counit
   applies to it, and gives a term provably equal to b in J. *)
Definition sdg_counit_ty : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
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
         (k : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj)
         (b : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj) (ty : Ty)
         (v : Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj),
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_dst M) JP ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec
      dJ fuelJ JP = Spec.base_saturate.run_ok JT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch JP) (Spec.base_collage.inst_collage JP) JT
    = Spec.base_talg.ta_ok JA ->
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv d fuel M JP JT JA = Spec.sd_counit.sdr_ok k ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage JP))
      [] b = Some (inl ty) ->
    Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec JA JT b
    = Spec.delta_inst.dl_ok v ->
    exists u w,
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
        (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v)
      = Spec.base_translate.tr_ok u /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        (Spec.sd_counit.sdo_trans k) u = inl w /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec JP w b.
