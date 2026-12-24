(* sd-natural (repair r1): the K-weakened validity of a
   transform, and the K forms of the gaps G1L, G2L, G3L.

   G3L (Proofs.sd_nat_lits_gaps.sdnl_gap_sigma_valid) is false
   (Examples/sd_natural_g3l_break.v): its fifth conjunct reads Sigma_M(h)'s
   equations with pu_eq_with... [] and a literal of M may be needed in
   the derivation.  The repair reads the equations conjunct with a list K
   of extra declared literals:
     sdnl_tf_valid_lits_K K t   Spec.sd_natural_lits.sdn_tf_valid_lits,
                                copied, with only the last conjunct's js
                                changed from [] to K
     sdnl_valid_K_nil           sdn_tf_valid_lits t <->..._K [] t (proved)
     sdnl_M_lits M              literals (term_objs) of M's attribute images
                                and of the equations of M's source schema
     G1L' sdnl_gap_dt_finishes_K   G1L with hypothesis..._K K t (PROVED:
                                copy of Proofs.sd_univ_lits_dt_finishes,
                                which never reads the equations conjunct)
     G2L' sdnl_gap_trans_nf_K   G2L with hypothesis..._K K t (PROVED:
                                sdnl_gap_trans_nf_K_proof, a port of
                                sdulft_B_nf with js:= K ++ sdulft_js t)
     G3L' sdnl_gap_sigma_valid_K   G3L concluding
..._K (sdnl_M_lits M) (sto_trans s)
                                (open; assembly in Proofs/sd_nat_lits_g3k_iface.v) *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform Spec.delta_inst.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_saturate_correct
  Spec.base_decide_sound Spec.base_decide_cong Spec.sd_natural
  Spec.talg_gens_exact Spec.delta_trans Spec.base_schema_check
  Spec.sigma_tables Spec.base_decide_free Spec.sd_natural_lits
  Spec.pi_universal Spec.pi_inst Spec.base_transform_check
  Spec.map_respects_lits Spec.sigma_trans Spec.prov_eq_cong_declared
  Spec.declare_monotone.
From CqlCoq Require Proofs.base_term Proofs.base_term_type Proofs.base_talg
  Proofs.delta_functor Proofs.delta_inst_valid Proofs.talg_gens_exact
  Proofs.sigma_pointwise Proofs.talg_nf_sorts
  Proofs.map_trans_respects_tables Proofs.sd_tri_gap_dt_gens
  Proofs.sd_gaps Proofs.sd_nat_gap_dt_finishes Proofs.declare_monotone
  Proofs.sd_univ_lits_entity Proofs.sd_univ_lits_reduce
  Proofs.sd_univ_lits_fs_tail Proofs.sd_nat_gap_trans_nf
  Proofs.delta_pres_shift_eqs_reduce Proofs.delta_pres_shift_eqs_reduce2
  Proofs.delta_pres_shift_eqs_gap_cong Proofs.sd4_ent_conserv.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The K-weakened validity.                                            *)
(* ------------------------------------------------------------------ *)

Definition sdnl_tf_valid_lits_K {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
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
    (K : list (Obj * Ty))
    (h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2
           Sk2 Obj)
    : Prop :=
  Spec.base_transform_id_comp.tf_total Gen1_eq_dec Sk1_eq_dec h /\
  Spec.base_transform_id_comp.tf_names_in_dst Gen1_eq_dec Sk1_eq_dec h /\
  (forall g en v,
     Spec.base_term_type.maps_to
       (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h)) g en ->
     Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some v ->
     Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
       Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
       En_eq_dec (Spec.base_transform.tf_dst h) [] v
     = Some (inr en)) /\
  (forall s ty v,
     Spec.base_term_type.maps_to
       (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h)) s ty ->
     Spec.base_transform.tf_sk_img Sk1_eq_dec h s = Some v ->
     Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
       Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
       En_eq_dec (Spec.base_transform.tf_dst h) [] v
     = Some (inl ty)) /\
  Spec.base_transform_check.tf_respects_eqs Gen1_eq_dec Sk1_eq_dec
    (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
       Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
       En_eq_dec (Spec.base_transform.tf_dst h) K)
    h.

(* With K = [] it is the validity, word for word. *)
Lemma sdnl_valid_K_nil {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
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
    (h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2
           Sk2 Obj) :
  Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec h
  <->
  sdnl_tf_valid_lits_K java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Obj_eq_dec En_eq_dec [] h.
Proof. split; intro H; exact H. Qed.

(* The literals M brings in: those of its attribute images and those of
   the equations of its source schema (term_objs, all of them, accepted
   or not). *)
Definition sdnl_M_lits {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    : list (Obj * Ty) :=
  flat_map (fun p => Spec.base_collage.term_objs
                       (Spec.base_mapping.ai_term (snd p)))
    (Spec.base_mapping.map_atts M)
  ++ flat_map (fun e => Spec.base_collage.term_objs
                          (Spec.base_schema.sch_eq_lhs e)
                        ++ Spec.base_collage.term_objs
                             (Spec.base_schema.sch_eq_rhs e))
       (Spec.base_schema.sch_eqs (Spec.base_mapping.map_src M)).

(* ------------------------------------------------------------------ *)
(* The K forms of G1L, G2L, G3L (statements).                          *)
(* ------------------------------------------------------------------ *)

Definition sdnl_gap_dt_finishes_K : Prop :=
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
         (o2 : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk2 Att2 Obj)
         (K : list (Obj * Ty)),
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
    sdnl_tf_valid_lits_K java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      En2_eq_dec K t ->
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

Definition sdnl_gap_trans_nf_K : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (t : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1
                Gen2 Sk2 Obj)
         (J1 : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen1 Sk1 Obj)
         (J2 : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen2 Sk2 Obj)
         (en : En) (x : nat)
         (a r : Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj)
         (b b' : Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj)
         (K : list (Obj * Ty)),
    Spec.base_instance.inst_sch (Spec.base_transform.tf_src t)
      = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst t) ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_transform.tf_src t) J1 ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_transform.tf_dst t) J2 ->
    sdnl_tf_valid_lits_K java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      En_eq_dec K t ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_transform.tf_src t) en a ->
    Spec.base_talg.talg_nf Fk_eq_dec Gen1_eq_dec J1 a = Some x ->
    Spec.base_saturate.sat_repr J1 x = Some r ->
    Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec t a = inl b ->
    Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec t r = inl b' ->
    Spec.base_talg.talg_nf Fk_eq_dec Gen2_eq_dec J2 b
    = Spec.base_talg.talg_nf Fk_eq_dec Gen2_eq_dec J2 b'.

Definition sdnl_gap_sigma_valid_K : Prop :=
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
    Spec.map_respects_lits.map_respects_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
      (Spec.base_transform.tf_src h) ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
      (Spec.base_transform.tf_dst h) ->
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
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
    sdnl_tf_valid_lits_K java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      En2_eq_dec (sdnl_M_lits M) (Spec.sigma_trans.sto_trans s).

(* ------------------------------------------------------------------ *)
(* G1L', proved: Proofs.sd_univ_lits_dt_finishes.sdul_dt_finishes_proof *)
(* copied; only the binder K is new (the proof never reads the         *)
(* equations conjunct).                                                *)
(* ------------------------------------------------------------------ *)

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma sdnl_gap_dt_finishes_K_proof : sdnl_gap_dt_finishes_K.
Proof.
  unfold sdnl_gap_dt_finishes_K.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec java_tys obj_test fk_var M t J1 A1 J2 A2 Z1 Z2
    o1 o2 K HMok Hs1 Hs2 HJ1 HJ2 Hval HZ1 HZ2 HA1 HA2 Hd1 Hd2.
  destruct HMok as [_ [Hwf2 _]].
  destruct Hwf2 as [_ [_ [Hka [Hatts _]]]].
  destruct Hval as [[Htg Hts] [_ [Hgs [Hss _]]]].
  destruct HJ1 as [J1Nd [J1Row [J1Nf _]]].
  destruct HJ2 as [J2Nd [J2Row [J2Nf _]]].
  assert (EZ1 : col_sks Z1 = inst_sks (Spec.base_transform.tf_src t))
    by (destruct HZ1 as [E|E]; subst Z1; reflexivity).
  assert (EZ2 : col_sks Z2 = inst_sks (Spec.base_transform.tf_dst t))
    by (destruct HZ2 as [E|E]; subst Z2; reflexivity).
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M _ _ _ Hd1)
    as [E1g E1s].
  (* the chain hypotheses *)
  assert (Hfks : col_fks (inst_collage (Spec.base_transform.tf_src t))
                 = col_fks (inst_collage (Spec.base_transform.tf_dst t))).
  { cbn [inst_collage col_fks sch_collage]. rewrite Hs1, Hs2. reflexivity. }
  assert (Hgen : forall g e,
      assoc_lookup Gen1_eq_dec g
        (col_gens (inst_collage (Spec.base_transform.tf_src t))) = Some e ->
      exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec t g = Some u /\
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
          Obj_eq_dec En2_eq_dec (Spec.base_transform.tf_dst t) e u).
  { intros g e Hge.
    cbn [inst_collage col_gens sch_collage app] in Hge.
    pose proof (proj1 (Proofs.base_term_type.assoc_lookup_correct_proof
                         _ _ Gen1_eq_dec _ _ _) Hge) as Hm.
    destruct (Htg g (ex_intro _ e (Proofs.sd_tri_gap_dt_gens.sdg2_assoc_in
                                     _ _ _ _ Hge))) as [u Hu].
    exists u. split; [exact Hu|].
    exact (Proofs.sd_univ_lits_entity.sdule_pu_ent V_eq_dec Ty_eq_dec
             Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
             Obj_eq_dec En2_eq_dec _ java_tys obj_test _ _ _ [] u e
             (Hgs g e u Hm Hu)). }
  pose proof (Proofs.sd_tri_gap_dt_gens.sdg2_chain En1 Fk1 Att1 V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
                Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec
                _ _ t Hfks Hgen) as Chain.
  (* generators *)
  assert (Hgens : exists gs,
    Spec.delta_trans.dt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj
      (Spec.delta_trans.delta_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
         Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec t J1 J2)
      (inst_gens (Spec.delta_inst.dlo_pres o1))
    = Spec.delta_trans.dtr_ok gs).
  { apply Proofs.sd_nat_gap_dt_finishes.sdng1_dt_map. intros [r en] Hp.
    rewrite E1g in Hp.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M _ _ _ r en Hd1)
                Hp)
      as [_ [en2 [x [_ [Hx Er]]]]].
    subst r.
    apply (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)) in Hx.
    destruct Hx as [a Ha].
    pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ J1Nd Ha) as Hrepr.
    destruct (Chain a en2 (J1Row _ _ _ Ha)) as [b [Hb Hpb]].
    destruct (J2Nf en2 b Hpb) as [y [ry [Hy _]]].
    exists ((en, x), t_gen (en, y)).
    unfold Spec.delta_trans.delta_trans_gen. cbn [fst snd].
    rewrite Hrepr.
    cbn [Spec.delta_inst.dl_of_option Spec.delta_trans.dt_of_src
         Spec.delta_trans.dt_bind].
    rewrite Hb. cbn [Spec.delta_trans.dt_bind].
    rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf, Hy. reflexivity. }
  (* labelled nulls *)
  assert (Hsks : exists ss,
    Spec.delta_trans.dt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj
      (Spec.delta_trans.delta_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
         Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
         Gen2_eq_dec Sk2_eq_dec t J1 J2 A2)
      (inst_sks (Spec.delta_inst.dlo_pres o1))
    = Spec.delta_trans.dtr_ok ss).
  { apply Proofs.sd_nat_gap_dt_finishes.sdng1_dt_map. intros [y ty] Hp.
    rewrite E1s in Hp.
    destruct (Proofs.talg_gens_exact.talg_of_gens_exact_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA1) as [Hdecl _].
    pose proof (Hdecl _ _ Hp) as Hy.
    destruct y as [s|[x att]].
    - (* a labelled null of P1 *)
      destruct Hy as [_ Hkl]. rewrite EZ1 in Hkl.
      rewrite Proofs.talg_nf_sorts.tns_kl_al in Hkl.
      pose proof (proj1 (Proofs.base_term_type.assoc_lookup_correct_proof
                           _ _ Sk1_eq_dec _ _ _) Hkl) as Hm.
      destruct (Hts s (ex_intro _ ty (Proofs.sd_tri_gap_dt_gens.sdg2_assoc_in
                                       _ _ _ _ Hkl))) as [v Hv].
      pose proof (Hss s ty v Hm Hv) as Hsv.
      unfold Spec.pi_universal.pu_sort_with in Hsv.
      rewrite Proofs.declare_monotone.dm_pu_th in Hsv.
      unfold Spec.base_decide_sound.sort_of,
        Spec.base_saturate_correct.col_theory in Hsv.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec
                  (Spec.pi_inst.pi_declare
                     (inst_collage (Spec.base_transform.tf_dst t))
                     (Spec.declare_monotone.dm_declared java_tys obj_test
                        Ty_eq_dec (Spec.base_transform.tf_dst t) [] [v]))
                  J2 A2)
        with (b := v) (ty := ty) as [w Hw].
      + (* nulls of P2 *)
        intros s2 ty2 Hin.
        cbn [Spec.pi_inst.pi_declare inst_collage col_sks sch_collage app] in Hin.
        destruct (Proofs.sigma_pointwise.pw_key_lookup_some Sk2_eq_dec _ _ _ Hin)
          as [ty3 Hk3].
        exists ty3.
        eapply Proofs.base_talg.talg_of_null_gens_proof; [exact HA2|].
        rewrite EZ2. exact (Proofs.talg_nf_sorts.tns_kl_first _ _ _ _ Hk3).
      + (* attribute values of P2 *)
        intros a en ty2 z Hin Hz.
        cbn [Spec.pi_inst.pi_declare inst_collage col_atts sch_collage] in Hin.
        rewrite Hs2 in Hin.
        exists ty2.
        eapply Proofs.base_talg.talg_of_att_gens_proof; [exact HA2| | exact Hz |].
        * exact (proj2 (Hatts a en ty2 Hin)).
        * apply Proofs.talg_nf_sorts.tns_maps_first.
          exact (proj2 (Proofs.base_term_type.maps_to_iff_in_proof
                          _ _ Att2_eq_dec _ _ _ Hka) Hin).
      + (* entity terms of P2 *)
        intros u en Hu.
        apply (Proofs.sd_univ_lits_entity.sdule_ent_sort V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
                 Obj_eq_dec En2_eq_dec) in Hu.
        destruct (J2Nf en u Hu) as [z [rz [Hz [Hzr _]]]].
        exists z. split.
        * rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf. exact Hz.
        * apply (proj2 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)).
          exists rz. exact Hzr.
      + exact Hsv.
      + eexists.
        unfold Spec.delta_trans.delta_trans_sk. cbn [fst].
        cbn [Spec.delta_inst.delta_reprT Spec.delta_trans.dt_bind
             Spec.delta_trans.dt_of_src].
        cbn [Spec.base_transform.tf_apply]. rewrite Hv.
        rewrite Hw. cbn [Spec.delta_trans.dt_of_dst Spec.delta_trans.dt_bind].
        reflexivity.
    - (* an attribute value inr (x, att) of J1 *)
      destruct Hy as [en [Hen [Hx [Hatt _]]]].
      destruct (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _) Hx)
        as [r Hrow].
      pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ J1Nd Hrow)
        as Hrepr.
      destruct (Chain r en (J1Row _ _ _ Hrow)) as [b [Hb Hpb]].
      pose proof (Proofs.sd_nat_gap_dt_finishes.sdng1_dt_tf En1 Fk1 Att1 Gen1_eq_dec Sk1_eq_dec t r b Hb)
        as Hbt.
      destruct (J2Nf en b Hpb) as [z [rz [Hz [Hzr _]]]].
      assert (Hzin : In z (sat_en En2_eq_dec J2 en)).
      { apply (proj2 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)).
        exists rz. exact Hzr. }
      assert (Hz2 : In (inr (z, att), ty) (talg_sks A2)).
      { eapply Proofs.base_talg.talg_of_att_gens_proof;
          [exact HA2|exact Hen|exact Hzin|exact Hatt]. }
      assert (Hmem : talg_gen_mem Att2_eq_dec Sk2_eq_dec (inr (z, att))
                       (talg_sks A2) = true).
      { apply (proj2 (Proofs.base_talg.talg_gen_mem_iff Att2_eq_dec Sk2_eq_dec _ _)).
        exists ty. exact Hz2. }
      eexists.
      unfold Spec.delta_trans.delta_trans_sk. cbn [fst].
      cbn [Spec.delta_inst.delta_reprT]. rewrite Hrepr.
      cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind
           Spec.delta_trans.dt_bind Spec.delta_trans.dt_of_src].
      cbn [Spec.base_transform.tf_apply]. rewrite Hbt.
      cbn [Spec.delta_inst.delta_intoY Spec.delta_inst.dl_of_option
           Spec.delta_inst.dl_bind].
      rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf, Hz.
      cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind].
      unfold talg_att_value. rewrite Hmem.
      cbn. reflexivity. }
  destruct Hgens as [gs Hgs'].
  destruct Hsks as [ss Hss'].
  eexists.
  unfold Spec.delta_trans.delta_trans.
  rewrite Hd1, Hd2.
  cbn [Spec.delta_trans.dt_of_src Spec.delta_trans.dt_of_dst
       Spec.delta_trans.dt_bind].
  rewrite Hgs'. cbn [Spec.delta_trans.dt_bind].
  rewrite Hss'. cbn [Spec.delta_trans.dt_bind].
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* G2L', proved: a port of Proofs.sd_univ_lits_fs_tail.sdulft_B_nf with *)
(* the declared list js:= K ++ sdnlk_js t.  The helpers sdulft_js,     *)
(* sdulft_js_img, sdulft_sort_to_pcd, sdulft_eq_to_pcd, sdulft_weak_valid *)
(* are copied here (with K added) so no section argument order is       *)
(* guessed.                                                             *)
(* ------------------------------------------------------------------ *)

Section WK.
  Import Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
  Context (Vd   : forall x y : V,   {x = y} + {x <> y}).
  Context (Tyd  : forall x y : Ty,  {x = y} + {x <> y}).
  Context (Symd : forall x y : Sym, {x = y} + {x <> y}).
  Context (Fkd  : forall x y : Fk,  {x = y} + {x <> y}).
  Context (Attd : forall x y : Att, {x = y} + {x <> y}).
  Context (Gen1d : forall x y : Gen1, {x = y} + {x <> y}).
  Context (Sk1d  : forall x y : Sk1,  {x = y} + {x <> y}).
  Context (Gen2d : forall x y : Gen2, {x = y} + {x <> y}).
  Context (Sk2d  : forall x y : Sk2,  {x = y} + {x <> y}).
  Context (Objd : forall x y : Obj, {x = y} + {x <> y}).
  Context (End  : forall x y : En,  {x = y} + {x <> y}).
  Context (java_tys : list (Ty * Cls))
          (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict).

  Local Abbreviation ptv2 := (fun (P : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj)
      (ts : list (term V Ty Sym Fk Att Gen2 Sk2 Obj)) =>
    Spec.pi_universal.pu_term_values java_tys obj_test Tyd
      (Spec.base_sig.sig_sorts (col_sig (inst_collage P))) ts).

  Lemma sdnlk_ptv_incl : forall {G S : Type} (sorts : list Ty)
      (ts1 ts2 : list (term V Ty Sym Fk Att G S Obj)),
    incl ts1 ts2 ->
    incl (Spec.pi_universal.pu_term_values java_tys obj_test Tyd sorts ts1)
         (Spec.pi_universal.pu_term_values java_tys obj_test Tyd sorts ts2).
  Proof.
    intros G S sorts ts1 ts2 H x Hx.
    unfold Spec.pi_universal.pu_term_values in *.
    apply filter_In in Hx. destruct Hx as [Hx Hf].
    apply filter_In. split; [|exact Hf].
    apply in_flat_map in Hx. destruct Hx as [t [Ht Hx]].
    apply in_flat_map. exists t. split; [apply H; exact Ht|exact Hx].
  Qed.

  Lemma sdnlk_assoc_in : forall {Kt X : Type}
      (kd : forall x y : Kt, {x = y} + {x <> y}) (l : list (Kt * X)) k v,
    assoc_lookup kd k l = Some v -> In (k, v) l.
  Proof.
    intros Kt X kd l k v. induction l as [|[k' v'] l IH]; intro H;
      [discriminate H|].
    simpl in H. destruct (kd k k') as [->|n].
    - injection H as ->. left. reflexivity.
    - right. exact (IH H).
  Qed.

  Lemma sdnlk_pcd_as_pu : forall (P : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj) js,
    Spec.prov_eq_cong_declared.pcd_th_dst P js
    = Spec.pi_universal.pu_th_with java_tys obj_test Tyd P js [].
  Proof.
    intros P js. unfold Spec.prov_eq_cong_declared.pcd_th_dst,
      Spec.pi_universal.pu_th_with.
    cbn [Spec.pi_universal.pu_term_values flat_map filter].
    rewrite app_nil_r. reflexivity.
  Qed.

  Lemma sdnlk_sort_to_pcd : forall (P : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj)
      js u s,
    incl (ptv2 P [u]) js ->
    Spec.pi_universal.pu_sort_with java_tys obj_test Vd Tyd Symd Fkd Attd
      Gen2d Sk2d Objd End P [] u = Some s ->
    Spec.prov_eq_cong_declared.pcd_sort Vd Tyd Symd Fkd Attd Gen2d Sk2d Objd
      End (Spec.prov_eq_cong_declared.pcd_th_dst P js) u = Some s.
  Proof.
    intros P js u s Hi H.
    unfold Spec.prov_eq_cong_declared.pcd_sort. rewrite sdnlk_pcd_as_pu.
    unfold Spec.pi_universal.pu_sort_with in H.
    refine (Proofs.declare_monotone.declare_monotone_th_with_sort_proof
              _ _ _ _ _ _ _ _ _ _ java_tys obj_test Vd Tyd Symd Fkd Attd
              Gen2d Sk2d Objd End P [] js [u] [] [] u s _ H).
    unfold Spec.declare_monotone.dm_declared. cbn [app].
    intros x Hx. apply in_app_iff. left. apply Hi. exact Hx.
  Qed.

  (* the K step: an equation provable with K declared is provable in
     pcd_th_dst P js once K and the values of l, r are in js *)
  Lemma sdnlk_eq_to_pcd : forall (P : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj)
      (K js : list (Obj * Ty)) l r,
    incl K js ->
    incl (ptv2 P [l; r]) js ->
    Spec.pi_universal.pu_eq_with java_tys obj_test Vd Tyd Symd Fkd Attd
      Gen2d Sk2d Objd End P K l r ->
    Spec.prov_eq_cong_declared.pcd_eq Vd Tyd Symd Fkd Attd Gen2d Sk2d Objd
      End (Spec.prov_eq_cong_declared.pcd_th_dst P js) l r.
  Proof.
    intros P K js l r HK Hi H.
    unfold Spec.prov_eq_cong_declared.pcd_eq. rewrite sdnlk_pcd_as_pu.
    unfold Spec.pi_universal.pu_eq_with in H.
    refine (Proofs.declare_monotone.declare_monotone_th_with_provable_proof
              _ _ _ _ _ _ _ _ _ _ java_tys obj_test Vd Tyd Symd Fkd Attd
              Gen2d Sk2d Objd End P K js [l; r] [] [] l r _ H).
    unfold Spec.declare_monotone.dm_declared. cbn [app]. rewrite app_nil_r.
    intros x Hx. apply in_app_iff in Hx.
    destruct Hx as [Hx|Hx]; [apply HK; exact Hx|apply Hi; exact Hx].
  Qed.

  Definition sdnlk_imgs (g : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    : list (term V Ty Sym Fk Att Gen2 Sk2 Obj) :=
    map snd (tf_gens g) ++ map snd (tf_sks g) ++
    flat_map (fun e =>
      match tf_apply Gen1d Sk1d g (ieq_lhs e), tf_apply Gen1d Sk1d g (ieq_rhs e) with
      | inl l, inl r => [l; r]
      | _, _ => []
      end) (inst_eqs (tf_src g)).

  Definition sdnlk_js (K : list (Obj * Ty))
      (g : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    : list (Obj * Ty) :=
    K ++ (Proofs.delta_pres_shift_eqs_reduce2.dpse_col_values (tf_src g)
          ++ ptv2 (tf_dst g) (sdnlk_imgs g)).

  Lemma sdnlk_js_img : forall K g ts,
    incl ts (sdnlk_imgs g) -> incl (ptv2 (tf_dst g) ts) (sdnlk_js K g).
  Proof.
    intros K g ts Hi x Hx. unfold sdnlk_js. apply in_app_iff. right.
    apply in_app_iff. right.
    exact (sdnlk_ptv_incl _ _ _ Hi x Hx).
  Qed.

  Lemma sdnlk_weak_valid : forall K g,
    sdnl_tf_valid_lits_K java_tys obj_test Vd Tyd Symd Fkd
      Attd Gen1d Sk1d Gen2d Sk2d Objd End K g ->
    @Proofs.delta_pres_shift_eqs_reduce.dpse_weak_valid V Ty En Sym Fk Att
      Gen1 Sk1 Gen2 Sk2 Obj Vd Tyd Symd Fkd Attd Gen1d Sk1d Gen2d Sk2d Objd
      End (sdnlk_js K g) g.
  Proof.
    intros K g [[Htg Hts] [_ [Hgs [Hss Hresp]]]].
    split; [|split].
    - intros g0 en Hm.
      destruct (Htg g0 (Proofs.sd_nat_gap_trans_nf.sdng2_maps_to_has_key _ _ _ Hm))
        as [v Hv].
      exists v. split; [exact Hv|].
      apply sdnlk_sort_to_pcd; [|exact (Hgs g0 en v Hm Hv)].
      apply sdnlk_js_img. intros t [<-|[]].
      unfold sdnlk_imgs. apply in_app_iff. left.
      apply in_map_iff. exists (g0, v). split; [reflexivity|].
      exact (sdnlk_assoc_in _ _ _ _ Hv).
    - intros s0 ty Hm.
      destruct (Hts s0 (Proofs.sd_nat_gap_trans_nf.sdng2_maps_to_has_key _ _ _ Hm))
        as [v Hv].
      exists v. split; [exact Hv|].
      apply sdnlk_sort_to_pcd; [|exact (Hss s0 ty v Hm Hv)].
      apply sdnlk_js_img. intros t [<-|[]].
      unfold sdnlk_imgs. apply in_app_iff. right. apply in_app_iff. left.
      apply in_map_iff. exists (s0, v). split; [reflexivity|].
      exact (sdnlk_assoc_in _ _ _ _ Hv).
    - intros e He _.
      destruct (Hresp e He) as [l [r [[Hl Hr] Hlr]]].
      unfold Spec.base_transform_check.tfc_trans in Hl, Hr.
      exists l, r. split; [exact Hl|]. split; [exact Hr|].
      apply (sdnlk_eq_to_pcd _ K); [| |exact Hlr].
      + intros x Hx. unfold sdnlk_js. apply in_app_iff. left. exact Hx.
      + apply sdnlk_js_img. intros t Ht.
        unfold sdnlk_imgs. apply in_app_iff. right. apply in_app_iff. right.
        apply in_flat_map. exists e. split; [exact He|].
        rewrite Hl, Hr. exact Ht.
  Qed.

  Lemma sdnlk_B_nf :
    forall (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
           (J1 : sat_tables V Ty En Sym Fk Att Gen1 Sk1 Obj)
           (J2 : sat_tables V Ty En Sym Fk Att Gen2 Sk2 Obj)
           (en : En) (x : nat)
           (a r : term V Ty Sym Fk Att Gen1 Sk1 Obj)
           (b b' : term V Ty Sym Fk Att Gen2 Sk2 Obj)
           (K : list (Obj * Ty)),
    inst_sch (tf_src t) = inst_sch (tf_dst t) ->
    Spec.base_saturate_correct.sat_presents Vd Tyd Symd Fkd Attd Gen1d Sk1d
      Objd End (tf_src t) J1 ->
    Spec.base_saturate_correct.sat_presents Vd Tyd Symd Fkd Attd Gen2d Sk2d
      Objd End (tf_dst t) J2 ->
    sdnl_tf_valid_lits_K java_tys obj_test Vd Tyd Symd Fkd
      Attd Gen1d Sk1d Gen2d Sk2d Objd End K t ->
    Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gen1d Sk1d
      Objd End (tf_src t) en a ->
    talg_nf Fkd Gen1d J1 a = Some x ->
    sat_repr J1 x = Some r ->
    tf_apply Gen1d Sk1d t a = inl b ->
    tf_apply Gen1d Sk1d t r = inl b' ->
    talg_nf Fkd Gen2d J2 b = talg_nf Fkd Gen2d J2 b'.
  Proof.
    intros t J1 J2 en x a r b b' K hsch HP1 HP2 hval Ha Hx Hr Hb Hb'.
    pose proof hval as [[Htg Hts] [_ [Hgs [Hss Hresp]]]].
    destruct HP1 as (Hnd1 & Hrep1 & Hall1 & _ & _ & _).
    destruct HP2 as (_ & _ & Hall2 & Hone2 & _ & _).
    destruct (Hall1 en a Ha) as [x' [r' [Hx' [Hin' Hp']]]].
    rewrite <- Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf in Hx'.
    rewrite Hx in Hx'. injection Hx' as <-.
    unfold sat_repr in Hr.
    destruct (key_lookup Nat.eq_dec x (sat_rows J1)) as [[e0 r0]|] eqn:Ek;
      [|discriminate].
    injection Hr as Er.
    pose proof (Proofs.sd_nat_gap_trans_nf.sdng2_key_lookup_in _ _ _ _ Ek) as Hin0.
    pose proof (Proofs.sd_nat_gap_trans_nf.sdng2_nodup_fst _ _ _ _ Hnd1 Hin0 Hin')
      as E0.
    injection E0 as Ee Er'. rewrite Er in Er'. subst r'.
    pose proof (Proofs.sd_univ_lits_fs_tail.sdulft_en_to_sort_with
                  Vd Tyd Symd Fkd Attd Gen1d Sk1d Objd End java_tys obj_test
                  _ _ _ Ha) as HsA.
    pose proof (Proofs.sd_univ_lits_fs_tail.sdulft_pres_to_eq_with
                  java_tys obj_test Vd Tyd Symd Fkd Attd
                  Gen1d Sk1d Objd End _ _ _ Hp') as HpA.
    assert (Hcov : Proofs.delta_pres_shift_eqs_reduce2.dpse_vals_cover
                     (sdnlk_js K t) (tf_src t) (tf_dst t)).
    { intros p Hp. left. unfold sdnlk_js. apply in_app_iff. right.
      apply in_app_iff. left. exact Hp. }
    destruct (Proofs.delta_pres_shift_eqs_gap_cong.dpse_gap_cong2_proof
                V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
                Vd Tyd Symd Fkd Attd Gen1d Sk1d Gen2d Sk2d Objd End
                (sdnlk_js K t) t Hcov hsch (sdnlk_weak_valid K t hval)
                a r (inr en) HsA HpA)
      as [u [u' [Hu [Hu' [Heq [Hsu _]]]]]].
    rewrite Hb in Hu. injection Hu as <-.
    rewrite Hb' in Hu'. injection Hu' as <-.
    assert (Hsu2 : sort_of Vd Tyd Symd Fkd Attd Gen2d Sk2d Objd End
                     (Spec.pi_universal.pu_th_with java_tys obj_test Tyd
                        (tf_dst t) (sdnlk_js K t) [b; b']) [] b = Some (inr en)).
    { unfold Spec.pi_universal.pu_sort_with in Hsu.
      refine (Proofs.declare_monotone.declare_monotone_th_with_sort_proof
                _ _ _ _ _ _ _ _ _ _ java_tys obj_test Vd Tyd Symd Fkd Attd
                Gen2d Sk2d Objd End (tf_dst t) (sdnlk_js K t) (sdnlk_js K t)
                [b] [b; b'] [] b (inr en) _ Hsu).
      unfold Spec.declare_monotone.dm_declared.
      intros y Hy. apply in_app_iff in Hy. apply in_app_iff.
      destruct Hy as [Hy|Hy]; [left; exact Hy|right].
      refine (sdnlk_ptv_incl _ [b] [b; b'] _ y Hy).
      intros z [<-|[]]. left. reflexivity. }
    pose proof (Proofs.sd4_ent_conserv.ec_F2_pu_proof V Ty En Sym Fk Att Gen2
                  Sk2 Obj Cls Vd Tyd Symd Fkd Attd Gen2d Sk2d Objd End
                  java_tys obj_test (tf_dst t) (sdnlk_js K t) [b; b'] b b' en
                  Hsu2 Heq) as Hpu.
    pose proof (Proofs.sd_univ_lits_fs_tail.sdulft_B_sort
                  Vd Tyd Symd Fkd Attd Gen1d Sk1d Gen2d Sk2d Objd End
                  java_tys obj_test t hsch Hgs a b en Ha Hb) as Kw.
    pose proof (Hrep1 x en r Hin') as Hre.
    pose proof (Proofs.sd_univ_lits_fs_tail.sdulft_B_sort
                  Vd Tyd Symd Fkd Attd Gen1d Sk1d Gen2d Sk2d Objd End
                  java_tys obj_test t hsch Hgs r b' en Hre Hb') as Kw'.
    destruct (Hall2 en b Kw) as [y [rb [Hy [Hiny Hpy]]]].
    destruct (Hall2 en b' Kw') as [y' [rb' [Hy' [Hiny' Hpy']]]].
    rewrite (Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf Fkd Gen2d J2 b).
    rewrite (Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf Fkd Gen2d J2 b').
    rewrite Hy. rewrite Hy'. f_equal.
    apply (Hone2 y y' en en rb rb' Hiny Hiny').
    eapply pv_trans; [apply pv_symm; exact Hpy|].
    eapply pv_trans; [exact Hpu|exact Hpy'].
  Qed.
End WK.

Lemma sdnl_gap_trans_nf_K_proof : sdnl_gap_trans_nf_K.
Proof.
  unfold sdnl_gap_trans_nf_K.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls Vd Tyd Symd Fkd Attd
    Gen1d Sk1d Gen2d Sk2d Objd java_tys obj_test End t J1 J2 en x a r b b' K
    hsch HP1 HP2 hval Ha Hx Hr Hb Hb'.
  eapply sdnlk_B_nf with (K := K) (x := x) (r := r) (a := a) (en := en);
    [exact hsch|exact HP1|exact HP2|exact hval|exact Ha|exact Hx|exact Hr
    |exact Hb|exact Hb'].
Qed.

Print Assumptions sdnl_valid_K_nil.
Print Assumptions sdnl_gap_dt_finishes_K_proof.
Print Assumptions sdnl_gap_trans_nf_K_proof.
