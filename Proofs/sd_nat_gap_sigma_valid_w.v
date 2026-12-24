(* sd-natural: a weaker form of gap G3.

   NOT PROVED.  This file holds only the Definitions; there is no
   sdg_sigma_valid_w_proof yet (estimated large: generator sorts via
   Proofs.sigma_pw_trans_sort, null sorts and equations via the with_lits
   transport of Proofs.sigma_pointwise_types_pres).

   Why weaker: Proofs.sd_nat_gap_sigma_valid.sdng3_not_sigma_valid shows
   sdg_sigma_valid is false: Sigma(h) can send a labelled null to an
   external value from M's attribute images that no equation of
   Sigma(I2) mentions, so it has no sort in col_to_kb (kb_obj_entries),
   and an equation of Sigma(I1) can map to an equation on such a value,
   which is then not provable either (provable is well-sorted).

   sdn_tf_valid_w is sdn_tf_valid with conjuncts 4 (null sorts) and 5
   (equations) read with accepted external values added
   (Spec.sigma_pointwise.lit_sort / lit_provable, lok = lit_ok of the
   target's schema).  Conjuncts 1-3 are unchanged: generator images are
   entity-sorted and carry no external values. *)
From Stdlib Require Import List.
From CqlCoq Require Import Spec.base_term_type Spec.base_instance Spec.base_transform
  Spec.base_collage Spec.base_saturate_correct Spec.base_decide_sound
  Spec.base_transform_id_comp Spec.base_transform_check Spec.sigma_pointwise
  Spec.sigma_trans Spec.sd_natural.
Import ListNotations.

Definition sdn_tf_valid_w {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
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
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> obj_verdict)
    (h : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) : Prop :=
  let th := col_theory (inst_collage (tf_dst h)) in
  let lok := lit_ok java_tys obj_test (inst_sch (tf_dst h)) in
  tf_total Gen1_eq_dec Sk1_eq_dec h /\
  tf_names_in_dst Gen1_eq_dec Sk1_eq_dec h /\
  (forall g en v,
     maps_to (inst_gens (tf_src h)) g en ->
     tf_gen_img Gen1_eq_dec h g = Some v ->
     sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
       Sk2_eq_dec Obj_eq_dec En_eq_dec th [] v = Some (inr en)) /\
  (forall s ty v,
     maps_to (inst_sks (tf_src h)) s ty ->
     tf_sk_img Sk1_eq_dec h s = Some v ->
     lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
       Sk2_eq_dec Obj_eq_dec En_eq_dec th lok [] v (inl ty)) /\
  tf_respects_eqs Gen1_eq_dec Sk1_eq_dec
    (lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
       Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec th lok [])
    h.

(* G3 weakened: the same hypotheses as Proofs.sd_gaps.sdg_sigma_valid,
   conclusion sdn_tf_valid_w. *)
Definition sdg_sigma_valid_w : Prop :=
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
    sdn_tf_valid_w V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      En2_eq_dec java_tys obj_test (Spec.sigma_trans.sto_trans s).
