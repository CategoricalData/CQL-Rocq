(* Part Props for pi-universal-nodup, step pun_step_onto_HB. Definitions only, nothing assumed. pun_step_onto_HB follows
   from the five parts below (Proofs/pi_universal_nodup_s06.v,
   pun6_assemble). T_g is described by the relations pun6_TG_gens and
   pun6_TG_sks: T copies f along the Yoneda comparison of pun_yon_row.
   Generated text: the binders and hypotheses of every part are those of
   Proofs.pi_universal_nodup_iface.pun_step_onto_HB, word for word. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_onto
  Spec.pi_universal_nodup Spec.pi_universal Spec.pi_inst_complete Spec.pi_inst
  Spec.base_term Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_decide Spec.base_collage Spec.base_term_type
  Spec.base_talg Spec.base_transform Spec.base_transform_check Spec.delta_inst.
Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
Local Abbreviation t_att := Spec.base_term.t_att.
Local Abbreviation t_fk := Spec.base_term.t_fk.
Local Abbreviation t_gen := Spec.base_term.t_gen.

(* T's generator images: at each generator (s, x') of D = Delta_M(y t),
   x' a row of y(t) at e with representative w, g.w grafts to u', J has
   a row x at e with representative rx provably equal to u', (s, x) is
   a generator of Delta_M(J) of the same entity, and T and f have the
   same image there. *)
Definition pun6_TG_gens {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
    (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
    (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
    (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
    (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Gen Sk Obj)
    (T : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Gen Sk Obj)
    (g : GenJ) : Prop :=
  forall s x' en,
    Spec.base_term_type.maps_to
      (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))
      (s, x') en ->
    exists e w u' x rx u2,
      In (x', (e, w)) (Spec.base_saturate.sat_rows (Spec.pi_inst.pp_ytab P))
      /\ Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P) x' = Some w
      /\ Proofs.pi_universal_nodup_iface.pun_graft (t_gen g) w = Some u'
      /\ In (x, (e, rx)) (Spec.base_saturate.sat_rows JT)
      /\ Spec.base_saturate.sat_repr JT x = Some rx
      /\ Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u' rx
      /\ Spec.base_term_type.maps_to
           (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DJ)) (s, x) en
      /\ Spec.base_transform.tf_gen_img (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) f (s, x)
           = Some u2
      /\ Spec.base_transform.tf_gen_img (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) T (s, x')
           = Some u2.

(* The same at each null x'.att of D: f's image at x.att, x as above. *)
Definition pun6_TG_sks {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
    (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
    (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
    (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
    (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Gen Sk Obj)
    (T : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Gen Sk Obj)
    (g : GenJ) : Prop :=
  forall x' att ty,
    Spec.base_term_type.maps_to
      (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))
      (inr (x', att)) ty ->
    exists e w u' x rx u2,
      In (x', (e, w)) (Spec.base_saturate.sat_rows (Spec.pi_inst.pp_ytab P))
      /\ Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P) x' = Some w
      /\ Proofs.pi_universal_nodup_iface.pun_graft (t_gen g) w = Some u'
      /\ In (x, (e, rx)) (Spec.base_saturate.sat_rows JT)
      /\ Spec.base_saturate.sat_repr JT x = Some rx
      /\ Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u' rx
      /\ Spec.base_term_type.maps_to
           (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) (inr (x, att)) ty
      /\ Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec)
           f (inr (x, att)) = Some u2
      /\ Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
           T (inr (x', att)) = Some u2.

(* Part (a), the part of Pi_M(I) at t exists. *)
Definition pun6_HB_part : Prop :=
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
      (g : GenJ) (t : En2),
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
    exists P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj, Spec.pi_universal.pu_part En2_eq_dec o t = Some P.

(* Part (b), T_g built: a transform D = Delta_M(y t) -> I copying f along
   the Yoneda comparison (pun_yon_row): at (s, x') the image of f at
   (s, x), at x'.att the image of f at x.att, x the J row of g.(repr x'). *)
Definition pun6_HB_build : Prop :=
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
      (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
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
    exists T : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Gen Sk Obj,
      Spec.base_transform.tf_src T = Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)
      /\ Spec.base_transform.tf_dst T = IP
      /\ pun6_TG_gens java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g
      /\ pun6_TG_sks java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g.

(* Part (c), T respects D's foreign-key equations (s03_cls first kind). *)
Definition pun6_HB_fkeqs : Prop :=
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
    pun6_TG_gens java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g ->
    pun6_TG_sks java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g ->
    forall r en k e2 r',
      In (r, en) (Spec.delta_inst.dlo_rows (Spec.pi_inst.pp_delta P)) ->
      In (k, e2) (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                    (Spec.base_mapping.map_src M) en) ->
      Spec.delta_inst.delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
        Fk1_eq_dec Fk2_eq_dec M (Spec.pi_inst.pp_ytab P) k r = Spec.delta_inst.dl_ok r' ->
      exists l r0, Spec.base_transform_check.tfc_images (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) T
                     (@Spec.base_instance.Build_inst_eq V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj (t_fk k (t_gen r)) (t_gen r')) l r0 /\ (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) l r0.

(* Part (d), T respects D's attribute equations (s03_cls second kind). *)
Definition pun6_HB_atteqs : Prop :=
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
    pun6_TG_gens java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g ->
    pun6_TG_sks java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g ->
    forall r en att ty v em,
      In (r, en) (Spec.delta_inst.dlo_rows (Spec.pi_inst.pp_delta P)) ->
      In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                      (Spec.base_mapping.map_src M) en) ->
      Spec.delta_inst.delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
        Att1_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
        Spec.base_talg.empty_set_eq_dec M (Spec.pi_inst.pp_ytab P) YA att r
        = Spec.delta_inst.dl_ok v ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj v = Spec.delta_inst.dl_ok em ->
      exists l r0, Spec.base_transform_check.tfc_images (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) T
                     (@Spec.base_instance.Build_inst_eq V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj (t_att att (t_gen r)) em) l r0 /\ (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) l r0.

(* Part (e), T respects D's type-algebra equations (s03_cls third kind). *)
Definition pun6_HB_taeqs : Prop :=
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
    pun6_TG_gens java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g ->
    pun6_TG_sks java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g ->
    forall a b ea eb,
      In (a, b) (Spec.base_talg.talg_eqs YA) ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj a = Spec.delta_inst.dl_ok ea ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj b = Spec.delta_inst.dl_ok eb ->
      exists l r0, Spec.base_transform_check.tfc_images (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) T
                     (@Spec.base_instance.Build_inst_eq V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj ea eb) l r0 /\ (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) l r0.

