(* Piece pi-fk-path-comp-wide: the interface between
   the wide long-path chain and its two Delta-side steps, as named
   Props (no proofs here). LITD is lit_provable on the collage theory of
   a Delta presentation D = dlo_pres (pp_delta P), with lit_ok of D's
   own schema: the D-side twin of WIDE. Using it, step C (the shift
   along y(ks)) and step D (the kept row alpha into I) need no
   inhabitation premise: accepted values are kept, never dropped.
   - pflw_shift_here: step C, wide (the shift h sends LITD-equal terms
     of D' to LITD-equal terms of D).
   - pflw_kept_here: step D, wide (pe_tf alpha sends LITD-equal terms
     of D to WIDE-equal terms of I).
   The _all forms quantify over every setting. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.pi_inst Spec.pi_fk_path_comp.
From CqlCoq Require Spec.base_saturate Spec.base_schema Spec.base_mapping Spec.delta_inst
  Spec.pi_universal Spec.sigma_pointwise Spec.base_collage Spec.base_instance
  Spec.base_saturate_correct Spec.base_transform Spec.base_talg Spec.delta_pres_shift_eqs
  Spec.base_term_type Spec.base_decide.

Set Warnings "-register-all".

Section IfaceW.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable cls_enum : Cls -> option (list Obj).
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
Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variables fuel size : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.


Local Abbreviation PART := (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
Local Abbreviation ELEM := (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).
Local Abbreviation LKP t := (Spec.base_saturate.key_lookup En2_eq_dec t
    (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o))).
Local Abbreviation TS := (Spec.base_mapping.map_dst M).
Local Abbreviation RD := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
Local Abbreviation YD := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).
Local Abbreviation DPRES P := (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)).
Local Abbreviation TFA T u := (Spec.base_transform.tf_apply RD YD T u).
Local Abbreviation SETTING fk_var := (Spec.pi_universal.pu_setting_pi java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o).

Local Abbreviation WIDE w v := (Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage IP))
    (Spec.sigma_pointwise.lit_ok java_tys obj_test (Spec.base_instance.inst_sch IP))
    [] w v).

(* a = b in the presentation D with some accepted values declared. *)
Definition pflw_litD
    (D : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj)
    (a b : term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
             (Spec.base_talg.talg_gen Empty_set Att2) Obj) : Prop :=
  Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    RD YD Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage D))
    (Spec.sigma_pointwise.lit_ok java_tys obj_test (Spec.base_instance.inst_sch D))
    [] a b.

(* Step C, wide: Delta_M(y(ks)) from the part P' at t' to the part P at t
   (the h of pi_fk_path_comp_long.v pfl_shift) keeps LITD. *)
Definition pflw_shift_here : Prop :=
  forall (fk_var : V) t t' ks (P P' : PART),
    SETTING fk_var ->
    LKP t = Some P -> LKP t' = Some P' ->
    pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some t' ->
    exists h,
      Spec.delta_pres_shift_eqs.dpse_tf Fk2_eq_dec (Spec.pi_inst.pp_ytab P)
        (Spec.pi_inst.pp_ytab P') ks (DPRES P') (DPRES P) = Some h
      /\ forall a b, pflw_litD (DPRES P') a b ->
         exists a' b', TFA h a = inl a' /\ TFA h b = inl b'
           /\ pflw_litD (DPRES P) a' b'.

(* Step D, wide: a row alpha of a part P sends LITD-equal terms of
   D = dlo_pres (pp_delta P) to WIDE-equal terms of I. *)
Definition pflw_kept_here : Prop :=
  forall (fk_var : V) (P : PART) (alpha : ELEM) a b,
    SETTING fk_var ->
    In P (Spec.pi_inst.po_parts o) -> In alpha (Spec.pi_inst.pp_elems P) ->
    pflw_litD (DPRES P) a b ->
    exists u u', TFA (Spec.pi_inst.pe_tf alpha) a = inl u
      /\ TFA (Spec.pi_inst.pe_tf alpha) b = inl u'
      /\ WIDE u u'.

End IfaceW.

Definition pflw_shift_all : Prop :=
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
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    pflw_shift_here V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
      M IP o.

Definition pflw_kept_all : Prop :=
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
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    pflw_kept_here V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
      M IP o.
