(* Status: PARTLY FALSE AS STATED. The counit square (sd_counit_natural) is
   proved in Proofs/sd_natural_counit.v. The unit square (sd_unit_natural) is
   false: Proofs/sd_nat_refute_unit.v proves its negation. Both squares are
   restated and proved in Spec/sd_natural_lits.v, which uses the hypothesis
   definitions of this file. *)
(* Piece sd-natural: the unit and the counit of Sigma -| Delta are
   natural.
   For a schema mapping M: S -> T,
     - unit square: for a transform h: I1 -> I2 of S-instances, the unit
       of I1 followed by delta_M(sigma_M(h)) is the same transform as h
       followed by the unit of I2;
     - counit square: for a transform h: J1 -> J2 of T-instances,
       sigma_M(delta_M(h)) followed by the counit of J2 is the same
       transform as the counit of J1 followed by h;
   for inputs where the sigma runs finish.
   "The same transform" is tf_prov_same, defined here: same source, same
   target, and for every generator and labelled null of the source the
   two images are provably equal in the target (provable from the
   equations of the target's collage, in the empty context:
   Spec.base_saturate_correct.pres_provable). Not term for term.
   The parts of each square are the computations: Spec.sd_unit
.sd_unit, Spec.sd_counit.sd_counit, Spec.sigma_trans.sigma_trans,
   Spec.delta_trans.delta_trans and Spec.base_transform_id_comp.tf_comp.
   Each square uses one option block (divergence options, decider, step
   limit) per side: the source side's block for the unit or counit of
   the source instance and for sigma's first block, the target side's
   for the target instance and sigma's second block.
   Hypotheses, each explicit: M is a schema mapping between well-formed
   schemas over one typeside that respects the source schema's
   equations; the two instances are well formed and on the schema
   (M's source for the unit square, M's target for the counit square);
   h is a transform between them (an image for every generator and
   labelled null, of the declared sort, naming only the target's
   generators and labelled nulls, and respecting the source's equations
   up to provable equality in the target); every decider a run
   saturates with answers rightly whenever it is built.
   Not here: the definitions of unit, counit, sigma and delta on
   transforms; validity of unit and counit; the triangle laws; runs
   that do not finish.*)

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
  Spec.sd_counit.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Equality of transforms.                                             *)
(* ------------------------------------------------------------------ *)

(* T and T' are the same transform up to the target's equations: the
   same source presentation, the same target presentation, and for
   every generator g and every labelled null s declared in the source,
   both have an image and the two images are provably equal in the
   target presentation (Spec.base_saturate_correct.pres_provable: from
   all of the target collage's equations, in the empty context). *)
Definition tf_prov_same {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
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
    (T T' : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2
              Sk2 Obj)
    : Prop :=
  Spec.base_transform.tf_src T = Spec.base_transform.tf_src T' /\
  Spec.base_transform.tf_dst T = Spec.base_transform.tf_dst T' /\
  (forall g,
     Spec.base_term_type.has_key
       (Spec.base_instance.inst_gens (Spec.base_transform.tf_src T)) g ->
     exists v v',
       Spec.base_transform.tf_gen_img Gen1_eq_dec T g = Some v /\
       Spec.base_transform.tf_gen_img Gen1_eq_dec T' g = Some v' /\
       Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_transform.tf_dst T) v v') /\
  (forall s,
     Spec.base_term_type.has_key
       (Spec.base_instance.inst_sks (Spec.base_transform.tf_src T)) s ->
     exists v v',
       Spec.base_transform.tf_sk_img Sk1_eq_dec T s = Some v /\
       Spec.base_transform.tf_sk_img Sk1_eq_dec T' s = Some v' /\
       Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_transform.tf_dst T) v v').

(* ------------------------------------------------------------------ *)
(* The hypotheses, named.                                              *)
(* ------------------------------------------------------------------ *)

(* A decider for collages answers rightly whenever it is built: for any
   step limit and any collage Z, a built question function answers
   rightly for the theory of Z (Spec.base_decide_sound.answers_right on
   Spec.base_saturate_correct.col_theory Z). A refusal claims nothing. *)
Definition sdn_decider_right {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
           (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
    : Prop :=
  forall (fuel : nat)
         (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
         (q : Spec.base_decide.question_fn V Ty En Sym Fk Att Gen Sk Obj),
    d fuel Z = Spec.base_decide.built_ok q ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory Z) q.

(* M is a schema mapping S -> T over one typeside: S and T are well-
   formed schemas, they have the same typeside, and M is a well-formed
   mapping between them. fk_var is the variable name the mapping check
   reads foreign-key images with. *)
Definition sdn_mapping_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (fk_var : V)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    : Prop :=
  Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_src M)
  /\ Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_dst M)
  /\ Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)
     = Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)
  /\ Spec.base_mapping_check.map_wf java_tys obj_test fk_var M.

(* M respects the equations of its source schema: each one translates
   along M to an equation provable from the target schema's equations
   (typeside and schema; no generators, no labelled nulls). *)
Definition sdn_mapping_respects
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    : Prop :=
  Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec
    (fun c l2 r2 =>
       Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec
         Spec.base_mapping_eqs.empty_set_eq_dec
         Spec.base_mapping_eqs.empty_set_eq_dec
         Obj_eq_dec En2_eq_dec
         (Spec.base_collage.col_to_kb
            (Spec.base_collage.sch_collage (Spec.base_mapping.map_dst M)))
         c l2 r2)
    M.

(* I is a well-formed instance presentation on the schema sc. *)
Definition sdn_inst_on {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : Prop :=
  Spec.base_instance.inst_sch I = sc /\
  Spec.base_instance_check.inst_wf java_tys obj_test I.

(* h is a transform between its source and target presentations:
     - every generator and labelled null of the source has an image
       (Spec.base_transform_id_comp.tf_total);
     - each image names only generators and labelled nulls declared in
       the target (Spec.base_transform_id_comp.tf_names_in_dst);
     - the image of a generator of entity en has sort en, and the image
       of a labelled null of type ty has sort ty, in the target's
       collage theory in the empty context
       (Spec.base_decide_sound.sort_of);
     - every source equation carries over to two terms provably equal
       in the target (Spec.base_transform_check.tf_respects_eqs with
       Spec.base_saturate_correct.pres_provable of the target). *)
Definition sdn_tf_valid {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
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
           Sk2 Obj)
    : Prop :=
  let th := Spec.base_saturate_correct.col_theory
              (Spec.base_collage.inst_collage (Spec.base_transform.tf_dst h)) in
  Spec.base_transform_id_comp.tf_total Gen1_eq_dec Sk1_eq_dec h /\
  Spec.base_transform_id_comp.tf_names_in_dst Gen1_eq_dec Sk1_eq_dec h /\
  (forall g en v,
     Spec.base_term_type.maps_to
       (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h)) g en ->
     Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some v ->
     Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
       Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec th [] v
     = Some (inr en)) /\
  (forall s ty v,
     Spec.base_term_type.maps_to
       (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h)) s ty ->
     Spec.base_transform.tf_sk_img Sk1_eq_dec h s = Some v ->
     Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
       Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec th [] v
     = Some (inl ty)) /\
  Spec.base_transform_check.tf_respects_eqs Gen1_eq_dec Sk1_eq_dec
    (Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
       (Spec.base_transform.tf_dst h))
    h.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sd_natural.v). Statements only.            *)
(* ------------------------------------------------------------------ *)

(* Unit square.  For h: I1 -> I2 of S-instances (S = M's source):

        I1 ----- u1 = unit(I1) -----> delta_M(sigma_M(I1))
        |                                  |
        h                         dh = delta_M(sigma_M(h))
        v                                  v
        I2 ----- u2 = unit(I2) -----> delta_M(sigma_M(I2))

   with one option block (o1, d1, fuel1) for I1's side (the unit of I1
   and sigma's first block) and one (o2, d2, fuel2) for I2's side (the
   unit of I2 and sigma's second block).  When the unit of I1, the unit
   of I2 and sigma_M(h) all finish: delta_M of sigma_M(h), on the
   tables sigma built, finishes; both composites u1; dh and h; u2
   exist; and they are the same transform (tf_prov_same).  The equality
   tests tf_comp makes on the middle presentations may be any deciders
   of equality of presentations. *)
Definition sd_unit_natural : Prop :=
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
         (* equality of the middle presentations of the two composites *)
         (PresD1_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen Sk1 Att2) Obj,
              {P = Q} + {P <> Q})
         (PresI2_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                           Gen2 Sk2 Obj,
              {P = Q} + {P <> Q})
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
         (u1 : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen1 Sk1 Obj)
         (u2 : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen2 Sk2 Obj)
         (s : Spec.sigma_trans.sigma_trans_out V Ty Sym En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj),
    (* M is a schema mapping S -> T that respects S's equations *)
    sdn_mapping_ok java_tys obj_test fk_var M ->
    sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* I1 and I2 are instance presentations on S *)
    sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
      (Spec.base_transform.tf_src h) ->
    sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
      (Spec.base_transform.tf_dst h) ->
    (* h is a transform I1 -> I2 *)
    sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En1_eq_dec h ->
    (* Sigma's deciders answer rightly *)
    sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec d1 ->
    sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec d2 ->
    (* the unit of I1 finishes, with I1's block *)
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Obj_eq_dec o1 d1 fuel1 M (Spec.base_transform.tf_src h)
    = Spec.sd_unit.sdu_ok u1 ->
    (* the unit of I2 finishes, with I2's block *)
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec o2 d2 fuel2 M (Spec.base_transform.tf_dst h)
    = Spec.sd_unit.sdu_ok u2 ->
    (* sigma_M(h) finishes, with I1's block first and I2's second *)
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o1 d1 fuel1 o2 d2 fuel2 M h
    = Spec.sigma_trans.str_ok s ->
    exists dh c1 c2,
      (* delta_M(sigma_M(h)), on the tables and type algebras sigma built *)
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
        M (Spec.sigma_trans.sto_trans s)
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src s))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src s))
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_dst s))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_dst s))
      = Spec.delta_trans.dtr_ok dh /\
      (* u1; dh *)
      Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        PresD1_eq_dec
        (Spec.sd_unit.sdu_out_trans u1) (Spec.delta_trans.dto_trans dh)
      = inl c1 /\
      (* h; u2 *)
      Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec PresI2_eq_dec
        h (Spec.sd_unit.sdu_out_trans u2)
      = inl c2 /\
      tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen1_eq_dec Sk1_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
        Obj_eq_dec En1_eq_dec c1 c2.

(* Counit square.  For h: J1 -> J2 of T-instances (T = M's target),
   with JT1, JA1 the saturated tables and type algebra of J1 (by
   decider dJ1, step limit fuelJ1) and JT2, JA2 those of J2:

     sigma_M(delta_M(J1)) --- k1 = counit(J1) ---> J1
        |                                          |
     s = sigma_M(dh), dh = delta_M(h)              h
        v                                          v
     sigma_M(delta_M(J2)) --- k2 = counit(J2) ---> J2

   with one option block (o1, d1, fuel1) for J1's side (the counit of
   J1 and sigma's first block) and one (o2, d2, fuel2) for J2's side.
   When J1's and J2's tables and type algebras are built and both
   counits finish: delta_M(h) on those tables finishes; and when
   sigma_M of it finishes, both composites s; k2 and k1; h exist and
   are the same transform (tf_prov_same). *)
Definition sd_counit_natural : Prop :=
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
         (* equality of the middle presentations of the two composites *)
         (PresS2_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen Sk2 Att2) Obj,
              {P = Q} + {P <> Q})
         (PresJ1_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                           Gen1 Sk1 Obj,
              {P = Q} + {P <> Q})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (* J1's and J2's own deciders and step limits *)
         (dJ1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
         (fuelJ1 : nat)
         (dJ2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
         (fuelJ2 : nat)
         (* the option blocks of the two sides *)
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk1 Att2) Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen Sk1 Att2) Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk2 Att2) Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen Sk2 Att2) Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1
                Gen2 Sk2 Obj)
         (JT1 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)
         (JA1 : Spec.base_talg.talg V Ty Sym Sk1 Att2 Obj)
         (JT2 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)
         (JA2 : Spec.base_talg.talg V Ty Sym Sk2 Att2 Obj)
         (k1 : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen1 Sk1 Obj)
         (k2 : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen2 Sk2 Obj),
    (* M is a schema mapping S -> T that respects S's equations *)
    sdn_mapping_ok java_tys obj_test fk_var M ->
    sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* J1 and J2 are instance presentations on T *)
    sdn_inst_on java_tys obj_test (Spec.base_mapping.map_dst M)
      (Spec.base_transform.tf_src h) ->
    sdn_inst_on java_tys obj_test (Spec.base_mapping.map_dst M)
      (Spec.base_transform.tf_dst h) ->
    (* h is a transform J1 -> J2 *)
    sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec h ->
    (* all deciders answer rightly *)
    sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec dJ1 ->
    sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec dJ2 ->
    sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
      Obj_eq_dec En2_eq_dec d1 ->
    sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
      Obj_eq_dec En2_eq_dec d2 ->
    (* J1's tables and type algebra *)
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen1_eq_dec
      dJ1 fuelJ1 (Spec.base_transform.tf_src h)
    = Spec.base_saturate.run_ok JT1 ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
      (Spec.base_collage.inst_collage (Spec.base_transform.tf_src h)) JT1
    = Spec.base_talg.ta_ok JA1 ->
    (* J2's tables and type algebra *)
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen2_eq_dec
      dJ2 fuelJ2 (Spec.base_transform.tf_dst h)
    = Spec.base_saturate.run_ok JT2 ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h))
      (Spec.base_collage.inst_collage (Spec.base_transform.tf_dst h)) JT2
    = Spec.base_talg.ta_ok JA2 ->
    (* the counit of J1 finishes, with J1's block *)
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
      Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M (Spec.base_transform.tf_src h)
      JT1 JA1
    = Spec.sd_counit.sdr_ok k1 ->
    (* the counit of J2 finishes, with J2's block *)
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M (Spec.base_transform.tf_dst h)
      JT2 JA2
    = Spec.sd_counit.sdr_ok k2 ->
    exists dh,
      (* delta_M(h), on J1's and J2's tables and type algebras *)
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
        M h JT1 JA1 JT2 JA2
      = Spec.delta_trans.dtr_ok dh /\
      forall s,
        (* sigma_M(delta_M(h)) finishes, J1's block first, J2's second *)
        Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
          Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M
          (Spec.delta_trans.dto_trans dh)
        = Spec.sigma_trans.str_ok s ->
        exists c1 c2,
          (* s; k2 *)
          Spec.base_transform_id_comp.tf_comp
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
            PresS2_eq_dec
            (Spec.sigma_trans.sto_trans s) (Spec.sd_counit.sdo_trans k2)
          = inl c1 /\
          (* k1; h *)
          Spec.base_transform_id_comp.tf_comp
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
            Gen1_eq_dec Sk1_eq_dec PresJ1_eq_dec
            (Spec.sd_counit.sdo_trans k1) h
          = inl c2 /\
          tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
            Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec c1 c2.
