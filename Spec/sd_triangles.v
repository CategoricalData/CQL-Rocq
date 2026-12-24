(* Piece sd-triangles: the two triangle laws of Sigma -| Delta.
   For a schema mapping M: S -> T,
     - first law (left triangle): for an S-instance I, sigma_M applied
       to the unit at I, followed by the counit at sigma_M(I), is the
       identity transform on sigma_M(I);
     - second law (right triangle): for a T-instance J, the unit at
       delta_M(J), followed by delta_M applied to the counit at J, is
       the identity transform on delta_M(J);
   both only for inputs where the sigma runs finish.
   "Is the identity" is Spec.sd_natural.tf_prov_same against
   Spec.base_transform_id_comp.tf_id: same source, same target, and for
   every generator and labelled null of the source the two images are
   provably equal in the target (from the equations of the target's
   collage, in the empty context). Not term for term.
   The parts of each law are the computations:
   Spec.sd_unit.sd_unit, Spec.sd_counit.sd_counit,
   Spec.sigma_trans.sigma_trans, Spec.delta_trans.delta_trans,
   Spec.base_transform_id_comp.tf_comp and
   Spec.base_transform_id_comp.tf_id; sigma as tables is
   Spec.sigma_tables.sigma_tables, delta on instances is
   Spec.delta_inst.delta_inst.
   Option blocks (divergence options, decider, step limit): one block
   per sigma instance that a law passes through. First law: block A for
   sigma_M(I) (the unit at I, and the first block of sigma_M(unit)),
   block B for sigma_M(delta_M(sigma_M(I))) (the second block of
   sigma_M(unit), and the counit at sigma_M(I)). Second law: block A
   for sigma_M(delta_M(J)) (the unit at delta_M(J), and the counit at
   J).
   Hypotheses, each explicit: M is a schema mapping between well-formed
   schemas over one typeside that respects the source schema's
   equations; the instance is well formed and on M's source (first
   law) or M's target (second law); every decider a run saturates with
   answers rightly whenever it is built (second law: also J's own
   decider); the sigma runs finish (first law: sigma_M(I) and
   sigma_M(delta_M(sigma_M(I))); second law: sigma_M(delta_M(J))), as
   do the steps needed to name their inputs (first law: delta_M of
   sigma_M(I)'s tables; second law: J's own saturation and type
   algebra, and delta_M(J)).
   Concluded, not assumed: the unit, sigma or delta on the transform,
   and the counit all finish; both composites exist; each is the
   identity in the sense above.
   The hypothesis words (mapping, instance, decider) and tf_prov_same
   are those of Spec.sd_natural.
   Not here: naturality (sd-natural); the hom bijection (sd-universal);
   validity of unit and counit (sd-valid); how unit, counit, sigma and
   delta are computed; runs that do not finish.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform Spec.base_transform_id_comp
  Spec.delta_inst Spec.sigma_tables Spec.sigma_trans Spec.delta_trans
  Spec.sd_unit Spec.sd_counit Spec.sd_natural.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sd_triangles.v). Statements only.          *)
(* ------------------------------------------------------------------ *)

(* First law.  For an S-instance I (S = M's source):

     sigma_M(I) --- t = sigma_M(u) ---> sigma_M(delta_M(sigma_M(I)))
                                           |
                                        k = counit(sigma_M(I))
                                           v
                                        sigma_M(I)

   with u = unit(I): I -> delta_M(sigma_M(I)).  Block A (oA, dA,
   fuelA) is the one of sigma_M(I): the unit at I and sigma's first
   block.  Block B (oB, dB, fuelB) is the one of
   sigma_M(delta_M(sigma_M(I))): sigma's second block and the counit's
   sigma.  The counit at sigma_M(I) reads sigma_M(I) as computed:
   its presentation, its saturated tables and its type algebra (s1).
   When sigma_M(I) finishes (s1), delta_M of it finishes (K), and
   sigma_M of that finishes (s2): the unit at I, sigma_M of the unit
   and the counit at sigma_M(I) all finish, the composite t; k exists,
   and it is the identity on sigma_M(I) (tf_prov_same).  The equality
   test tf_comp makes on the middle presentation may be any decider of
   equality of presentations. *)
Definition sd_triangle_left : Prop :=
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
         (* equality of the middle presentation of the composite:
            sigma_M(delta_M(sigma_M(I))) *)
         (PresM_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen Sk Att2) Obj,
              {P = Q} + {P <> Q})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (* block A: sigma_M(I) *)
         (oA : Spec.base_diverge_guard.diverge_opts)
         (dA : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelA : nat)
         (* block B: sigma_M(delta_M(sigma_M(I))) *)
         (oB : Spec.base_diverge_guard.diverge_opts)
         (dB : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk Att2) Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuelB : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (s1 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 Gen Sk Obj)
         (K : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (s2 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk Att2) Obj),
    (* M is a schema mapping S -> T that respects S's equations *)
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    (* I is an instance presentation on S *)
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_src M) I ->
    (* both blocks' deciders answer rightly *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dA ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec dB ->
    (* sigma_M(I) finishes, with block A *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I
    = Spec.sigma_tables.sgt_ok s1 ->
    (* delta_M of sigma_M(I), on the tables and type algebra it built *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M (Spec.sigma_tables.sgt_out_tables s1)
      (Spec.sigma_tables.sgt_out_talg s1)
    = Spec.delta_inst.dl_ok K ->
    (* sigma_M(delta_M(sigma_M(I))) finishes, with block B *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec oB dB fuelB M (Spec.delta_inst.dlo_pres K)
    = Spec.sigma_tables.sgt_ok s2 ->
    exists u t k c,
      (* u = unit at I, block A *)
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M I
      = Spec.sd_unit.sdu_ok u /\
      (* t = sigma_M(u), block A first, block B second *)
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M (Spec.sd_unit.sdu_out_trans u)
      = Spec.sigma_trans.str_ok t /\
      (* k = counit at sigma_M(I), block B, on sigma_M(I) as computed *)
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oB dB fuelB M
        (Spec.sigma_tables.sgt_out_pres s1)
        (Spec.sigma_tables.sgt_out_tables s1)
        (Spec.sigma_tables.sgt_out_talg s1)
      = Spec.sd_counit.sdr_ok k /\
      (* c = t; k *)
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        PresM_eq_dec
        (Spec.sigma_trans.sto_trans t) (Spec.sd_counit.sdo_trans k)
      = inl c /\
      (* c is the identity on sigma_M(I) *)
      Spec.sd_natural.tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        En2_eq_dec c
        (Spec.base_transform_id_comp.tf_id (Spec.sigma_tables.sgt_out_pres s1)).

(* Second law.  For a T-instance J (T = M's target), with JT, JA the
   saturated tables and type algebra of J (by J's decider dJ, step
   limit fuelJ) and D = delta_M(J) on them:

     D --- u = unit(D) ---> delta_M(sigma_M(D))
                               |
                            e = delta_M(k), k = counit(J)
                               v
                               D

   Block A (oA, dA, fuelA) is the one of sigma_M(D): the unit at D and
   the counit at J.  delta_M(k) runs on the tables and type algebra of
   k's source, sigma_M(D) as the counit computed it, and on JT, JA.
   When J's tables and type algebra are built, delta_M(J) is built
   (D), and sigma_M(D) finishes (s): the unit at D, the counit at J
   and delta_M of the counit all finish, the composite u; e exists,
   and it is the identity on D (tf_prov_same).  The equality test
   tf_comp makes on the middle presentation may be any decider of
   equality of presentations. *)
Definition sd_triangle_right : Prop :=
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
         (* equality of the middle presentation of the composite:
            delta_M(sigma_M(delta_M(J))) *)
         (PresM_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen
                              (Spec.base_talg.talg_gen Sk Att2) Att2) Obj,
              {P = Q} + {P <> Q})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (* J's own decider and step limit *)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (* block A: sigma_M(delta_M(J)) *)
         (oA : Spec.base_diverge_guard.diverge_opts)
         (dA : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk Att2) Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuelA : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (D : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (s : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj),
    (* M is a schema mapping S -> T that respects S's equations *)
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    (* J is an instance presentation on T *)
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_dst M) J ->
    (* all deciders answer rightly *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec dA ->
    (* J's tables and type algebra *)
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec
      dJ fuelJ J
    = Spec.base_saturate.run_ok JT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch J) (Spec.base_collage.inst_collage J) JT
    = Spec.base_talg.ta_ok JA ->
    (* D = delta_M(J), on J's tables and type algebra *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M JT JA
    = Spec.delta_inst.dl_ok D ->
    (* sigma_M(D) finishes, with block A *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec oA dA fuelA M (Spec.delta_inst.dlo_pres D)
    = Spec.sigma_tables.sgt_ok s ->
    exists u k e c,
      (* u = unit at D, block A *)
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Obj_eq_dec oA dA fuelA M (Spec.delta_inst.dlo_pres D)
      = Spec.sd_unit.sdu_ok u /\
      (* k = counit at J, block A *)
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M J JT JA
      = Spec.sd_counit.sdr_ok k /\
      (* e = delta_M(k), on k's source tables and on JT, JA *)
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2)
        Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Gen_eq_dec Sk_eq_dec Obj_eq_dec
        M (Spec.sd_counit.sdo_trans k)
        (Spec.sigma_tables.sgt_out_tables (Spec.sd_counit.sdo_sigma k))
        (Spec.sigma_tables.sgt_out_talg (Spec.sd_counit.sdo_sigma k))
        JT JA
      = Spec.delta_trans.dtr_ok e /\
      (* c = u; e *)
      Spec.base_transform_id_comp.tf_comp
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec
           (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec))
        PresM_eq_dec
        (Spec.sd_unit.sdu_out_trans u) (Spec.delta_trans.dto_trans e)
      = inl c /\
      (* c is the identity on D *)
      Spec.sd_natural.tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Obj_eq_dec En1_eq_dec c
        (Spec.base_transform_id_comp.tf_id (Spec.delta_inst.dlo_pres D)).
