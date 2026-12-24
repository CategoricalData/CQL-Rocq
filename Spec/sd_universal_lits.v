(* Piece sd-universal-lits: Sigma is left adjoint to Delta, in hom-set
   form, for transforms whose images may use any literal (external
   value) the typeside accepts.
   For a schema mapping M: S -> T, an S-instance I and a T-instance J,
   transforms sigma_M(I) -> J correspond one-to-one with transforms
   I -> delta_M(J):
     - from g: sigma_M(I) -> J, the transform I -> delta_M(J) is
       unit(I) followed by delta_M(g);
     - from f: I -> delta_M(J), the transform sigma_M(I) -> J is
       sigma_M(f) followed by counit(J);
   "one-to-one": going there and back gives a transform equal to the
   one started from, in both orders, for transforms whose literals are
   typed from the typeside, and only for inputs where the sigma runs
   involved finish.

   The statements are Spec.sd_universal.sd_universal_from_sigma and
   sd_universal_from_delta word for word (same quantifiers, option
   blocks, runs, composites, and the same hypotheses on the mapping,
   the instances, the deciders, the tables and the runs), with three
   changes, all about literals:
     - M respects its source schema's equations in the sense of
       Spec.map_respects_lits.map_respects_lits (with the java_tys and
       obj_test of the hypotheses) instead of
       Spec.sd_natural.sdn_mapping_respects: each translated equation
       is judged in the collage of M's target with the accepted
       literals of its two sides declared, as CQL's Mapping.validate
       checks it with dst.dp.eq (prover_allow_fresh_constants, default
       true). So when S has the equation forall x:E. a(x) = o, no
       equation of T mentions o, and M sends a to lambda x. o, M
       respects S's equations;
     - the transform started from is valid in the sense of
       Spec.sd_natural_lits.sdn_tf_valid_lits (with the java_tys and
       obj_test of the hypotheses) instead of
       Spec.sd_natural.sdn_tf_valid: each image's sort, and each
       carried-over equation's provability, are read in the collage of
       the transform's target with the accepted literals of the terms
       judged declared. So an image may be a literal that no equation
       of the target mentions, as in CQL, where Transform.validate
       types an image with dst().type (Term.type: a literal has its
       type when java_tys gives the type a class and the value is an
       instance of it; no equation is read) and checks an equation
       with dst().dp().eq (prover_allow_fresh_constants, default true);
     - the round trip's result is compared with the transform started
       from by Spec.sd_natural_lits.tf_prov_same_lits instead of
       Spec.sd_natural.tf_prov_same: same source, same target, and for
       every generator and labelled null of the source the two images
       are provably equal in the target, in the empty context, in the
       theory of the target's collage with the accepted literals of
       the two images declared (Spec.pi_universal.pu_eq_with with no
       further values). Not term for term.
   "Accepted" is Spec.pi_universal.pu_obj_accepted: the literal's type
   is a declared type, the first java_tys entry for it gives a class
   c, and obj_test c o = obj_ok (the test of the sort rule
   hs_obj). When no image holds an accepted literal, both read the
   theory of the target's collage, as Spec.sd_universal does.

   The parts are the computations: Spec.sd_unit.sd_unit,
   Spec.sd_counit.sd_counit, Spec.sigma_trans.sigma_trans,
   Spec.delta_trans.delta_trans, Spec.base_transform_id_comp.tf_comp;
   sigma as tables is Spec.sigma_tables.sigma_tables, delta on
   instances is Spec.delta_inst.delta_inst.
   Option blocks (divergence options, decider, step limit): block A for
   sigma_M(I), block B for sigma_M(delta_M(J)), in both statements.
   Hypotheses, each explicit: M is a schema mapping between well-formed
   schemas over one typeside that respects the source schema's
   equations; I is well formed and on M's source, J well formed and on
   M's target; every decider a run saturates with answers rightly
   whenever it is built (J's own, block A's, block B's); J's own
   saturation and type algebra are built; delta_M(J) and
   delta_M(sigma_M(I)) are built (delta never loops; it only refuses);
   sigma_M(I) and sigma_M(delta_M(J)) finish; the transform started
   from is valid with its literals typed from the typeside and has the
   stated ends.
   Concluded, not assumed: the unit, the counit, sigma and delta on the
   transforms, and both composites of each round trip finish, and the
   round trip gives back a transform equal to the one started from,
   with the images' literals declared.
   Not here: naturality (sd-natural); the triangle laws (sd-triangles);
   validity of unit and counit (sd-valid); how unit, counit, sigma and
   delta are computed; runs that do not finish.
   Spec.sd_natural, Spec.sd_natural_lits and Spec.map_respects_lits are
   not changed; this file only imports them. Spec.sd_universal is not
   imported: nothing in it but its statements, whose text is copied
   here, is used.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform Spec.base_transform_id_comp
  Spec.delta_inst Spec.sigma_tables Spec.sigma_trans Spec.delta_trans
  Spec.sd_unit Spec.sd_counit Spec.sd_natural.
(* Required, not imported: every name from them is written in full. *)
From CqlCoq Require Spec.sd_natural_lits Spec.map_respects_lits.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sd_universal_lits.v). Statements only.     *)
(* ------------------------------------------------------------------ *)

(* Round trip from g: sigma_M(I) -> J.

     g  |-->  f = unit(I); delta_M(g): I -> delta_M(J)
        |-->  g' = sigma_M(f); counit(J): sigma_M(I) -> J

   and g' is the same transform as g, with the images' literals
   declared (Spec.sd_natural_lits.tf_prov_same_lits, read in J).
   Names: I on S (generators Gen, labelled nulls Sk), J on T (GenJ,
   SkJ).  JT, JA: J's saturated tables and type algebra (J's decider
   dJ, step limit fuelJ).  D = delta_M(J) on JT, JA.  s1 = sigma_M(I)
   by block A (oA, dA, fuelA); K = delta_M of s1's tables and type
   algebra; s2 = sigma_M(D) by block B (oB, dB, fuelB).
   g's source is sigma_M(I) as s1 computed it, its target is J.
   Block A serves the unit at I and sigma_M(f)'s first block; block B
   serves sigma_M(f)'s second block and the counit at J.  delta_M(g)
   runs on s1's tables and type algebra (g's source) and on JT, JA.
   The equality tests tf_comp makes on the middle presentations may be
   any deciders of equality of presentations.
   The same java_tys and obj_test are read by the mapping and instance
   hypotheses, by the hypothesis on g and by the conclusion. *)
Definition sd_universal_lits_from_sigma : Prop :=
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
    (* g is a transform sigma_M(I) -> J, its literals typed from the
       typeside *)
    Spec.base_transform.tf_src g = Spec.sigma_tables.sgt_out_pres s1 ->
    Spec.base_transform.tf_dst g = J ->
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec g ->
    exists u dg f sf k g',
      (* u = unit at I, block A *)
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M I
      = Spec.sd_unit.sdu_ok u /\
      (* dg = delta_M(g), on s1's tables and type algebra and on JT, JA *)
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables s1)
        (Spec.sigma_tables.sgt_out_talg s1)
        JT JA
      = Spec.delta_trans.dtr_ok dg /\
      (* f = u; dg: I -> delta_M(J) *)
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        PresDS_eq_dec
        (Spec.sd_unit.sdu_out_trans u) (Spec.delta_trans.dto_trans dg)
      = inl f /\
      (* sf = sigma_M(f), block A first, block B second *)
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf /\
      (* k = counit at J, block B, on J's tables and type algebra *)
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
        SkJ_eq_dec Obj_eq_dec oB dB fuelB M J JT JA
      = Spec.sd_counit.sdr_ok k /\
      (* g' = sf; k: sigma_M(I) -> J *)
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g' /\
      (* g' is g, with the images' literals declared *)
      Spec.sd_natural_lits.tf_prov_same_lits java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        En2_eq_dec g' g.

(* Round trip from f: I -> delta_M(J).

     f  |-->  g = sigma_M(f); counit(J): sigma_M(I) -> J
        |-->  f' = unit(I); delta_M(g): I -> delta_M(J)

   and f' is the same transform as f, with the images' literals
   declared (Spec.sd_natural_lits.tf_prov_same_lits, read in
   delta_M(J) as D computed it).
   Names and blocks as in sd_universal_lits_from_sigma.  f's source is I,
   its target is delta_M(J) as D computed it.  delta_M(g) runs on the
   tables and type algebra of g's source, sigma_M(I) as sigma_M(f)
   computed it, and on JT, JA. *)
Definition sd_universal_lits_from_delta : Prop :=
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
    (* f is a transform I -> delta_M(J), its literals typed from the
       typeside *)
    Spec.base_transform.tf_src f = I ->
    Spec.base_transform.tf_dst f = Spec.delta_inst.dlo_pres D ->
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec En1_eq_dec f ->
    exists sf k g u dg f',
      (* sf = sigma_M(f), block A first, block B second *)
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf /\
      (* k = counit at J, block B, on J's tables and type algebra *)
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
        SkJ_eq_dec Obj_eq_dec oB dB fuelB M J JT JA
      = Spec.sd_counit.sdr_ok k /\
      (* g = sf; k: sigma_M(I) -> J *)
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g /\
      (* u = unit at I, block A *)
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M I
      = Spec.sd_unit.sdu_ok u /\
      (* dg = delta_M(g), on the tables and type algebra of g's source
         (sigma_M(I) as sf computed it) and on JT, JA *)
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
      (* f' = u; dg: I -> delta_M(J) *)
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        PresDS_eq_dec
        (Spec.sd_unit.sdu_out_trans u) (Spec.delta_trans.dto_trans dg)
      = inl f' /\
      (* f' is f, with the images' literals declared *)
      Spec.sd_natural_lits.tf_prov_same_lits java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec En1_eq_dec f' f.

(* The hom-set correspondence: both round trips give back what they
   started from. *)
Definition sd_universal_lits : Prop :=
  sd_universal_lits_from_sigma /\ sd_universal_lits_from_delta.
