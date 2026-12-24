(* Piece sd-natural, restated: the unit square and the counit square
   of Sigma -| Delta, with the two sides of each compared in a theory
   where their literals are declared.

   The first form, Spec.sd_natural.sd_unit_natural, is proved false:
   Proofs/sd_nat_refute_unit.v, lemma sdnr_not_unit_natural. There
   a transform h sends a labelled null to a literal (an external value
   of the typeside) that occurs in no equation of delta(sigma(I2)), so
   the target's collage theory gives that literal no sort, and the
   provability Spec.sd_natural.tf_prov_same asks for cannot hold;
   in CQL a literal is typed by the typeside alone.

   This file restates the unit square as sd_unit_natural_lits and the
   counit square as sd_counit_natural_lits. Each is the first form
   (Spec.sd_natural.sd_unit_natural, Spec.sd_natural.sd_counit_natural)
   word for word (same option blocks, same runs, same composites, the
   same hypotheses on the instances and the deciders), with three
   changes, all about literals:
     - the two composites are compared with tf_prov_same_lits instead
       of tf_prov_same: the images are provably equal in the target
       with the accepted literals of the two images declared
       (Spec.pi_universal.pu_eq_with, with no further values);
     - h is a transform in the sense of sdn_tf_valid_lits instead of
       Spec.sd_natural.sdn_tf_valid: each image's sort, and each
       carried-over equation's provability, are read in the collage of
       h's target (I2 for the unit, J2 for the counit) with the
       accepted literals of the terms judged declared
       (Spec.pi_universal.pu_sort_with, pu_eq_with). So a literal that
       the typeside accepts is a term of h's target even when no
       equation of it mentions it, as in CQL's Transform.validate
       (dst().type, which types a literal from java_tys alone, and
       dst().dp().eq, where CQL's prover adds a literal it has not seen);
     - M respects S's equations in the sense of
       Spec.map_respects_lits.map_respects_lits (with the same java_tys
       and obj_test) instead of Spec.sd_natural.sdn_mapping_respects:
       each translated equation is provable in the target schema's
       collage with the accepted literals of its two sides declared,
       as in CQL's Mapping.validate (dst.dp.eq, where CQL's prover adds a
       literal it has not seen).
   When no term judged holds an accepted literal, pu_eq_with and
   pu_sort_with read exactly the theory the first form reads
   (Spec.base_saturate_correct.col_theory of the target's collage).

   Spec.sd_natural is not changed; this file only imports it.*)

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
(* Required, not imported: every name from these three is written in
   full. *)
From CqlCoq Require Spec.sd_natural Spec.pi_universal
  Spec.map_respects_lits.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Equality of transforms, with the images' literals declared.         *)
(* ------------------------------------------------------------------ *)

(* Which encoding of "a theory with literals declared".
   Two are fixed: Spec.pi_universal.pu_eq_with, which
   adds each literal as an equation o = o to the collage
   (Spec.pi_inst.pi_declare) for the accepted literals of the two terms
   compared, and Spec.sigma_pointwise.lit_provable, which adds symbol
   table entries to a theory for SOME finite list of accepted literals
   (an existential).  pu_eq_with is used, because:
     - it declares exactly the literals of the two compared terms
       (pu_th_with applied to [u; v]), which is what the
       comparison of two images needs, and nothing chosen from outside;
     - it is a function of the terms (no existential over lists), so
       the theory it reads is computed;
     - with js = [] and no accepted literal in u or v, its theory is
       col_theory (inst_collage P) (pi_dec_collage on []), so it agrees
       with the first form's pres_provable wherever no literal occurs;
     - a literal is "accepted" by the test the sort rule hs_obj
       uses: its type is a declared type, the first
       java_tys entry of the type gives a class, and obj_test accepts
       it (pu_obj_accepted). This is how CQL's Term.type types a
       literal.
   The extra list js of pu_eq_with is [] here: nothing beyond the two
   images' own literals is declared. *)

(* T and T' are the same transform up to the target's equations, with
   literals declared: the same source presentation, the same target
   presentation, and for every generator g and every labelled null s
   declared in the source, both have an image and the two images are
   provably equal in the target presentation, in the empty context, in
   the theory of the target's collage with the accepted literals of the
   two images declared (Spec.pi_universal.pu_eq_with... [] v v').
   Everything but the provability is as in Spec.sd_natural.tf_prov_same. *)
Definition tf_prov_same_lits {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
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
       Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
         En_eq_dec (Spec.base_transform.tf_dst T) [] v v') /\
  (forall s,
     Spec.base_term_type.has_key
       (Spec.base_instance.inst_sks (Spec.base_transform.tf_src T)) s ->
     exists v v',
       Spec.base_transform.tf_sk_img Sk1_eq_dec T s = Some v /\
       Spec.base_transform.tf_sk_img Sk1_eq_dec T' s = Some v' /\
       Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
         En_eq_dec (Spec.base_transform.tf_dst T) [] v v').

(* ------------------------------------------------------------------ *)
(* h is a transform, with literals typed from the typeside.            *)
(* ------------------------------------------------------------------ *)

(* h is a transform from its source presentation to its target
   presentation P = tf_dst h, in four parts, as
   Spec.sd_natural.sdn_tf_valid, except that the sort of an image and
   the provability of a carried-over equation are read in P's collage
   with the accepted literals of the terms judged declared:
     - every source generator and labelled null has an image
       (Spec.base_transform_id_comp.tf_total);
     - images name only target generators and labelled nulls
       (Spec.base_transform_id_comp.tf_names_in_dst);
     - the image of a generator of entity en has sort en, and the image
       of a labelled null of type ty has sort ty, each read with
       Spec.pi_universal.pu_sort_with java_tys obj_test... P [] v: in
       the theory of P's collage with the accepted literals of v
       declared, in the empty context;
     - every source equation goes to two terms l, r with
       Spec.pi_universal.pu_eq_with java_tys obj_test... P [] l r:
       provable in the empty context, in the theory of P's collage with
       the accepted literals of l and r declared.
   CQL: Transform.validate types each image with dst().type, which is
   Term.type on the typeside's java_tys (a literal has its type when
   java_tys gives its type a class and the value is an instance of it,
   whatever P's equations say), and proves each equation with
   dst().dp().eq, whose KBtoDP.dealWithNew adds every literal of the
   question that its symbol table lacks (prover_allow_fresh_constants,
   default true).  "Accepted" is Spec.pi_universal.pu_obj_accepted, the
   test of the sort rule hs_obj: the type is a declared type,
   the first java_tys entry for it gives a class c, and
   obj_test c o = obj_ok.  When no term judged holds an accepted
   literal, the theory read is col_theory (inst_collage P), the one
   Spec.sd_natural.sdn_tf_valid reads. *)
Definition sdn_tf_valid_lits {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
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
       En_eq_dec (Spec.base_transform.tf_dst h) [])
    h.

(* ------------------------------------------------------------------ *)
(* To be proved. Statements only.                                      *)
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
   exist; and they are the same transform with the images' literals
   declared (tf_prov_same_lits, read with the java_tys and obj_test of
   the hypotheses).  The equality tests tf_comp makes on the middle
   presentations may be any deciders of equality of presentations.
   Three places differ from Spec.sd_natural.sd_unit_natural: the
   hypothesis on M (Spec.map_respects_lits.map_respects_lits), the
   hypothesis on h (sdn_tf_valid_lits), both with the same java_tys
   and obj_test, and the last conjunct (tf_prov_same_lits). *)
Definition sd_unit_natural_lits : Prop :=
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
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* I1 and I2 are instance presentations on S *)
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
      (Spec.base_transform.tf_src h) ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
      (Spec.base_transform.tf_dst h) ->
    (* h is a transform I1 -> I2, its literals typed from the typeside *)
    sdn_tf_valid_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec En1_eq_dec h ->
    (* Sigma's deciders answer rightly *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec d1 ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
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
      tf_prov_same_lits java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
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
   J1 and sigma's first block) and one (o2, d2, fuel2) for J2's side
   (the counit of J2 and sigma's second block).  When J1's and J2's
   tables and type algebras are built and both counits finish:
   delta_M(h) on those tables finishes; and when sigma_M of it
   finishes, both composites s; k2 and k1; h exist and are the same
   transform with the images' literals declared (tf_prov_same_lits,
   read with the java_tys and obj_test of the hypotheses).  The
   equality tests tf_comp makes on the middle presentations may be any
   deciders of equality of presentations.
   Three places differ from Spec.sd_natural.sd_counit_natural, the
   same three as for the unit square: the hypothesis on M
   (Spec.map_respects_lits.map_respects_lits), the hypothesis on h
   (sdn_tf_valid_lits), both with the same java_tys and obj_test, and
   the last conjunct (tf_prov_same_lits).  So the two squares read M
   and h, and compare their composites, in the same way. *)
Definition sd_counit_natural_lits : Prop :=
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
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* J1 and J2 are instance presentations on T *)
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_dst M)
      (Spec.base_transform.tf_src h) ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_dst M)
      (Spec.base_transform.tf_dst h) ->
    (* h is a transform J1 -> J2, its literals typed from the typeside *)
    sdn_tf_valid_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec En2_eq_dec h ->
    (* all deciders answer rightly *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec dJ1 ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec dJ2 ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
      Obj_eq_dec En2_eq_dec d1 ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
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
          tf_prov_same_lits java_tys obj_test
            V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
            Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec c1 c2.
