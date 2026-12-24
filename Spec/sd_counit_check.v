(* Piece sd-counit-check: the counit refuses an instance whose schema is
   not the target schema of the mapping.
   CQL writes the counit as  counit F J  (TransExpSigmaDeltaCounit) and
   makes two schema tests on it, in this order.
   1. At typing, before anything is computed
      (TransExpSigmaDeltaCounit.type):
        SchExp x = I.type(G);
        if (!G.eq(x, F.type(G).second)) throw "In " + this + ", mapping
        codomain is " + F.type(G).second + " but instance schema is " + x
      F.type(G).second is the mapping's target schema EXPRESSION
      (MapExpRaw.type and MapExpLit.type: dst); x is the schema
      EXPRESSION the instance is written over (InstExpRaw.type,
      InstExpEmpty.type: schema). G.eq resolves both to the literal they
      name and compares them with equals (SchExpRaw.equals: typeside
      expression, imports, entities, foreign keys, path equations,
      attributes, observation equations, options; a typeside name by
      its name, TyExpVar.equals). That is the Spec.base_transform_shape.sch_xp_same / sch_xp_sameb, used here
      unchanged. The refusal carries the two expressions in the order
      the message prints them: the mapping's target, then the
      instance's schema.
   2. At evaluation, when typing passed (eval0 builds
      SigmaDeltaCounitTransform, whose constructor first builds
      new DeltaInstance<>(F, I)):
        if (!f.dst.equals(i.schema())) throw "In delta instance, target
        of mapping is " + f.src + ", but instance has type " + i.schema()
      comparing evaluated schemas with Schema.equals: ens, fks, atts and
      the typeside with their own equals, the equations with
      collectionEq, which walks both collections in their iteration
      order. Terms are compared with Term.equals, object identity; CQL
      makes every term through Term.mkTerm, which returns the one cached
      term structurally equal (equals2) to the one asked for, so
      identity is structural equality, which is what is compared here.
      TypeSide.equals also compares js (null, or CqlJs.equals: the maps
      java_fns, java_parsers, java_tys); our typeside record has no js,
      so each side's js is an input (JSM for the mapping's target, JSJ
      for the instance's schema). Our schema records do not carry
      CQL's iteration order, so the equations of each side, in that
      order, are an input (EM for the mapping's target, EJ for the
      instance's schema). The refusal carries the mapping's SOURCE
      schema value (f.src, as printed) and the instance's schema
      value.
   counit_check is test 1 alone. counit_checked runs test 1, then test
   2, then the counit itself (Spec.sd_counit.sd_counit), and returns the
   first refusal, or the counit's own answer (a finished transform, or
   the step where it stopped, running out of steps included).
   Not here: building the counit (sd-counit); whether the result is a
   valid transform (sd-valid, base-transform-shape,
   base-transform-check); checks on the mapping itself
   (base-mapping-check) or the instance itself (base-instance-check);
   the counit expression's options; resolving names; how expressions,
   schemas and errors are printed.
   Sources: CQL TransExpSigmaDeltaCounit.type, MapExp*.type,
   InstExp*.type, CqlTyping.eq, SchExpVar.resolve, SchExpRaw.equals,
   TyExpVar.equals, SigmaDeltaCounitTransform, DeltaInstance,
   Schema.equals, TypeSide.equals, CqlJs.equals, Term.mkTerm and
   Term.equals2, CCollage and SchExpRaw.eval0 for the class of ens,
   CqlTyping and CqlMultiDriver.start for the order; paper Prop.
   `Sigmadef`; Lean `sigmaAdj`.*)

From Stdlib Require Import List Bool.
From Stdlib Require String.
Import ListNotations.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_decide Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform_shape Spec.delta_inst
  Spec.sd_counit.

(* ------------------------------------------------------------------ *)
(* Test 1: at typing, on schema expressions as written.                *)
(* ------------------------------------------------------------------ *)

Section CounitCheck.

  (* The kinds of parts of a schema expression as written (sch_xp of
     base_transform_shape.v): TE typeside expressions, IM imported
     schema expressions, OK and OV option names and values, NM names,
     RT raw terms. CQL compares each with equals. *)
  Variables TE IM OK OV NM RT : Type.

  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.

  Local Abbreviation SXP := (Spec.base_transform_shape.sch_xp TE IM OK OV NM RT).

  (* The answer of test 1. *)
  Inductive counit_check_result : Type :=
  | cc_ok
  | cc_wrong_schema (cod : SXP) (has : SXP).
      (* CQL: ", mapping codomain is " + F.type(G).second (cod) +
              " but instance schema is " + x (has) *)

  (* XT: the mapping's target schema expression, resolved to the
     literal it names (CQL: F.type(G).second).
     XI: the schema expression the instance is written over, resolved
     (CQL: x = I.type(G)).
     Accept when the two are the same expression as written.
     CQL: if (!G.eq(x, F.type(G).second)) throw... *)
  Definition counit_check (XT XI : SXP) : counit_check_result :=
    if Spec.base_transform_shape.sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec
         OV_eq_dec NM_eq_dec RT_eq_dec XI XT
    then cc_ok
    else cc_wrong_schema XT XI.

End CounitCheck.

Arguments counit_check_result TE IM OK OV NM RT : clear implicits.
Arguments cc_ok {TE IM OK OV NM RT}.
Arguments cc_wrong_schema {TE IM OK OV NM RT} cod has.
Arguments counit_check {TE IM OK OV NM RT}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XT XI.

(* ------------------------------------------------------------------ *)
(* Test 2's equality: Schema.equals, field by field.                   *)
(* ------------------------------------------------------------------ *)

(* The external part of a typeside that TypeSide.equals compares
   through js (CqlJs.equals): java_fns, java_parsers and java_tys, each
   a map from a symbol or type to a string (CQL: Map<Sym, String>,
   Map<Ty, String>, Map<Ty, String>). *)
Record counit_js (Ty Sym : Type) : Type := Build_counit_js {
  cj_java_tys     : list (Ty * String.string);
  cj_java_parsers : list (Ty * String.string);
  cj_java_fns     : list (Sym * String.string)
}.

Arguments counit_js Ty Sym : clear implicits.
Arguments Build_counit_js {Ty Sym} _ _ _.
Arguments cj_java_tys {Ty Sym} _.
Arguments cj_java_parsers {Ty Sym} _.
Arguments cj_java_fns {Ty Sym} _.

Section CounitSchEval.

  Variables V Ty En Sym Fk Att Obj : Type.

  Local Abbreviation SCH := (Spec.base_schema.schema V Ty En Sym Fk Att Obj).
  Local Abbreviation EQ  := (Spec.base_schema.sch_eq V Ty En Sym Fk Att Obj).
  Local Abbreviation JS  := (counit_js Ty Sym).

  (* The js part of TypeSide.equals: None stands for a null js.
       if (js == null) { if (other.js != null) return false; }
       else if (!js.equals(other.js)) return false;
     CqlJs.equals: java_fns, java_parsers and java_tys, each with
     Map.equals. *)
  Definition counit_js_same (J1 J2 : option JS) : Prop :=
    match J1, J2 with
    | None, None => True
    | Some a, Some b =>
        Spec.base_transform_shape.same_map (cj_java_fns a) (cj_java_fns b)
        /\ Spec.base_transform_shape.same_map
             (cj_java_parsers a) (cj_java_parsers b)
        /\ Spec.base_transform_shape.same_map (cj_java_tys a) (cj_java_tys b)
    | _, _ => False
    end.

  (* CQL Schema.equals (its first line, this == obj, can only say true
     when the fields below agree):
       ens.equals(other.ens)         same_elems (a set: CCollage's
                                     synchronized LinkedHashSet)
       fks.equals(other.fks)         same_map
       atts.equals(other.atts)       same_map
       typeSide.equals(...)          Spec.base_transform_shape.ts_same
                                     (eqs, syms, tys) and
                                     counit_js_same J1 J2 (js)
       collectionEq(eqs, other.eqs)  E1 = E2: the same size, then equal
                                     position by position, walking both
                                     collections in iteration order;
                                     terms equal by structure (Term.equals
                                     is identity, and Term.mkTerm shares
                                     structurally equal terms).
     E1 and E2 are the equations of S1 and S2 listed in the order CQL's
     collections iterate them. The equations stored in S1 and S2
     (sch_eqs) are not read here. J1 and J2 are the js of the typesides
     of S1 and S2 (None for null), which our typeside records do not
     hold. *)
  Definition counit_sch_eval_same (S1 : SCH) (E1 : list EQ) (J1 : option JS)
      (S2 : SCH) (E2 : list EQ) (J2 : option JS) : Prop :=
    Spec.base_transform_shape.same_elems
      (Spec.base_schema.sch_ens S1) (Spec.base_schema.sch_ens S2)
    /\ Spec.base_transform_shape.same_map
         (Spec.base_schema.sch_fks S1) (Spec.base_schema.sch_fks S2)
    /\ Spec.base_transform_shape.same_map
         (Spec.base_schema.sch_atts S1) (Spec.base_schema.sch_atts S2)
    /\ Spec.base_transform_shape.ts_same
         (Spec.base_schema.sch_ts S1) (Spec.base_schema.sch_ts S2)
    /\ counit_js_same J1 J2
    /\ E1 = E2.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Definition counit_js_sameb (J1 J2 : option JS) : bool :=
    match J1, J2 with
    | None, None => true
    | Some a, Some b =>
        Spec.base_transform_shape.same_mapb Sym_eq_dec
          (Spec.base_transform_shape.dec_eqb String.string_dec)
          (cj_java_fns a) (cj_java_fns b)
        && Spec.base_transform_shape.same_mapb Ty_eq_dec
             (Spec.base_transform_shape.dec_eqb String.string_dec)
             (cj_java_parsers a) (cj_java_parsers b)
        && Spec.base_transform_shape.same_mapb Ty_eq_dec
             (Spec.base_transform_shape.dec_eqb String.string_dec)
             (cj_java_tys a) (cj_java_tys b)
    | _, _ => false
    end.

  (* The computed comparison of counit_sch_eval_same. The first four
     tests are those of Spec.base_transform_shape.sch_sameb; then the js
     maps; the equations are compared as lists, position by position. *)
  Definition counit_sch_eval_sameb (S1 : SCH) (E1 : list EQ) (J1 : option JS)
      (S2 : SCH) (E2 : list EQ) (J2 : option JS) : bool :=
    Spec.base_transform_shape.same_elemsb En_eq_dec
      (Spec.base_schema.sch_ens S1) (Spec.base_schema.sch_ens S2)
    && Spec.base_transform_shape.same_mapb Fk_eq_dec
         (Spec.base_transform_shape.pair_eqb
            (Spec.base_transform_shape.dec_eqb En_eq_dec)
            (Spec.base_transform_shape.dec_eqb En_eq_dec))
         (Spec.base_schema.sch_fks S1) (Spec.base_schema.sch_fks S2)
    && Spec.base_transform_shape.same_mapb Att_eq_dec
         (Spec.base_transform_shape.pair_eqb
            (Spec.base_transform_shape.dec_eqb En_eq_dec)
            (Spec.base_transform_shape.dec_eqb Ty_eq_dec))
         (Spec.base_schema.sch_atts S1) (Spec.base_schema.sch_atts S2)
    && Spec.base_transform_shape.ts_sameb V_eq_dec Ty_eq_dec Sym_eq_dec
         Obj_eq_dec (Spec.base_schema.sch_ts S1) (Spec.base_schema.sch_ts S2)
    && counit_js_sameb J1 J2
    && Spec.base_transform_shape.list_eqb
         (Spec.base_transform_shape.sch_eq_eqb V_eq_dec Ty_eq_dec En_eq_dec
            Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec)
         E1 E2.

End CounitSchEval.

Arguments counit_js_same {Ty Sym} J1 J2.
Arguments counit_js_sameb {Ty Sym} Ty_eq_dec Sym_eq_dec J1 J2.
Arguments counit_sch_eval_same {V Ty En Sym Fk Att Obj} S1 E1 J1 S2 E2 J2.
Arguments counit_sch_eval_sameb {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  S1 E1 J1 S2 E2 J2.

(* ------------------------------------------------------------------ *)
(* The counit with both tests in front.                                *)
(* ------------------------------------------------------------------ *)

Section CounitChecked.

  (* As in sd_counit.v. En1, Fk1, Att1 are the kinds of names of M's
     source; En2, Fk2, Att2 those of M's target and of the schema J is
     over. They are kinds of names (CQL: String), not one particular
     schema, so an instance over any schema with such names can be
     given, the wrong one included. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variables TE IM OK OV NM RT : Type.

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
  Variable TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y}.
  Variable IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y}.
  Variable OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y}.
  Variable OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y}.
  Variable NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y}.
  Variable RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y}.

  Local Abbreviation SXP := (Spec.base_transform_shape.sch_xp TE IM OK OV NM RT).
  Local Abbreviation sch1 := (Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation sch2 := (Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation eq2 := (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation js := (counit_js Ty Sym).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation presJ :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation tables :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ta := (Spec.base_talg.talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Sk Att2).
  Local Abbreviation col :=
    (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation dec :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 row ygen Obj col).
  Local Abbreviation run :=
    (Spec.sd_counit.sd_counit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
       Obj (Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj)).

  Inductive counit_checked_result : Type :=
  | ck_run (r : run)
      (* both tests passed; r is the counit's own answer, a finished
         transform (sdr_ok) or the step where it stopped (sdr_stop) *)
  | ck_wrong_schema (cod : SXP) (has : SXP)
      (* test 1, at typing: the mapping's target expression and the
         instance's schema expression, as CQL's message prints them *)
  | ck_eval_wrong_schema (src : sch1) (has : sch2).
      (* test 2, at evaluation. CQL: "In delta instance, target of
         mapping is " + f.src (src) + ", but instance has type " +
         i.schema() (has) *)

  (* XT, XI as in counit_check: the expressions written for M's target
     and for the schema J is over.
     dv, d, fuel, M, JP, JT, JA as in Spec.sd_counit.sd_counit: the
     divergence options, entity-side decider and step limit of the
     counit's Sigma; the mapping M; J's presentation JP, its saturated
     tables JT and its type algebra JA. J's schema value is the schema
     of JP (CQL: i.schema()).
     EM, EJ: the equations of M's target value (CQL: f.dst.eqs) and of
     J's schema value (CQL: i.schema().eqs), each in the order CQL's
     collection iterates them.
     JSM, JSJ: the js of the typeside of M's target value (CQL:
     f.dst.typeSide.js) and of J's schema value (CQL:
     i.schema().typeSide.js): None for null, else its three maps
     (java_fns, java_parsers, java_tys).
     Order: test 1, then test 2, then the counit. CQL types the whole
     program (CqlTyping, TransExpSigmaDeltaCounit.type) before anything
     is evaluated (CqlMultiDriver.start); evaluation (eval0) evaluates
     F and I, then the SigmaDeltaCounitTransform constructor builds
     new DeltaInstance<>(F, I), whose first statement is test 2, before
     Sigma and the images. JT and JA are J already evaluated. *)
  Definition counit_checked (dv : Spec.base_diverge_guard.diverge_opts)
      (d : dec) (fuel : nat) (XT XI : SXP) (M : mp) (EM : list eq2)
      (JSM : option js) (EJ : list eq2) (JSJ : option js) (JP : presJ) (JT : tables)
      (JA : ta)
      : counit_checked_result :=
    match counit_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
            RT_eq_dec XT XI with
    | cc_wrong_schema c h => ck_wrong_schema c h
    | cc_ok =>
        if counit_sch_eval_sameb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
             Fk2_eq_dec Att2_eq_dec Obj_eq_dec
             (Spec.base_mapping.map_dst M) EM JSM
             (Spec.base_instance.inst_sch JP) EJ JSJ
        then
          ck_run (Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec
                    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                    dv d fuel M JP JT JA)
        else ck_eval_wrong_schema (Spec.base_mapping.map_src M)
               (Spec.base_instance.inst_sch JP)
    end.

End CounitChecked.

Arguments counit_checked_result
  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT
  : clear implicits.
Arguments ck_run {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT} r.
Arguments ck_wrong_schema
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT} cod has.
Arguments ck_eval_wrong_schema
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT} src has.
Arguments counit_checked
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  dv d fuel XT XI M EM JSM EJ JSJ JP JT JA.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sd_counit_check.v). Statements only.       *)
(* ------------------------------------------------------------------ *)

(* The computed comparison of test 2 says exactly counit_sch_eval_same. *)
Definition counit_sch_eval_sameb_correct : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (S1 S2 : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (E1 E2 : list (Spec.base_schema.sch_eq V Ty En Sym Fk Att Obj))
         (J1 J2 : option (counit_js Ty Sym)),
    counit_sch_eval_sameb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec S1 E1 J1 S2 E2 J2 = true
    <-> counit_sch_eval_same S1 E1 J1 S2 E2 J2.

(* Test 1 accepts exactly when the instance's schema expression and the
   mapping's target expression are the same as written, and a refusal
   names the mapping's target expression and the instance's, in that
   order (as CQL's message does). *)
Definition counit_check_correct : Prop :=
  forall (TE IM OK OV NM RT : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (XT XI : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT),
    let res := counit_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                 NM_eq_dec RT_eq_dec XT XI in
    (res = cc_ok <-> Spec.base_transform_shape.sch_xp_same XI XT) /\
    (forall c h,
       res = cc_wrong_schema c h
       <-> (~ Spec.base_transform_shape.sch_xp_same XI XT /\
            c = XT /\ h = XI)).

(* The counit with its two tests: the counit's own answer (finished or
   stopped) comes only from an input that passes both, and is then
   exactly what Spec.sd_counit.sd_counit gives; a typing refusal comes
   exactly from expressions that differ; an evaluation refusal exactly
   from expressions that agree and schema values that do not, by
   Schema.equals with the equations in the given iteration orders and
   the given js maps. *)
Definition counit_checked_spec : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE IM OK OV NM RT : Type)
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
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (XT XI : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (EM EJ : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj))
         (JSM JSJ : option (counit_js Ty Sym))
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj),
    let res := counit_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec
                 TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
                 dv d fuel XT XI M EM JSM EJ JSJ JP JT JA in
    (forall r,
       res = ck_run r
       <-> (Spec.base_transform_shape.sch_xp_same XI XT /\
            counit_sch_eval_same (Spec.base_mapping.map_dst M) EM JSM
              (Spec.base_instance.inst_sch JP) EJ JSJ /\
            r = Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec
                  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  dv d fuel M JP JT JA)) /\
    (forall c h,
       res = ck_wrong_schema c h
       <-> (~ Spec.base_transform_shape.sch_xp_same XI XT /\
            c = XT /\ h = XI)) /\
    (forall s h,
       res = ck_eval_wrong_schema s h
       <-> (Spec.base_transform_shape.sch_xp_same XI XT /\
            ~ counit_sch_eval_same (Spec.base_mapping.map_dst M) EM JSM
                (Spec.base_instance.inst_sch JP) EJ JSJ /\
            s = Spec.base_mapping.map_src M /\
            h = Spec.base_instance.inst_sch JP)).
