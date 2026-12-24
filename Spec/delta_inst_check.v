(* Piece delta-inst-check: Delta refuses an instance on the wrong schema.
   CQL makes two tests, in this order.
   1. At typing, before anything is computed (InstExpDelta.type):
        if (!G.eq(t1.second, t0)) throw "Type error: In delta F I
        codomain of mapping is " + t1.first + " but instance has schema "
        + t0
      t1 = (source, target) schema EXPRESSIONS of the mapping as written
      (MapExpRaw.type: new Pair<>(src, dst)), t0 the schema EXPRESSION
      the instance is written over (InstExpRaw.type: schema). G.eq
      resolves both to the literal they name and compares them with
      SchExpRaw.equals: the typeside expression (a typeside name by its
      name, TyExpVar.equals), the imports, the options, and the
      entities, foreign keys, path equations, attributes and
      observation equations as written. That is the Spec.base_transform_shape.sch_xp_same / sch_xp_sameb, used here
      unchanged. The test is on the target; the message prints the
      SOURCE expression (t1.first) and the instance's (t0), and the
      refusal here carries those two, in that order.
   2. At evaluation, when typing passed (InstExpDelta.eval0, the
      DeltaInstance constructor):
        if (!f.dst.equals(i.schema())) throw "In delta instance, target
        of mapping is " + f.src + ", but instance has type " +
        i.schema()
      comparing evaluated schemas (Schema.equals). For a literal schema
      (SchExpRaw.eval0, CCollage): ens is a LinkedHashSet, compared as
      a set; fks and atts are LinkedHashMaps (Util.mk), compared as
      maps; the typeside with TypeSide.equals; eqs is an ArrayList,
      compared with collectionEq, which walks the two lists in order.
      That list comes from HashSets (Collectors.toSet, for the path
      and the observation equations, which drops an equation written
      twice), from imports (whose equations enter the list twice) and
      from whether the two schemas are one cached object (Exp.eval,
      always_reload); our schema values carry neither its order nor
      its repeats, so the equations of each side as CQL lists them are
      an input (EM for the mapping's target, EJ for the instance's
      schema), and the run refuses the call unless EM and EJ hold
      exactly the equations of the two values, as sets, and, once test
      1 has passed, unless EM and EJ hold each equation equally often
      (Permutation EM EJ). Test 1 passing means the two expressions
      are equal (the same imports, path and observation equations, as
      sets), and every copy in CQL's list comes from the expression
      (one per element of t_eqs and p_eqs, two per imported equation),
      so CQL's two lists can differ only in order. See sch_eval_same,
      eqs_order_ok, eqs_perm below.
   delta_check is test 1; delta_checked checks EM and EJ as sets, then
   runs test 1, then checks Permutation EM EJ, then test 2, then
   delta_inst (delta_inst.v), and returns the first refusal.
   Not here: the Delta construction (delta-inst); checks on the mapping
   itself (base-mapping-check) or the instance itself
   (base-instance-check); transforms (delta-trans-check); resolving
   names; computing CQL's iteration order; how expressions and schemas
   are printed.
   Sources: CQL InstExpDelta.type, CqlTyping.eq, SchExpRaw.equals,
   TyExpVar.equals, DeltaInstance, Schema.equals, SchExpRaw.eval0,
   CCollage, Schema.conv, Util.mk, Exp.eval, a CQL run; paper Def.
   `Deltadef`; Lean `delta`.*)

From Stdlib Require Import List Bool Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_schema Spec.base_mapping
  Spec.base_saturate Spec.base_talg Spec.base_transform_shape
  Spec.delta_inst.

(* ------------------------------------------------------------------ *)
(* Test 1: at typing, on schema expressions as written.                *)
(* ------------------------------------------------------------------ *)

Section DeltaCheck.

  (* The kinds of parts of a schema expression as written (see sch_xp
     in base_transform_shape.v): TE typeside expressions, IM imported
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
  Inductive delta_check_result : Type :=
  | dc_ok
  | dc_wrong_schema (src : SXP) (has : SXP).
      (* CQL: "codomain of mapping is " + t1.first (the mapping's source
              expression, src) + " but instance has schema " + t0 (has) *)

  (* XT: the mapping's target schema expression (CQL: t1.second) and
     XI: the instance's schema expression (CQL: t0), each the literal
     it resolves to; accept when they are the same expression as
     written. CQL: if (!G.eq(t1.second, t0)) throw...
     XS: the mapping's source schema expression (CQL: t1.first). It is
     never compared, only carried into the refusal; CQL's message
     prints it as written (a name prints as the name), while XS is a
     literal, so the refusal says which expression is named, not how
     CQL prints it. *)
  Definition delta_check (XS XT XI : SXP) : delta_check_result :=
    if Spec.base_transform_shape.sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec
         OV_eq_dec NM_eq_dec RT_eq_dec XT XI
    then dc_ok
    else dc_wrong_schema XS XI.

End DeltaCheck.

Arguments delta_check_result TE IM OK OV NM RT : clear implicits.
Arguments dc_ok {TE IM OK OV NM RT}.
Arguments dc_wrong_schema {TE IM OK OV NM RT} src has.
Arguments delta_check {TE IM OK OV NM RT}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XS XT XI.

(* ------------------------------------------------------------------ *)
(* Test 2's equality: Schema.equals, field by field.                   *)
(* ------------------------------------------------------------------ *)

Section SchEval.

  Variables V Ty En Sym Fk Att Obj : Type.

  Local Abbreviation SCH := (schema V Ty En Sym Fk Att Obj).
  Local Abbreviation EQ  := (sch_eq V Ty En Sym Fk Att Obj).

  (* CQL Schema.equals (with this == obj as a shortcut, which can only
     say true when the fields below agree):
       ens.equals(other.ens)        same_elems (a set: for a literal
                                    schema ens is the CCollage's
                                    LinkedHashSet)
       fks.equals(other.fks)        same_map (Util.mk: a LinkedHashMap)
       atts.equals(other.atts)      same_map (Util.mk: a LinkedHashMap)
       typeSide.equals(...)         Spec.base_transform_shape.ts_same
       collectionEq(eqs, other.eqs) E1 = E2: same size, then equal
                                    position by position, walking both
                                    collections in iteration order.
     E1 and E2 are the equations of S1 and S2 as CQL's ArrayLists hold
     them (Schema.conv), in their order and with their repeats. Neither
     the order nor the repeats of sch_eqs are CQL's, so sch_eqs is not
     read here; that E1, E2 hold the equations of S1, S2 is
     eqs_order_ok, checked by delta_checked. *)
  Definition sch_eval_same (S1 : SCH) (E1 : list EQ) (S2 : SCH)
      (E2 : list EQ) : Prop :=
    Spec.base_transform_shape.same_elems (sch_ens S1) (sch_ens S2)
    /\ Spec.base_transform_shape.same_map (sch_fks S1) (sch_fks S2)
    /\ Spec.base_transform_shape.same_map (sch_atts S1) (sch_atts S2)
    /\ Spec.base_transform_shape.ts_same (sch_ts S1) (sch_ts S2)
    /\ E1 = E2.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  (* The computed comparison of sch_eval_same. The first four tests are
     those of Spec.base_transform_shape.sch_sameb; the equations are
     compared as lists, position by position. *)
  Definition sch_eval_sameb (S1 : SCH) (E1 : list EQ) (S2 : SCH)
      (E2 : list EQ) : bool :=
    Spec.base_transform_shape.same_elemsb En_eq_dec (sch_ens S1) (sch_ens S2)
    && Spec.base_transform_shape.same_mapb Fk_eq_dec
         (Spec.base_transform_shape.pair_eqb
            (Spec.base_transform_shape.dec_eqb En_eq_dec)
            (Spec.base_transform_shape.dec_eqb En_eq_dec))
         (sch_fks S1) (sch_fks S2)
    && Spec.base_transform_shape.same_mapb Att_eq_dec
         (Spec.base_transform_shape.pair_eqb
            (Spec.base_transform_shape.dec_eqb En_eq_dec)
            (Spec.base_transform_shape.dec_eqb Ty_eq_dec))
         (sch_atts S1) (sch_atts S2)
    && Spec.base_transform_shape.ts_sameb V_eq_dec Ty_eq_dec Sym_eq_dec
         Obj_eq_dec (sch_ts S1) (sch_ts S2)
    && Spec.base_transform_shape.list_eqb
         (Spec.base_transform_shape.sch_eq_eqb V_eq_dec Ty_eq_dec En_eq_dec
            Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec)
         E1 E2.

End SchEval.

Arguments sch_eval_same {V Ty En Sym Fk Att Obj} S1 E1 S2 E2.
Arguments sch_eval_sameb {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  S1 E1 S2 E2.

(* ------------------------------------------------------------------ *)
(* The equations of a schema value in CQL's order.                     *)
(* ------------------------------------------------------------------ *)

Section EqOrder.

  Variables V Ty En Sym Fk Att Obj : Type.

  Local Abbreviation SCH := (schema V Ty En Sym Fk Att Obj).
  Local Abbreviation EQ  := (sch_eq V Ty En Sym Fk Att Obj).

  (* E lists exactly the equations of the schema value S: every
     equation of E is one of sch_eqs S and every one of sch_eqs S is in
     E. Order and repeats are free. CQL's eqs (Schema.conv, an
     ArrayList) holds each written path or observation equation once
     (p_eqs and t_eqs are built with Collectors.toSet) and each
     imported equation twice (col.addAll(v.collage()) and
     eqs0.addAll(v.eqs) in SchExpRaw.eval0), in an order no source
     fixes; sch_eqs records none of this, so only the set is checked. *)
  Definition eqs_order_ok (S : SCH) (E : list EQ) : Prop :=
    Spec.base_transform_shape.same_elems E (sch_eqs S).

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  (* The computed test of eqs_order_ok: the set comparison of
     equation lists, Spec.base_transform_shape.sch_eqs_sameb. *)
  Definition eqs_order_okb (S : SCH) (E : list EQ) : bool :=
    Spec.base_transform_shape.sch_eqs_sameb V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec E (sch_eqs S).

End EqOrder.

Arguments eqs_order_ok {V Ty En Sym Fk Att Obj} S E.
Arguments eqs_order_okb {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  S E.

(* ------------------------------------------------------------------ *)
(* The two sides' lists hold each equation equally often.              *)
(* ------------------------------------------------------------------ *)

Section EqPerm.

  Variables V Ty En Sym Fk Att Obj : Type.

  Local Abbreviation EQ  := (sch_eq V Ty En Sym Fk Att Obj).

  (* E1 and E2 hold the same equations, each the same number of times,
     in any order: Stdlib's Permutation. Required of EM and EJ once
     test 1 has passed: the mapping's target expression and the
     instance's schema expression are then equal (SchExpRaw.equals:
     imports, p_eqs and t_eqs equal as sets), and SchExpRaw.eval0
     adds one equation per element of t_eqs, one per element of p_eqs,
     and each imported schema's equations twice (col.addAll(v.collage())
     and eqs0.addAll(v.eqs)), so how often each equation occurs is fixed
     by the expression; only the order (HashSet iteration) may differ. *)
  Definition eqs_perm (E1 E2 : list EQ) : Prop :=
    Permutation E1 E2.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation eqb :=
    (Spec.base_transform_shape.sch_eq_eqb V_eq_dec Ty_eq_dec En_eq_dec
       Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec).

  (* How many times e occurs in l. *)
  Definition eqs_count (e : EQ) (l : list EQ) : nat :=
    length (filter (eqb e) l).

  (* The computed test of eqs_perm: every equation of either list
     occurs equally often in both. *)
  Definition eqs_permb (E1 E2 : list EQ) : bool :=
    forallb (fun e => Nat.eqb (eqs_count e E1) (eqs_count e E2))
      (E1 ++ E2).

End EqPerm.

Arguments eqs_perm {V Ty En Sym Fk Att Obj} E1 E2.
Arguments eqs_count {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  e l.
Arguments eqs_permb {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  E1 E2.

(* ------------------------------------------------------------------ *)
(* Delta with both tests in front.                                     *)
(* ------------------------------------------------------------------ *)

Section DeltaChecked.

  (* As in delta_inst.v. En1, Fk1, Att1 are the kinds of names of M's
     source; En2, Fk2, Att2 those of M's target and of the schema the
     instance is over. They are kinds of names (CQL: String), not one
     particular schema, so an instance over any schema with such names
     can be given, including the wrong one. *)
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
  Local Abbreviation sch1 := (schema V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation sch2 := (schema V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tables := (sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation out := (delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj).
  Local Abbreviation stop :=
    (delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  Inductive delta_checked_result : Type :=
  | dk_ok (D : out)
  | dk_wrong_schema (src : SXP) (has : SXP)
      (* test 1, at typing: the mapping's source expression and the
         instance's schema expression, as CQL's message prints them *)
  | dk_eval_wrong_schema (src : sch1) (has : sch2)
      (* test 2, at evaluation. CQL: "In delta instance, target of
         mapping is " + f.src (src) + ", but instance has type " +
         i.schema() (has) *)
  | dk_delta_stop (why : stop)
  | dk_eq_order_bad.
      (* not a CQL answer: EM does not hold exactly the equations of
         map_dst M, or EJ not exactly those of SJ, or test 1 passed and
         EM and EJ do not hold each equation equally often, so the call
         does not describe a CQL run and no answer is given *)

  (* XS, XT, XI as in delta_check: the expressions for M's source,
     M's target and the instance's schema. M is the mapping's value;
     SJ the instance's schema value (CQL: i.schema()); EM and EJ the
     equations of M's target value (CQL: f.dst.eqs) and of SJ (CQL:
     i.schema().eqs), each as CQL's list holds them (its order and
     its repeats), and required to hold exactly the equations of
     sch_eqs (map_dst M) and sch_eqs SJ, as sets (otherwise
     dk_eq_order_bad), and, once test 1 has passed, to be
     permutations of each other (eqs_perm; otherwise dk_eq_order_bad);
     J, A the instance as delta_inst takes it (its saturated tables and
     type algebra). The set check of EM and EJ, then test 1, then the
     permutation check, then test 2, then delta_inst.
     CQL: the whole program is typed (CqlTyping, InstExpDelta.type)
     before any instance is computed (InstExpDelta.eval0, then the
     DeltaInstance constructor, whose first statement is test 2). *)
  Local Abbreviation eq2 := (sch_eq V Ty En2 Sym Fk2 Att2 Obj).

  Definition delta_checked (XS XT XI : SXP) (M : mp) (EM : list eq2)
      (SJ : sch2) (EJ : list eq2) (J : tables) (A : ta)
      : delta_checked_result :=
    if negb (eqs_order_okb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
               Fk2_eq_dec Att2_eq_dec Obj_eq_dec (map_dst M) EM
             && eqs_order_okb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Obj_eq_dec SJ EJ)
    then dk_eq_order_bad
    else
    match delta_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
            RT_eq_dec XS XT XI with
    | dc_wrong_schema s h => dk_wrong_schema s h
    | dc_ok =>
        if negb (eqs_permb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                   Fk2_eq_dec Att2_eq_dec Obj_eq_dec EM EJ)
        then dk_eq_order_bad
        else
        if sch_eval_sameb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
             Fk2_eq_dec Att2_eq_dec Obj_eq_dec (map_dst M) EM SJ EJ
        then
          match Spec.delta_inst.delta_inst
                  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                  Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec M J A with
          | dl_ok D => dk_ok D
          | dl_stop w => dk_delta_stop w
          end
        else dk_eval_wrong_schema (map_src M) SJ
    end.

End DeltaChecked.

Arguments delta_checked_result
  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT
  : clear implicits.
Arguments dk_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT} D.
Arguments dk_wrong_schema
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT} src has.
Arguments dk_eval_wrong_schema
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT} src has.
Arguments dk_delta_stop
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT} why.
Arguments dk_eq_order_bad
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT}.
Arguments delta_checked
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE IM OK OV NM RT}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  XS XT XI M EM SJ EJ J A.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/delta_inst_check.v). Statements only.      *)
(* ------------------------------------------------------------------ *)

(* The computed comparison of test 2 says exactly sch_eval_same. *)
Definition sch_eval_sameb_correct : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (S1 S2 : schema V Ty En Sym Fk Att Obj)
         (E1 E2 : list (sch_eq V Ty En Sym Fk Att Obj)),
    sch_eval_sameb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec S1 E1 S2 E2 = true
    <-> sch_eval_same S1 E1 S2 E2.

(* The computed test of eqs_order_ok says exactly eqs_order_ok. *)
Definition eqs_order_okb_correct : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (S : schema V Ty En Sym Fk Att Obj)
         (E : list (sch_eq V Ty En Sym Fk Att Obj)),
    eqs_order_okb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec S E = true
    <-> eqs_order_ok S E.

(* The computed test of eqs_perm says exactly eqs_perm. *)
Definition eqs_permb_correct : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (E1 E2 : list (sch_eq V Ty En Sym Fk Att Obj)),
    eqs_permb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec E1 E2 = true
    <-> eqs_perm E1 E2.

(* Test 1 accepts exactly when the mapping's target expression and the
   instance's schema expression are the same as written, and a refusal
   names the mapping's source expression and the instance's, in that
   order (as CQL's message does). *)
Definition delta_check_correct : Prop :=
  forall (TE IM OK OV NM RT : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (XS XT XI : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT),
    let res := delta_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                 NM_eq_dec RT_eq_dec XS XT XI in
    (res = dc_ok <-> Spec.base_transform_shape.sch_xp_same XT XI) /\
    (forall s h,
       res = dc_wrong_schema s h
       <-> (~ Spec.base_transform_shape.sch_xp_same XT XI /\
            s = XS /\ h = XI)).

(* Delta with its two tests: a call whose EM or EJ does not hold
   exactly the matching schema value's equations, or whose EM and EJ
   are not permutations of each other although test 1 passes, gets
   dk_eq_order_bad and nothing else; otherwise an answer or a Delta stop comes only from an
   input that passes both tests, and is then exactly what delta_inst
   gives; a typing refusal comes exactly from expressions that differ;
   an evaluation refusal exactly from expressions that agree and schema
   values that do not, by Schema.equals with the equations as the given
   lists hold them. *)
Definition delta_checked_spec : Prop :=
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
         (XS XT XI : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (EM : list (sch_eq V Ty En2 Sym Fk2 Att2 Obj))
         (SJ : schema V Ty En2 Sym Fk2 Att2 Obj)
         (EJ : list (sch_eq V Ty En2 Sym Fk2 Att2 Obj))
         (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att2 Obj),
    let run := Spec.delta_inst.delta_inst
                 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                 Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                 Sk_eq_dec Obj_eq_dec M J A in
    let res := delta_checked V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec
                 TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
                 XS XT XI M EM SJ EJ J A in
    let orders := eqs_order_ok (map_dst M) EM /\ eqs_order_ok SJ EJ in
    let copies := eqs_perm EM EJ in
    (res = dk_eq_order_bad
     <-> (~ orders \/
          (orders /\ Spec.base_transform_shape.sch_xp_same XT XI /\
           ~ copies))) /\
    (forall D,
       res = dk_ok D
       <-> (orders /\
            Spec.base_transform_shape.sch_xp_same XT XI /\
            copies /\
            sch_eval_same (map_dst M) EM SJ EJ /\
            run = dl_ok D)) /\
    (forall w,
       res = dk_delta_stop w
       <-> (orders /\
            Spec.base_transform_shape.sch_xp_same XT XI /\
            copies /\
            sch_eval_same (map_dst M) EM SJ EJ /\
            run = dl_stop w)) /\
    (forall s h,
       res = dk_wrong_schema s h
       <-> (orders /\
            ~ Spec.base_transform_shape.sch_xp_same XT XI /\
            s = XS /\ h = XI)) /\
    (forall s h,
       res = dk_eval_wrong_schema s h
       <-> (orders /\
            Spec.base_transform_shape.sch_xp_same XT XI /\
            copies /\
            ~ sch_eval_same (map_dst M) EM SJ EJ /\
            s = map_src M /\ h = SJ)).
