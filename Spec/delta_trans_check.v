(* Piece delta-trans-check: Delta on transforms refuses the wrong schema.
   Given a mapping M: S -> T (CQL: F) and a transform h: J1 -> J2
   (CQL: t), accept `delta F t` when the schema of h's SOURCE instance
   is M's target schema, and refuse otherwise. CQL checks this twice,
   and both are modelled, in CQL's order:
     1. at typing (TransExpDelta.type, CqlTyping.eq):
          if (!G.eq(x.first.type(G), F.type(G).second)) throw
          "In " + this + ", mapping codomain is " + F.type(G).second
          + " but transform domain schema is " + x.first.type(G)
        x = t.type(G); x.first is h's source instance expression, and
        x.first.type(G) the schema expression it is written over. G.eq
        resolves both and compares them with SchExpRaw.equals: the
        schema expressions as written, the Spec.base_transform_shape.sch_xp / sch_xp_sameb, passed in
        beside M and h (our schema record keeps no written form).
     2. at evaluation (DeltaTransform constructor, its first statement):
          if (!h.src().schema().equals(f.dst)) throw
          "Target of mapping is " + f.dst + " but instances are on "
          + h.src().schema()
        comparing schema values (Schema.equals): ens, fks, atts and the
        typeside with their own equals, and the equations with
        collectionEq, which walks both collections in their iteration
        order and compares position by position. Our schema values do
        not carry CQL's list of equations: for a literal schema its
        order comes from Java hash sets (SchExpRaw's p_eqs and t_eqs
        are built with Collectors.toSet), an equation written twice in
        one literal goes through that set, and an imported schema's
        equations enter it twice (col.addAll(v.collage()) and
        eqs0.addAll(v.eqs) in SchExpRaw.eval0). So the equations of
        each side, as CQL's list holds them (its order and its
        repeats), are an input (EM for M's target, EH for the schema
        of h's source instance); see dtc_sch_same_ordered.
        EM and EH are tied to the schema values: each must hold exactly
        the stored equations (sch_eqs) of its schema, as sets: every
        equation of the list is stored and every stored one is in the
        list (dtc_eqs_order_ok). And they are tied to each other: EM
        must be a rearrangement of EH (Stdlib Permutation EM EH: the
        same equations, each as often), because once test 1 has found
        the two schema expressions equal, CQL's two lists are built by
        the same steps from the same imports, observation equations and
        path equations, and can differ only in order. When test 1
        passes and one of these three conditions fails, the answer is
        dtc_eq_order_bad, which is not a CQL answer: the call does not
        describe a CQL run.
   The target instance's schema is not looked at (neither CQL check
   does).
   Also here: delta_trans_checked and delta_trans_sat_checked, which run
   the check first and apply the Spec.delta_trans.delta_trans /
   delta_trans_sat only to an accepted pair, as CQL types the program
   before evaluating it and its constructor throws before it builds
   anything.
   Not here: the construction (delta-trans); Delta on instances and
   its own check (delta-inst, delta-inst-check); well-formedness of h
   itself (base-transform-shape, base-transform-check); resolving
   names; how expressions and schemas are printed.
   Sources: CQL TransExpDelta.type,
   CqlTyping.eq, SchExp*.resolve / equals, DeltaTransform, Schema.equals;
   paper Def. `Deltadef`; Lean `delta`.*)

From Stdlib Require Import List Bool Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_transform Spec.base_transform_shape
  Spec.base_saturate Spec.base_talg Spec.base_decide Spec.base_collage
  Spec.delta_trans.

(* ------------------------------------------------------------------ *)
(* Test 2's equality: Schema.equals, field by field.                   *)
(* ------------------------------------------------------------------ *)

Section SchSameOrdered.

  Variables V Ty En Sym Fk Att Obj : Type.

  Local Abbreviation SCH := (Spec.base_schema.schema V Ty En Sym Fk Att Obj).
  Local Abbreviation EQ  := (Spec.base_schema.sch_eq V Ty En Sym Fk Att Obj).

  (* CQL Schema.equals (its shortcut this == obj can only say true when
     the fields below agree):
       ens.equals(other.ens)        same_elems (a set: for a schema
                                    evaluated from a literal, ens is
                                    the CCollage's ens, a
                                    synchronizedSet of a LinkedHashSet)
       fks.equals(other.fks)        same_map (Util.mk: a map)
       atts.equals(other.atts)      same_map (Util.mk: a map)
       typeSide.equals(...)         Spec.base_transform_shape.ts_same
       collectionEq(eqs, other.eqs) E1 = E2: same size, then equal
                                    position by position, walking both
                                    collections in iteration order.
     E1 and E2 are the equations of S1 and S2 listed in the order CQL's
     eqs collections iterate them (Schema.conv: an ArrayList filled in
     the order of the collage's LinkedList), with the repeats that
     list holds. This comparison does not read sch_eqs; that E1 and E2
     hold the stored equations of S1 and S2 is dtc_eqs_order_ok, which
     delta_trans_check tests before it uses this comparison. *)
  Definition dtc_sch_same_ordered (S1 : SCH) (E1 : list EQ) (S2 : SCH)
      (E2 : list EQ) : Prop :=
    Spec.base_transform_shape.same_elems
      (Spec.base_schema.sch_ens S1) (Spec.base_schema.sch_ens S2)
    /\ Spec.base_transform_shape.same_map
         (Spec.base_schema.sch_fks S1) (Spec.base_schema.sch_fks S2)
    /\ Spec.base_transform_shape.same_map
         (Spec.base_schema.sch_atts S1) (Spec.base_schema.sch_atts S2)
    /\ Spec.base_transform_shape.ts_same
         (Spec.base_schema.sch_ts S1) (Spec.base_schema.sch_ts S2)
    /\ E1 = E2.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  (* The computed comparison of dtc_sch_same_ordered. The first four
     tests are those of the Spec.base_transform_shape.sch_sameb;
     the equations are compared as lists, position by position, with
     the Spec.base_transform_shape.sch_eq_eqb. *)
  Definition dtc_sch_same_orderedb (S1 : SCH) (E1 : list EQ) (S2 : SCH)
      (E2 : list EQ) : bool :=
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
    && Spec.base_transform_shape.list_eqb
         (Spec.base_transform_shape.sch_eq_eqb V_eq_dec Ty_eq_dec En_eq_dec
            Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec)
         E1 E2.

End SchSameOrdered.

Arguments dtc_sch_same_ordered {V Ty En Sym Fk Att Obj} S1 E1 S2 E2.
Arguments dtc_sch_same_orderedb {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  S1 E1 S2 E2.

(* ------------------------------------------------------------------ *)
(* A computed test of Permutation, by counting.                        *)
(* ------------------------------------------------------------------ *)

Section PermBy.

  Variable A : Type.
  (* A boolean equality on A; dtc_perm_by says Permutation exactly when
     eqb x y = true <-> x = y (stated for equations in
     dtc_eqs_permb_correct). *)
  Variable eqb : A -> A -> bool.

  (* How often x occurs in l. *)
  Definition dtc_count_by (x : A) (l : list A) : nat :=
    length (filter (eqb x) l).

  (* Every element of l1 ++ l2 occurs equally often in l1 and in l2. *)
  Definition dtc_perm_by (l1 l2 : list A) : bool :=
    forallb (fun x => Nat.eqb (dtc_count_by x l1) (dtc_count_by x l2))
      (l1 ++ l2).

End PermBy.

Arguments dtc_count_by {A} eqb x l.
Arguments dtc_perm_by {A} eqb l1 l2.

(* ------------------------------------------------------------------ *)
(* EM and EH: the equations of a schema value, in CQL's order.         *)
(* ------------------------------------------------------------------ *)

Section EqsOrder.

  Variables V Ty En Sym Fk Att Obj : Type.

  Local Abbreviation SCH := (Spec.base_schema.schema V Ty En Sym Fk Att Obj).
  Local Abbreviation EQ  := (Spec.base_schema.sch_eq V Ty En Sym Fk Att Obj).

  (* E holds exactly the equations stored in S (sch_eqs S; CQL: eqs),
     as sets: every equation of E is in sch_eqs S and every equation of
     sch_eqs S is in E. Order and repeats are free. CQL's eqs of a
     schema evaluated from a literal (Schema.conv, an ArrayList) holds
     a path or observation equation written twice in one literal once
     (p_eqs and t_eqs are built with Collectors.toSet), holds each
     imported equation twice (col.addAll(v.collage()) and
     eqs0.addAll(v.eqs) in SchExpRaw.eval0), and iterates in an order
     no source fixes; sch_eqs records none of this, so only the set is
     checked against the schema. How often each equation occurs is
     tied between the two sides instead: delta_trans_check also
     requires Permutation EM EH (dtc_eqs_permb). *)
  Definition dtc_eqs_order_ok (S : SCH) (E : list EQ) : Prop :=
    Spec.base_transform_shape.same_elems E (Spec.base_schema.sch_eqs S).

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  (* The computed test of dtc_eqs_order_ok: the set comparison
     of equation lists, Spec.base_transform_shape.sch_eqs_sameb. *)
  Definition dtc_eqs_order_okb (S : SCH) (E : list EQ) : bool :=
    Spec.base_transform_shape.sch_eqs_sameb V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec E
      (Spec.base_schema.sch_eqs S).

  (* The computed test of Permutation E1 E2 (Stdlib), for equation
     lists: every equation of E1 ++ E2 occurs equally often in E1 and in
     E2, equations compared with the Spec.base_transform_shape.sch_eq_eqb. *)
  Definition dtc_eqs_permb (E1 E2 : list EQ) : bool :=
    dtc_perm_by
      (Spec.base_transform_shape.sch_eq_eqb V_eq_dec Ty_eq_dec En_eq_dec
         Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec)
      E1 E2.

End EqsOrder.

Arguments dtc_eqs_order_ok {V Ty En Sym Fk Att Obj} S E.
Arguments dtc_eqs_order_okb {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  S E.
Arguments dtc_eqs_permb {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  E1 E2.

(* ------------------------------------------------------------------ *)
(* The answers.                                                        *)
(* ------------------------------------------------------------------ *)

(* Type arguments: TE IM OK OV NM RT those of a schema expression as
   written (Spec.base_transform_shape.sch_xp); V Ty En2 Sym Fk2 Att2 Obj
   those of M's target schema, which is also the kind of schema h's
   instances are given over (names of the same kinds; CQL: String).

   dtc_ok                     accepted
   dtc_wrong_written cod has  at typing: the mapping's codomain schema
                              expression cod and the schema expression
                              has of h's source instance differ (CQL:
                              "mapping codomain is cod but transform
                              domain schema is has")
   dtc_wrong_value tgt on     at evaluation: M's target schema tgt and
                              the schema on of h's source instance
                              differ (CQL: "Target of mapping is tgt
                              but instances are on on")
   dtc_eq_order_bad           not a CQL answer: test 1 passed, and EM
                              does not hold the equations of M's
                              target, or EH those of the schema of h's
                              source instance (dtc_eqs_order_ok), or
                              EM is not a rearrangement of EH
                              (Permutation EM EH), so the call does
                              not describe a CQL run and test 2 is not
                              run *)
Inductive delta_trans_check_result
    (TE IM OK OV NM RT V Ty En2 Sym Fk2 Att2 Obj : Type) : Type :=
| dtc_ok
| dtc_wrong_written
    (cod has : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
| dtc_wrong_value
    (tgt on : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
| dtc_eq_order_bad.

Arguments dtc_ok {TE IM OK OV NM RT V Ty En2 Sym Fk2 Att2 Obj}.
Arguments dtc_wrong_written {TE IM OK OV NM RT V Ty En2 Sym Fk2 Att2 Obj}
  cod has.
Arguments dtc_wrong_value {TE IM OK OV NM RT V Ty En2 Sym Fk2 Att2 Obj}
  tgt on.
Arguments dtc_eq_order_bad {TE IM OK OV NM RT V Ty En2 Sym Fk2 Att2 Obj}.

(* Delta on a transform with its check in front.
   dtk_ok o                 accepted, and Delta finished with o
   dtk_wrong_written c x    refused at typing (as dtc_wrong_written)
   dtk_wrong_value t x      refused at evaluation (as dtc_wrong_value)
   dtk_eq_order_bad         not a CQL answer (as dtc_eq_order_bad)
   dtk_stop w               accepted, and Delta stopped with w
                            (Spec.delta_trans.delta_trans_stop) *)
Inductive delta_trans_checked_result
    (TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
     Gen1 Sk1 Gen2 Sk2 Obj : Type) : Type :=
| dtk_ok
    (o : Spec.delta_trans.delta_trans_out
           V Ty Sym En1 Fk1 Att1 Sk1 Sk2 Att2 Obj)
| dtk_wrong_written
    (cod has : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
| dtk_wrong_value
    (tgt on : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
| dtk_eq_order_bad
| dtk_stop
    (w : Spec.delta_trans.delta_trans_stop
           V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).

Arguments dtk_ok {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj} o.
Arguments dtk_wrong_written {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} cod has.
Arguments dtk_wrong_value {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen1 Sk1 Gen2 Sk2 Obj} tgt on.
Arguments dtk_eq_order_bad {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}.
Arguments dtk_stop {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj} w.

Section DeltaTransCheck.

  Variables TE IM OK OV NM RT : Type.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.

  (* CQL compares all of these with Java equals. *)
  Variable TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y}.
  Variable IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y}.
  Variable OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y}.
  Variable OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y}.
  Variable NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y}.
  Variable RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation SXP := (Spec.base_transform_shape.sch_xp TE IM OK OV NM RT).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  (* h: J1 -> J2, a transform of instances over schemas with M's
     target's kinds of names. *)
  Local Abbreviation tr :=
    (Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation res :=
    (delta_trans_check_result TE IM OK OV NM RT V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation kres :=
    (delta_trans_checked_result TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1
       En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation eq2 :=
    (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation tables1 :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj).
  Local Abbreviation tables2 :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj).
  Local Abbreviation ta1 := (Spec.base_talg.talg V Ty Sym Sk1 Att2 Obj).
  Local Abbreviation ta2 := (Spec.base_talg.talg V Ty Sym Sk2 Att2 Obj).
  Local Abbreviation dec1 :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
       (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)).
  Local Abbreviation dec2 :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
       (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)).

  (* XT: the resolved schema expression of M's codomain (CQL:
     F.type(G).second, resolved). XH: the resolved schema expression of
     h's source instance's schema (CQL: x.first.type(G), x = t.type(G),
     resolved). Step 1 compares XH with XT as written (CQL's argument
     order); step 2 compares the schema of h's source instance with M's
     target schema (CQL: receiver h.src().schema(), argument f.dst).
     EM: the equations of M's target schema as CQL's f.dst.eqs holds
     them (its iteration order and its repeats); EH: the equations of
     the schema of h's source instance as CQL's h.src().schema().eqs
     holds them.
     CQL: TransExpDelta.type, if (!G.eq(x.first.type(G),
     F.type(G).second)) throw...; then DeltaTransform,
     if (!h.src().schema().equals(f.dst)) throw...
     Between the two, EM and EH are checked to hold the stored
     equations of their schemas, as sets (dtc_eqs_order_ok), and EM to
     be a rearrangement of EH (Permutation EM EH, computed by
     dtc_eqs_permb); test 1 does not read them, so its answer does not
     depend on them. *)
  Definition delta_trans_check (XT XH : SXP) (M : mp) (EM : list eq2)
      (h : tr) (EH : list eq2) : res :=
    if Spec.base_transform_shape.sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec
         OV_eq_dec NM_eq_dec RT_eq_dec XH XT
    then
      if dtc_eqs_order_okb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec Obj_eq_dec
           (Spec.base_mapping.map_dst M) EM
         && dtc_eqs_order_okb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec Obj_eq_dec
              (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h)) EH
         && dtc_eqs_permb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec Obj_eq_dec EM EH
      then
        if dtc_sch_same_orderedb V_eq_dec Ty_eq_dec En2_eq_dec
             Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
             (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h)) EH
             (Spec.base_mapping.map_dst M) EM
        then dtc_ok
        else dtc_wrong_value (Spec.base_mapping.map_dst M)
               (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
      else dtc_eq_order_bad
    else dtc_wrong_written XT XH.

  (* The check first; then the delta_trans on h, with J1, A1 the
     saturated tables and type algebra of h's source and J2, A2 those of
     h's target, as delta_trans takes them. CQL: typing (CqlTyping)
     runs before evaluation (eval0); the DeltaTransform constructor
     throws before it builds src and dst. *)
  Definition delta_trans_checked (XT XH : SXP) (M : mp) (EM : list eq2)
      (h : tr) (EH : list eq2) (J1 : tables1) (A1 : ta1) (J2 : tables2) (A2 : ta2) : kres :=
    match delta_trans_check XT XH M EM h EH with
    | dtc_wrong_written c x => dtk_wrong_written c x
    | dtc_wrong_value t x => dtk_wrong_value t x
    | dtc_eq_order_bad => dtk_eq_order_bad
    | dtc_ok =>
        match Spec.delta_trans.delta_trans
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
                Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                M h J1 A1 J2 A2 with
        | Spec.delta_trans.dtr_ok o => dtk_ok o
        | Spec.delta_trans.dtr_stop w => dtk_stop w
        end
    end.

  (* The check first; then the delta_trans_sat, which saturates
     h's source with decider d1 and step limit fuel1 and h's target with
     d2 and fuel2, builds their type algebras, and runs delta_trans. *)
  Definition delta_trans_sat_checked
      (d1 : dec1) (fuel1 : nat) (d2 : dec2) (fuel2 : nat)
      (XT XH : SXP) (M : mp) (EM : list eq2) (h : tr) (EH : list eq2)
      : kres :=
    match delta_trans_check XT XH M EM h EH with
    | dtc_wrong_written c x => dtk_wrong_written c x
    | dtc_wrong_value t x => dtk_wrong_value t x
    | dtc_eq_order_bad => dtk_eq_order_bad
    | dtc_ok =>
        match Spec.delta_trans.delta_trans_sat
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
                Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                d1 fuel1 d2 fuel2 M h with
        | Spec.delta_trans.dtr_ok o => dtk_ok o
        | Spec.delta_trans.dtr_stop w => dtk_stop w
        end
    end.

End DeltaTransCheck.

Arguments delta_trans_check {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
  XT XH M EM h EH.
Arguments delta_trans_checked {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
  Sk2_eq_dec Obj_eq_dec XT XH M EM h EH J1 A1 J2 A2.
Arguments delta_trans_sat_checked {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1
  En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
  Sk2_eq_dec Obj_eq_dec d1 fuel1 d2 fuel2 XT XH M EM h EH.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/delta_trans_check.v). Statements only.     *)
(* ------------------------------------------------------------------ *)

(* The computed comparison of test 2 says exactly dtc_sch_same_ordered. *)
Definition dtc_sch_same_orderedb_correct : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (S1 S2 : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (E1 E2 : list (Spec.base_schema.sch_eq V Ty En Sym Fk Att Obj)),
    dtc_sch_same_orderedb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec S1 E1 S2 E2 = true
    <-> dtc_sch_same_ordered S1 E1 S2 E2.

(* The computed test of the equation order says exactly
   dtc_eqs_order_ok. *)
Definition dtc_eqs_order_okb_correct : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (E : list (Spec.base_schema.sch_eq V Ty En Sym Fk Att Obj)),
    dtc_eqs_order_okb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec S E = true
    <-> dtc_eqs_order_ok S E.

(* The computed rearrangement test says exactly Stdlib's Permutation. *)
Definition dtc_eqs_permb_correct : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (E1 E2 : list (Spec.base_schema.sch_eq V Ty En Sym Fk Att Obj)),
    dtc_eqs_permb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec E1 E2 = true
    <-> Permutation E1 E2.

(* When E1 and E2 hold the equations stored in S1 and S2
   (dtc_eqs_order_ok), whatever their order and repeats, the ordered
   comparison accepts only when the set comparison
   Spec.base_transform_shape.sch_same accepts: test 2 never accepts two
   schemas whose stored equations differ as sets. *)
Definition dtc_sch_same_ordered_refines : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (S1 S2 : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (E1 E2 : list (Spec.base_schema.sch_eq V Ty En Sym Fk Att Obj)),
    dtc_eqs_order_ok S1 E1 ->
    dtc_eqs_order_ok S2 E2 ->
    dtc_sch_same_ordered S1 E1 S2 E2 ->
    Spec.base_transform_shape.sch_same S1 S2.

(* The check accepts exactly when the schema expression of h's source
   instance is the same as written as M's codomain expression, EM and
   EH hold the stored equations of M's target and of h's source
   instance's schema, EM is a rearrangement of EH, and the schema of
   h's source instance is the same as M's target schema, by
   dtc_sch_same_ordered with EH and EM as the equation orders; it
   refuses at typing exactly when the expressions differ, naming XT
   and XH in that order; it answers dtc_eq_order_bad exactly when the
   expressions are the same and EM or EH does not hold its schema's
   equations or EM is not a rearrangement of EH; it refuses at
   evaluation exactly when the expressions are the same, those three
   conditions hold, and the schemas are not the same, naming M's
   target and h's source instance's schema in that order. *)
Definition delta_trans_check_correct : Prop :=
  forall (TE IM OK OV NM RT : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (XT XH : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (EM : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj))
         (h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj)
         (EH : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj)),
    let r := delta_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
               Fk2_eq_dec Att2_eq_dec Obj_eq_dec XT XH M EM h EH in
    let T_M := Spec.base_mapping.map_dst M in
    let S_h := Spec.base_instance.inst_sch (Spec.base_transform.tf_src h) in
    let orders := dtc_eqs_order_ok T_M EM /\ dtc_eqs_order_ok S_h EH
                  /\ Permutation EM EH in
    (r = dtc_ok
     <-> (Spec.base_transform_shape.sch_xp_same XH XT /\ orders /\
          dtc_sch_same_ordered S_h EH T_M EM)) /\
    (forall c x,
       r = dtc_wrong_written c x
       <-> (~ Spec.base_transform_shape.sch_xp_same XH XT /\
            c = XT /\ x = XH)) /\
    (r = dtc_eq_order_bad
     <-> (Spec.base_transform_shape.sch_xp_same XH XT /\ ~ orders)) /\
    (forall t x,
       r = dtc_wrong_value t x
       <-> (Spec.base_transform_shape.sch_xp_same XH XT /\ orders /\
            ~ dtc_sch_same_ordered S_h EH T_M EM /\
            t = T_M /\ x = S_h)).

(* Only h's source is looked at: two transforms with the same source
   instance (and the same equation order EH for its schema) get the
   same answer, whatever their targets and images. *)
Definition delta_trans_check_src_only : Prop :=
  forall (TE IM OK OV NM RT : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (XT XH : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (EM : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj))
         (EH : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj))
         (h h' : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                   Gen1 Sk1 Gen2 Sk2 Obj),
    Spec.base_transform.tf_src h = Spec.base_transform.tf_src h' ->
    delta_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec XT XH M EM h EH
    = delta_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec XT XH M EM h' EH.

(* Delta on a transform with its check, from saturated tables: a result
   or a stop of delta_trans comes only from an accepted pair, and is
   then exactly what delta_trans gives; a refusal is exactly the
   check's refusal, and delta_trans is then not consulted. *)
Definition delta_trans_checked_spec : Prop :=
  forall (TE IM OK OV NM RT : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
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
         (XT XH : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (EM : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj))
         (h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj)
         (EH : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj))
         (J1 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)
         (A1 : Spec.base_talg.talg V Ty Sym Sk1 Att2 Obj)
         (J2 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)
         (A2 : Spec.base_talg.talg V Ty Sym Sk2 Att2 Obj),
    let c := delta_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
               Fk2_eq_dec Att2_eq_dec Obj_eq_dec XT XH M EM h EH in
    let d := Spec.delta_trans.delta_trans
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
               Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
               M h J1 A1 J2 A2 in
    let k := delta_trans_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
               Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
               Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
               XT XH M EM h EH J1 A1 J2 A2 in
    (forall o, k = dtk_ok o
       <-> (c = dtc_ok /\ d = Spec.delta_trans.dtr_ok o)) /\
    (forall w, k = dtk_stop w
       <-> (c = dtc_ok /\ d = Spec.delta_trans.dtr_stop w)) /\
    (forall x y, k = dtk_wrong_written x y <-> c = dtc_wrong_written x y) /\
    (forall S x, k = dtk_wrong_value S x <-> c = dtc_wrong_value S x) /\
    (k = dtk_eq_order_bad <-> c = dtc_eq_order_bad).

(* The same, from h's presentations, with delta_trans_sat in place of
   delta_trans. *)
Definition delta_trans_sat_checked_spec : Prop :=
  forall (TE IM OK OV NM RT : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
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
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
         (fuel1 : nat)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
         (fuel2 : nat)
         (XT XH : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (EM : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj))
         (h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj)
         (EH : list (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj)),
    let c := delta_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
               Fk2_eq_dec Att2_eq_dec Obj_eq_dec XT XH M EM h EH in
    let d := Spec.delta_trans.delta_trans_sat
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
               Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
               d1 fuel1 d2 fuel2 M h in
    let k := delta_trans_sat_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
               Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
               Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
               d1 fuel1 d2 fuel2 XT XH M EM h EH in
    (forall o, k = dtk_ok o
       <-> (c = dtc_ok /\ d = Spec.delta_trans.dtr_ok o)) /\
    (forall w, k = dtk_stop w
       <-> (c = dtc_ok /\ d = Spec.delta_trans.dtr_stop w)) /\
    (forall x y, k = dtk_wrong_written x y <-> c = dtc_wrong_written x y) /\
    (forall S x, k = dtk_wrong_value S x <-> c = dtc_wrong_value S x) /\
    (k = dtk_eq_order_bad <-> c = dtc_eq_order_bad).
