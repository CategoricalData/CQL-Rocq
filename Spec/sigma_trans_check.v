(* Piece sigma-trans-check: Sigma on transforms refuses the wrong schema.
   Given a mapping M (CQL: F) and a transform h (CQL: t), accept
   `sigma F t` when the schema of h's SOURCE instance is M's source
   schema, and refuse otherwise. CQL checks this twice, and both are
   modelled, in CQL's order:
     1. at typing (TransExpSigma.type, CqlTyping.eq): the mapping's
        domain schema expression and the transform's source instance's
        schema expression, each resolved, are compared as written
        (SchExpRaw.equals). Refusal: "In sigma F t, mapping domain is
.. but transform domain schema is..".
     2. at evaluation (SigmaTransform constructor, Schema.equals): the
        two schema values. Refusal: "Source of mapping is.. but
        instances are on..".
   The schema expressions as written are the record sch_xp of
   base_transform_shape.v, passed in beside M and h (our schema
   record keeps no written form). The schema values are compared with
   schema_equalsb below (CQL Schema.equals: entities as a set, foreign
   keys and attributes as maps, the typeside by content, and the
   equations position by position, as collectionEq compares them in
   iteration order; a schema's equation list stands for that order).
   The target instance's schema is not looked at (neither CQL check
   does; that is the transform's own check, base-transform-shape).
   Also here: sigma_trans_checked, which runs the check first and
   applies sigma_trans (sigma_trans.v) only to an accepted pair, as
   CQL's constructor checks before it builds anything.
   Not here: well-formedness of h itself (base-transform-shape,
   base-transform-check); the construction (sigma-trans).
   Sources: CQL SigmaTransform,
   TransExpSigma.type, CqlTyping, SchExp*.equals, Schema.equals.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_transform Spec.base_transform_shape
  Spec.base_diverge_guard Spec.base_decide Spec.base_collage
  Spec.sigma_tables Spec.sigma_trans.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The answer of the check.                                            *)
(* ------------------------------------------------------------------ *)

(* Type arguments: TE IM OK OV NM RT those of a schema expression as
   written (Spec.base_transform_shape.sch_xp); V Ty En1 Sym Fk1 Att1 Obj
   those of M's source schema, which is also the kind of schema h's
   instances are given over (names of the same kinds; CQL: String).

   stc_ok                     accepted
   stc_wrong_written dom has  at typing: the mapping's domain schema
                              expression dom and the transform's source
                              instance's schema expression has differ
                              (CQL: "mapping domain is dom but
                              transform domain schema is has")
   stc_wrong_value src on     at evaluation: M's source schema src and
                              the schema on of h's source instance
                              differ (CQL: "Source of mapping is src
                              but instances are on on") *)
Inductive sigma_trans_check_result
    (TE IM OK OV NM RT V Ty En1 Sym Fk1 Att1 Obj : Type) : Type :=
| stc_ok
| stc_wrong_written
    (dom has : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
| stc_wrong_value
    (src on : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj).

Arguments stc_ok {TE IM OK OV NM RT V Ty En1 Sym Fk1 Att1 Obj}.
Arguments stc_wrong_written {TE IM OK OV NM RT V Ty En1 Sym Fk1 Att1 Obj}
  dom has.
Arguments stc_wrong_value {TE IM OK OV NM RT V Ty En1 Sym Fk1 Att1 Obj}
  src on.

(* Sigma on a transform with its check in front.
   stk_ok o                 accepted, and sigma_trans finished with o
   stk_wrong_written d h    refused at typing (as stc_wrong_written)
   stk_wrong_value s o      refused at evaluation (as stc_wrong_value)
   stk_stop w               accepted, and sigma_trans stopped with w *)
Inductive sigma_trans_checked_result
    (TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
     Gen1 Sk1 Gen2 Sk2 Obj : Type) : Type :=
| stk_ok
    (o : Spec.sigma_trans.sigma_trans_out
           V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
| stk_wrong_written
    (dom has : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
| stk_wrong_value
    (src on : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
| stk_stop
    (w : Spec.sigma_trans.sigma_trans_stop
           V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).

Arguments stk_ok {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj} o.
Arguments stk_wrong_written {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} dom has.
Arguments stk_wrong_value {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen1 Sk1 Gen2 Sk2 Obj} src on.
Arguments stk_stop {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj} w.

(* ------------------------------------------------------------------ *)
(* Equality of two schema values, as CQL's Schema.equals.              *)
(* ------------------------------------------------------------------ *)

(* CQL (Schema.equals): ens with ens.equals, fks and atts with
   Map.equals, typeSide with TypeSide.equals, and eqs with collectionEq:
   same size, then element by element in iteration order. The first
   four are compared as in Spec.base_transform_shape.sch_same (sets,
   maps, typeside by content); the equations are compared position by
   position, the list sch_eqs standing for the order in which CQL's
   eqs collection iterates. Two equations are equal when variable,
   entity and both sides are equal (CQL: Triple/Pair/Term equals). *)
Definition schema_equals {V Ty En Sym Fk Att Obj : Type}
    (S1 S2 : Spec.base_schema.schema V Ty En Sym Fk Att Obj) : Prop :=
  Spec.base_transform_shape.same_elems
    (Spec.base_schema.sch_ens S1) (Spec.base_schema.sch_ens S2)
  /\ Spec.base_transform_shape.same_map
       (Spec.base_schema.sch_fks S1) (Spec.base_schema.sch_fks S2)
  /\ Spec.base_transform_shape.same_map
       (Spec.base_schema.sch_atts S1) (Spec.base_schema.sch_atts S2)
  /\ Spec.base_transform_shape.ts_same
       (Spec.base_schema.sch_ts S1) (Spec.base_schema.sch_ts S2)
  /\ Spec.base_schema.sch_eqs S1 = Spec.base_schema.sch_eqs S2.

(* The computed form of schema_equals. *)
Definition schema_equalsb {V Ty En Sym Fk Att Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (S1 S2 : Spec.base_schema.schema V Ty En Sym Fk Att Obj) : bool :=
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
       (Spec.base_schema.sch_eqs S1) (Spec.base_schema.sch_eqs S2).

Section SigmaTransCheck.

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
  Local Abbreviation trS :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation res :=
    (sigma_trans_check_result TE IM OK OV NM RT V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation kres :=
    (sigma_trans_checked_result TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1
       En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation dec1 :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
       (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)).
  Local Abbreviation dec2 :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
       (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)).

  (* XM: the resolved schema expression of M's domain (CQL:
     F.type(G).first, resolved). XH: the resolved schema expression of
     h's source instance's schema (CQL: x.first.type(G), x = t.type(G),
     resolved). Step 1 compares XM and XH as written; step 2 compares
     M's source schema with the schema of h's source instance.
     CQL: TransExpSigma.type, if (!G.eq(x.first.type(G),
     F.type(G).first)) throw...; then SigmaTransform,
     if (!h.src().schema().equals(f.src)) throw... *)
  Definition sigma_trans_check (XM XH : SXP) (M : mp) (h : trS) : res :=
    if Spec.base_transform_shape.sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec
         OV_eq_dec NM_eq_dec RT_eq_dec XM XH
    then
      if schema_equalsb V_eq_dec Ty_eq_dec En1_eq_dec
           Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
           (Spec.base_mapping.map_src M)
           (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
      then stc_ok
      else stc_wrong_value (Spec.base_mapping.map_src M)
             (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
    else stc_wrong_written XM XH.

  (* The check first; sigma_trans only on an accepted pair, with the
     source side's options o1, decider d1 and step limit fuel1 and the
     target side's o2, d2, fuel2, as sigma_trans.v takes them.
     CQL: typing (CqlTyping) runs before evaluation (eval0); the
     SigmaTransform constructor throws before it builds src and dst. *)
  Definition sigma_trans_checked
      (o1 : Spec.base_diverge_guard.diverge_opts) (d1 : dec1) (fuel1 : nat)
      (o2 : Spec.base_diverge_guard.diverge_opts) (d2 : dec2) (fuel2 : nat)
      (XM XH : SXP) (M : mp) (h : trS) : kres :=
    match sigma_trans_check XM XH M h with
    | stc_wrong_written d x => stk_wrong_written d x
    | stc_wrong_value s x => stk_wrong_value s x
    | stc_ok =>
        match Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
                Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h with
        | Spec.sigma_trans.str_ok o => stk_ok o
        | Spec.sigma_trans.str_stop w => stk_stop w
        end
    end.

End SigmaTransCheck.

Arguments sigma_trans_check {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
  XM XH M h.
Arguments sigma_trans_checked {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
  Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 XM XH M h.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sigma_trans_check.v). Statements only.     *)
(* ------------------------------------------------------------------ *)

(* schema_equalsb computes schema_equals. *)
Definition schema_equalsb_correct : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (S1 S2 : Spec.base_schema.schema V Ty En Sym Fk Att Obj),
    schema_equalsb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec S1 S2 = true
    <-> schema_equals S1 S2.

(* The check accepts exactly when the two schema expressions are the
   same as written and M's source schema is the same as the schema of
   h's source instance; it refuses at typing exactly when the
   expressions differ, naming XM and XH in that order; it refuses at
   evaluation exactly when the expressions are the same and the
   schemas are not, naming M's source and h's source instance's schema
   in that order. *)
Definition sigma_trans_check_correct : Prop :=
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
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (XM XH : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj),
    let r := sigma_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
               Fk1_eq_dec Att1_eq_dec Obj_eq_dec XM XH M h in
    let S_M := Spec.base_mapping.map_src M in
    let S_h := Spec.base_instance.inst_sch (Spec.base_transform.tf_src h) in
    (r = stc_ok
     <-> (Spec.base_transform_shape.sch_xp_same XM XH /\
          schema_equals S_M S_h)) /\
    (forall d x,
       r = stc_wrong_written d x
       <-> (~ Spec.base_transform_shape.sch_xp_same XM XH /\
            d = XM /\ x = XH)) /\
    (forall s x,
       r = stc_wrong_value s x
       <-> (Spec.base_transform_shape.sch_xp_same XM XH /\
            ~ schema_equals S_M S_h /\
            s = S_M /\ x = S_h)).

(* Only h's source is looked at: two transforms with the same source
   instance get the same answer, whatever their targets and images. *)
Definition sigma_trans_check_src_only : Prop :=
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
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (XM XH : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h h' : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                   Gen1 Sk1 Gen2 Sk2 Obj),
    Spec.base_transform.tf_src h = Spec.base_transform.tf_src h' ->
    sigma_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Obj_eq_dec XM XH M h
    = sigma_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Obj_eq_dec XM XH M h'.

(* Sigma on a transform with its check: a result or a stop of
   sigma_trans comes only from an accepted pair, and is then exactly
   what sigma_trans gives; a refusal is exactly the check's refusal,
   and sigma_trans is then not consulted. *)
Definition sigma_trans_checked_spec : Prop :=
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
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
         (fuel2 : nat)
         (XM XH : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj),
    let c := sigma_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
               Fk1_eq_dec Att1_eq_dec Obj_eq_dec XM XH M h in
    let s := Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
               Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h in
    let k := sigma_trans_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
               Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
               Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
               o1 d1 fuel1 o2 d2 fuel2 XM XH M h in
    (forall o, k = stk_ok o
       <-> (c = stc_ok /\ s = Spec.sigma_trans.str_ok o)) /\
    (forall w, k = stk_stop w
       <-> (c = stc_ok /\ s = Spec.sigma_trans.str_stop w)) /\
    (forall d x, k = stk_wrong_written d x <-> c = stc_wrong_written d x) /\
    (forall S x, k = stk_wrong_value S x <-> c = stc_wrong_value S x).
