(* Piece delta-functor: Delta respects identity and composition of
   transforms.
   For a fixed mapping M: S -> T, Delta on transforms (delta_trans.v,
   CQL `delta M h`) is a functor:
     - Delta_M of the identity transform on I is the identity transform
       on Delta_M(I)  (CQL: `delta M (identity I)` against
       `identity (delta M I)`);
     - Delta_M of the composite [t; u] is the composite of Delta_M t
       and Delta_M u  (CQL: `delta M [t; u]` against
       `[delta M t; delta M u]`).
   Paper: "We define a functor Delta_F: T-Inst -> S-Inst... For any
   alpha: I -> J in T-Inst, define Delta_F(alpha) = alpha o F~"
   (7-migration.tex, Def. `Deltadef`). Lean: `delta F: Instance T ⥤
   Instance S`, whose map_id and map_comp are fields of a Functor.
   Transforms are compared with base_transform_id_comp.v's tf_same
   (same source, same target, same image for every declared source
   generator and labelled null).
   Each law is stated over the computed functions: when the Delta
   instances it needs are computed, Delta of the transform is computed
   too and the two sides are tf_same. Every instance is saturated once,
   with its own decider and step limit, and that one saturation is used
   wherever the instance occurs (CQL keeps one algebra per instance).
   The composite law has one hypothesis on u: df_respects_rows (u sends
   entity terms with the same row in its source's tables to terms with
   the same row in its target's tables). Without it the law fails.
   Values need no hypothesis of their own: delta_intoY reads an entity
   term only through its row.
   Not here: the definitions of Delta on transforms (delta-trans), of
   the identity and the composite (base-transform-id-comp); checking a
   transform's shape or equations (base-transform-shape,
   base-transform-check); identity and composite MAPPINGS
   (delta-id-comp).
   Sources: paper Def. `Deltadef`,
   `inst_collage`; Lean `delta`; CQL TransExpDelta, DeltaTransform,
   IdentityTransform, ComposeTransform, TransExpCompose, Transform.repr /
   trans0 / reprT / trans.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_transform Spec.base_transform_id_comp Spec.delta_inst
  Spec.delta_trans.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* What the composite law assumes of u.                                *)
(* ------------------------------------------------------------------ *)

(* u: I2 -> I3, with J2 the saturated tables of I2 and J3 those of I3.
   Two entity terms of I2 that land in the same row of J2 are sent by u
   to terms that land in the same row of J3 (rows read with
   base_talg.talg_nf, CQL Algebra.nf; u applied with
   base_transform.tf_apply, CQL Transform.trans). This is what makes
   CQL's Transform.repr, "nf(trans0(repr(x)))", a map of rows that does
   not depend on which term of a row is translated: u read on the rows
   of the two instances. It also covers the values Delta reads:
   delta_inst.delta_intoY (CQL Algebra.intoY) looks at an entity term
   only through its row (talg_nf), and keeps labelled nulls, symbols,
   external values and variables as they are. *)
Definition df_respects_rows
    {V Ty EnT Sym FkT AttT Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (FkT_eq_dec  : forall x y : FkT,  {x = y} + {x <> y})
    (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
    (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
    (Gen3_eq_dec : forall x y : Gen3, {x = y} + {x <> y})
    (J2 : Spec.base_saturate.sat_tables V Ty EnT Sym FkT AttT Gen2 Sk2 Obj)
    (J3 : Spec.base_saturate.sat_tables V Ty EnT Sym FkT AttT Gen3 Sk3 Obj)
    (u : Spec.base_transform.transform V Ty EnT Sym FkT AttT Gen2 Sk2 Gen3 Sk3 Obj)
    : Prop :=
  forall (e1 e2 : Spec.base_term.term V Ty Sym FkT AttT Gen2 Sk2 Obj)
         (e1' e2' : Spec.base_term.term V Ty Sym FkT AttT Gen3 Sk3 Obj)
         (x : nat),
    Spec.base_talg.talg_nf FkT_eq_dec Gen2_eq_dec J2 e1 = Some x ->
    Spec.base_talg.talg_nf FkT_eq_dec Gen2_eq_dec J2 e2 = Some x ->
    Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec u e1 = inl e1' ->
    Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec u e2 = inl e2' ->
    Spec.base_talg.talg_nf FkT_eq_dec Gen3_eq_dec J3 e1'
      = Spec.base_talg.talg_nf FkT_eq_dec Gen3_eq_dec J3 e2'.

(* ------------------------------------------------------------------ *)
(* Propositions (to be proved in Proofs/delta_functor.v).              *)
(* ------------------------------------------------------------------ *)

(* Identity law. I is an instance presentation over T, saturated with
   decider d and step limit fuel to the tables J, with type algebra A;
   Delta_M(I) = delta_inst M J A finishes with oI. Then Delta_M of the
   identity transform on I, with I saturated by the same d and fuel on
   both sides, finishes; its source and its target are oI; and its
   transform is tf_same as the identity transform on the presentation
   of oI. *)
Definition delta_functor_id : Prop :=
  forall (V Ty Sym EnS FkS AttS EnT FkT AttT Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (EnS_eq_dec  : forall x y : EnS,  {x = y} + {x <> y})
         (FkS_eq_dec  : forall x y : FkS,  {x = y} + {x <> y})
         (AttS_eq_dec : forall x y : AttS, {x = y} + {x <> y})
         (EnT_eq_dec  : forall x y : EnT,  {x = y} + {x <> y})
         (FkT_eq_dec  : forall x y : FkT,  {x = y} + {x <> y})
         (AttT_eq_dec : forall x y : AttT, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (* equality of the generators (rows) and labelled nulls of
            Delta_M(I), used by tf_same's lookups *)
         (Row_eq_dec : forall x y : Spec.delta_inst.delta_row EnS,
                         {x = y} + {x <> y})
         (Y_eq_dec : forall x y : Spec.base_talg.talg_gen Sk AttT,
                       {x = y} + {x <> y})
         (d : Spec.base_decide.decider V Ty EnT Sym FkT AttT Gen Sk Obj
                (Spec.base_collage.collage V Ty EnT Sym FkT AttT Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym EnS FkS AttS EnT FkT AttT Obj)
         (I : Spec.base_instance.inst_pres V Ty EnT Sym FkT AttT Gen Sk Obj)
         (J : Spec.base_saturate.sat_tables V Ty EnT Sym FkT AttT Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk AttT Obj)
         (oI : Spec.delta_inst.delta_out V Ty Sym EnS FkS AttS Sk AttT Obj),
    Spec.base_saturate.saturate_inst EnT_eq_dec FkT_eq_dec Gen_eq_dec d fuel I
      = Spec.base_saturate.run_ok J ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec EnT_eq_dec Sym_eq_dec
      FkT_eq_dec AttT_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch I) (Spec.base_collage.inst_collage I) J
      = Spec.base_talg.ta_ok A ->
    Spec.delta_inst.delta_inst V Ty Sym EnS FkS AttS EnT FkT AttT Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec EnS_eq_dec FkS_eq_dec AttS_eq_dec
      EnT_eq_dec FkT_eq_dec AttT_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
      = Spec.delta_inst.dl_ok oI ->
    exists o : Spec.delta_trans.delta_trans_out V Ty Sym EnS FkS AttS Sk Sk AttT Obj,
      Spec.delta_trans.delta_trans_sat V Ty Sym EnS FkS AttS EnT FkT AttT
        Gen Sk Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec EnS_eq_dec FkS_eq_dec AttS_eq_dec
        EnT_eq_dec FkT_eq_dec AttT_eq_dec Gen_eq_dec Sk_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec
        d fuel d fuel M (Spec.base_transform_id_comp.tf_id I)
        = Spec.delta_trans.dtr_ok o /\
      Spec.delta_trans.dto_src o = oI /\
      Spec.delta_trans.dto_dst o = oI /\
      Spec.base_transform_id_comp.tf_same Row_eq_dec Y_eq_dec
        (Spec.delta_trans.dto_trans o)
        (Spec.base_transform_id_comp.tf_id (Spec.delta_inst.dlo_pres oI)).

(* Composite law. t: I1 -> I2 and u: I2 -> I3 are transforms over T
   whose composite [t; u] is c. Each instance Ik is saturated with its
   own decider dk and step limit nk, the same wherever Ik occurs; J2 and
   J3 are the tables of I2 and I3, and u respects rows from I2 to I3
   (df_respects_rows).
   If Delta_M t (from I1, I2) finishes with ot, Delta_M u (from I2, I3)
   finishes with ou, and their composite [Delta_M t; Delta_M u] is c',
   then Delta_M c (from I1, I3) finishes with some oc whose source is
   ot's, whose target is ou's, and whose transform is tf_same as c'. *)
Definition delta_functor_comp : Prop :=
  forall (V Ty Sym EnS FkS AttS EnT FkT AttT Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (EnS_eq_dec  : forall x y : EnS,  {x = y} + {x <> y})
         (FkS_eq_dec  : forall x y : FkS,  {x = y} + {x <> y})
         (AttS_eq_dec : forall x y : AttS, {x = y} + {x <> y})
         (EnT_eq_dec  : forall x y : EnT,  {x = y} + {x <> y})
         (FkT_eq_dec  : forall x y : FkT,  {x = y} + {x <> y})
         (AttT_eq_dec : forall x y : AttT, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Gen3_eq_dec : forall x y : Gen3, {x = y} + {x <> y})
         (Sk3_eq_dec  : forall x y : Sk3,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (* the middle check of [t; u]: presentations of I2 *)
         (P2_eq_dec : forall P Q : Spec.base_instance.inst_pres
                                     V Ty EnT Sym FkT AttT Gen2 Sk2 Obj,
                        {P = Q} + {P <> Q})
         (* the generators (rows) and labelled nulls of Delta_M(I1) and
            Delta_M(I2), and the middle check of
            [Delta_M t; Delta_M u]: presentations of Delta_M(I2) *)
         (Row_eq_dec : forall x y : Spec.delta_inst.delta_row EnS,
                         {x = y} + {x <> y})
         (Y1_eq_dec : forall x y : Spec.base_talg.talg_gen Sk1 AttT,
                        {x = y} + {x <> y})
         (Y2_eq_dec : forall x y : Spec.base_talg.talg_gen Sk2 AttT,
                        {x = y} + {x <> y})
         (PD2_eq_dec : forall P Q : Spec.base_instance.inst_pres
                                      V Ty EnS Sym FkS AttS
                                      (Spec.delta_inst.delta_row EnS)
                                      (Spec.base_talg.talg_gen Sk2 AttT) Obj,
                         {P = Q} + {P <> Q})
         (d1 : Spec.base_decide.decider V Ty EnT Sym FkT AttT Gen1 Sk1 Obj
                 (Spec.base_collage.collage V Ty EnT Sym FkT AttT Gen1 Sk1 Obj))
         (n1 : nat)
         (d2 : Spec.base_decide.decider V Ty EnT Sym FkT AttT Gen2 Sk2 Obj
                 (Spec.base_collage.collage V Ty EnT Sym FkT AttT Gen2 Sk2 Obj))
         (n2 : nat)
         (d3 : Spec.base_decide.decider V Ty EnT Sym FkT AttT Gen3 Sk3 Obj
                 (Spec.base_collage.collage V Ty EnT Sym FkT AttT Gen3 Sk3 Obj))
         (n3 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym EnS FkS AttS EnT FkT AttT Obj)
         (t : Spec.base_transform.transform V Ty EnT Sym FkT AttT
                Gen1 Sk1 Gen2 Sk2 Obj)
         (u : Spec.base_transform.transform V Ty EnT Sym FkT AttT
                Gen2 Sk2 Gen3 Sk3 Obj)
         (c : Spec.base_transform.transform V Ty EnT Sym FkT AttT
                Gen1 Sk1 Gen3 Sk3 Obj)
         (J2 : Spec.base_saturate.sat_tables V Ty EnT Sym FkT AttT Gen2 Sk2 Obj)
         (J3 : Spec.base_saturate.sat_tables V Ty EnT Sym FkT AttT Gen3 Sk3 Obj)
         (ot : Spec.delta_trans.delta_trans_out V Ty Sym EnS FkS AttS
                 Sk1 Sk2 AttT Obj)
         (ou : Spec.delta_trans.delta_trans_out V Ty Sym EnS FkS AttS
                 Sk2 Sk3 AttT Obj)
         (c' : Spec.base_transform.transform V Ty EnS Sym FkS AttS
                 (Spec.delta_inst.delta_row EnS) (Spec.base_talg.talg_gen Sk1 AttT)
                 (Spec.delta_inst.delta_row EnS) (Spec.base_talg.talg_gen Sk3 AttT)
                 Obj),
    (* [t; u] = c *)
    Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec P2_eq_dec t u = inl c ->
    (* J2 and J3 are the tables of I2 and I3, saturated as Delta_M u
       saturates them (these two equations only name J2 and J3: they
       hold whenever Delta_M u finishes); u respects rows *)
    Spec.base_saturate.saturate_inst EnT_eq_dec FkT_eq_dec Gen2_eq_dec d2 n2
      (Spec.base_transform.tf_src u) = Spec.base_saturate.run_ok J2 ->
    Spec.base_saturate.saturate_inst EnT_eq_dec FkT_eq_dec Gen3_eq_dec d3 n3
      (Spec.base_transform.tf_dst u) = Spec.base_saturate.run_ok J3 ->
    df_respects_rows FkT_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec J2 J3 u ->
    (* Delta_M t and Delta_M u finish *)
    Spec.delta_trans.delta_trans_sat V Ty Sym EnS FkS AttS EnT FkT AttT
      Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec EnS_eq_dec FkS_eq_dec AttS_eq_dec
      EnT_eq_dec FkT_eq_dec AttT_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      d1 n1 d2 n2 M t = Spec.delta_trans.dtr_ok ot ->
    Spec.delta_trans.delta_trans_sat V Ty Sym EnS FkS AttS EnT FkT AttT
      Gen2 Sk2 Gen3 Sk3 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec EnS_eq_dec FkS_eq_dec AttS_eq_dec
      EnT_eq_dec FkT_eq_dec AttT_eq_dec Gen2_eq_dec Sk2_eq_dec
      Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
      d2 n2 d3 n3 M u = Spec.delta_trans.dtr_ok ou ->
    (* [Delta_M t; Delta_M u] = c' *)
    Spec.base_transform_id_comp.tf_comp Row_eq_dec Y1_eq_dec
      Row_eq_dec Y2_eq_dec PD2_eq_dec
      (Spec.delta_trans.dto_trans ot) (Spec.delta_trans.dto_trans ou)
      = inl c' ->
    exists oc : Spec.delta_trans.delta_trans_out V Ty Sym EnS FkS AttS
                  Sk1 Sk3 AttT Obj,
      Spec.delta_trans.delta_trans_sat V Ty Sym EnS FkS AttS EnT FkT AttT
        Gen1 Sk1 Gen3 Sk3 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec EnS_eq_dec FkS_eq_dec AttS_eq_dec
        EnT_eq_dec FkT_eq_dec AttT_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
        d1 n1 d3 n3 M c = Spec.delta_trans.dtr_ok oc /\
      Spec.delta_trans.dto_src oc = Spec.delta_trans.dto_src ot /\
      Spec.delta_trans.dto_dst oc = Spec.delta_trans.dto_dst ou /\
      Spec.base_transform_id_comp.tf_same Row_eq_dec Y1_eq_dec
        (Spec.delta_trans.dto_trans oc) c'.
