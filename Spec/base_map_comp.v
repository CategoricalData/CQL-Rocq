(* Piece base-map-comp: composition of mappings, `[ M1; M2 ]`.
   Given a mapping M1 (S to T) and a mapping M2 (T' to U), CQL answers
   in two steps, in this order:
     1. typing (MapExpComp.type), before anything is evaluated: the
        target schema expression of M1 and the source schema expression
        of M2, each resolved, must be equal as expressions
        (CqlTyping.eq; SchExpRaw.equals / SchExpEmpty.equals). If not:
        "Cod of first arg,... is not equal to dom of second arg...".
        The type of the composite is (source expression of M1, target
        expression of M2).
     2. evaluation (Mapping.compose): the two schema records, M1's
        target and M2's source, must be equal by Schema.equals (entities
        a set, foreign keys and attributes maps, the typeside, and the
        equations compared position by position). If not: "Anomaly,
        please report." Then the composite:
          - a source entity goes to the M2-image of its M1-image;
          - a source foreign key goes to (the M2-image of the entity
            where its M1-path starts, the M2-paths of the foreign keys
            of its M1-path, concatenated in order);
          - a source attribute keeps its M1 variable; its entity is the
            M2-image of the M1 entity; its term is the M1 term
            translated along M2 (Mapping.trans on schema terms, which is
            what the private `subst` of Mapping.compose computes).
   An image needed from M2 that M2 does not have gives the error value
   `cr_err`, naming it; no mapping is made up.
   Not here: the shape check and the equation check of the composite
   (other pieces), Delta along a composite (another piece).
   The law (to be proved): translating a term along the composite gives
   what translating it along M1 and then along M2 gives.*)

From Stdlib Require Import List.
Import ListNotations.
Local Open Scope bool_scope.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_translate.
From CqlCoq Require Spec.base_transform_shape.

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Step 1: schema expressions, resolved, and their comparison.         *)
(* ------------------------------------------------------------------ *)

(* A schema expression after `resolve` (variables already followed to
   the expression they name). Only two of CQL's schema-expression forms
   are covered, empty and literal; CQL's other SchExp classes are not
   modelled and have no constructor here:
     srx_empty ts   CQL: SchExpEmpty, `empty: Ty`; ts is its typeside
                    expression, resolved (SchExpEmpty.resolve resolves
                    it).
     srx_lit x      CQL: SchExpRaw, `literal: Ty {... }`, as written
                    (SchExpRaw.resolve returns itself), in the record
                    sch_xp of the piece base-transform-shape.
   TE, IM, OK, OV, NM, RT as in sch_xp: typeside expressions, schema
   expressions (imports), option names and values, names, raw terms. *)
Inductive sch_rxp (TE IM OK OV NM RT : Type) : Type :=
| srx_empty (ts : TE)
| srx_lit (x : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT).

Arguments srx_empty {TE IM OK OV NM RT} ts.
Arguments srx_lit {TE IM OK OV NM RT} x.

Section RxpSame.

  Variables TE IM OK OV NM RT : Type.

  Local Abbreviation SX := (sch_rxp TE IM OK OV NM RT).

  (* SchExp equals after resolve. A different class is never equal
     (getClass() != obj.getClass()); two empty schemas are equal when
     their typeside expressions are; two literals as in sch_xp_same
     (SchExpRaw.equals). *)
  Definition sch_rxp_same (x1 x2 : SX) : Prop :=
    match x1, x2 with
    | srx_empty t1, srx_empty t2 => t1 = t2
    | srx_lit l1, srx_lit l2 => Spec.base_transform_shape.sch_xp_same l1 l2
    | _, _ => False
    end.

  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.

  Definition sch_rxp_sameb (x1 x2 : SX) : bool :=
    match x1, x2 with
    | srx_empty t1, srx_empty t2 =>
        Spec.base_transform_shape.dec_eqb TE_eq_dec t1 t2
    | srx_lit l1, srx_lit l2 =>
        Spec.base_transform_shape.sch_xp_sameb
          TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec l1 l2
    | _, _ => false
    end.

  (* The answer of typing `[ M1; M2 ]`, given the type (source
     expression, target expression) of M1 and of M2.
       ctr_ok dom cod            the composite's type
       ctr_cod_dom_differ c d    refused: c, the target expression of
                                 M1, is not equal to d, the source
                                 expression of M2 ("Cod of first arg,
                                 c is not equal to dom of second arg,
                                 d"). *)
  Inductive comp_type_result : Type :=
  | ctr_ok (dom cod : SX)
  | ctr_cod_dom_differ (cod1 dom2 : SX).

  (* MapExpComp.type. *)
  Definition map_exp_comp_type (ty1 ty2 : SX * SX) : comp_type_result :=
    if sch_rxp_sameb (snd ty1) (fst ty2)
    then ctr_ok (fst ty1) (snd ty2)
    else ctr_cod_dom_differ (snd ty1) (fst ty2).

End RxpSame.

Arguments sch_rxp_same {TE IM OK OV NM RT} x1 x2.
Arguments sch_rxp_sameb {TE IM OK OV NM RT}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec x1 x2.
Arguments ctr_ok {TE IM OK OV NM RT} dom cod.
Arguments ctr_cod_dom_differ {TE IM OK OV NM RT} cod1 dom2.
Arguments map_exp_comp_type {TE IM OK OV NM RT}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec ty1 ty2.

(* ------------------------------------------------------------------ *)
(* Step 2: the schema records, compared as Schema.equals does.         *)
(* ------------------------------------------------------------------ *)

Section SchemaEquals.

  Variables V Ty En Sym Fk Att Obj : Type.

  Local Abbreviation SCH := (schema V Ty En Sym Fk Att Obj).

  (* Schema.equals: ens the same set, fks the same map, atts the same
     map, the typeside the same (TypeSide.equals, as ts_same of the
     piece), and the equations the same list: same length, equal
     position by position (collectionEq). sch_eqs is the record's
     equation collection in its iteration order. *)
  Definition sch_equals (S1 S2 : SCH) : Prop :=
    Spec.base_transform_shape.same_elems (sch_ens S1) (sch_ens S2)
    /\ Spec.base_transform_shape.same_map (sch_fks S1) (sch_fks S2)
    /\ Spec.base_transform_shape.same_map (sch_atts S1) (sch_atts S2)
    /\ Spec.base_transform_shape.ts_same (sch_ts S1) (sch_ts S2)
    /\ sch_eqs S1 = sch_eqs S2.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Definition sch_equalsb (S1 S2 : SCH) : bool :=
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
         (sch_eqs S1) (sch_eqs S2).

End SchemaEquals.

Arguments sch_equals {V Ty En Sym Fk Att Obj} S1 S2.
Arguments sch_equalsb {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec S1 S2.

(* ------------------------------------------------------------------ *)
(* Step 2: building the composite.                                     *)
(* ------------------------------------------------------------------ *)

(* Apply f to every element, left to right; the first error stops. *)
Fixpoint mc_traverse {A B E : Type} (f : A -> B + E) (l : list A)
    : list B + E :=
  match l with
  | [] => inl []
  | x :: l' =>
      match f x with
      | inr e => inr e
      | inl y =>
          match mc_traverse f l' with
          | inr e => inr e
          | inl ys => inl (y :: ys)
          end
      end
  end.

Section Compose.

  (* M1: (En1, Fk1, Att1) to (En2, Fk2, Att2);
     M2: (En2, Fk2, Att2) to (En3, Fk3, Att3).
     V, Ty, Sym, Obj shared, as in base_mapping.v. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation MP12 := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation MP23 := (mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj).
  Local Abbreviation MP13 := (mapping V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Obj).
  Local Abbreviation AI2 := (att_image V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation AI3 := (att_image V Ty En3 Sym Fk3 Att3 Obj).

  (* Why there is no composite.
       ce_cod_dom          typing refused the pair (step 1);
       ce_schemas_differ   M1's target record is not Schema.equals to
                           M2's source record ("Anomaly, please
                           report.");
       ce_no_en_image e    the middle entity e is needed and M2 has no
                           image for it (CQL: m2.ens.get(e) is null);
       ce_no_fk_image k    the middle foreign key k is needed and M2 has
                           no image for it (CQL: m2.fks.get(k) is null,
                           then dereferenced);
       ce_no_att_image a   the middle attribute a is needed and M2 has
                           no image for it (CQL: m2.atts.get(a) is null,
                           then dereferenced). *)
  Inductive comp_error : Type :=
  | ce_cod_dom
  | ce_schemas_differ
  | ce_no_en_image (e : En2)
  | ce_no_fk_image (k : Fk2)
  | ce_no_att_image (a : Att2).

  Inductive comp_result : Type :=
  | cr_ok (M : MP13)
  | cr_err (e : comp_error).

  (* The M2-image of a middle entity. *)
  Definition mc_en (M2 : MP23) (e2 : En2) : En3 + comp_error :=
    match map_en_img En2_eq_dec M2 e2 with
    | Some e3 => inl e3
    | None => inr (ce_no_en_image e2)
    end.

  (* The M2-path of a middle foreign key. *)
  Definition mc_fk_path (M2 : MP23) (k2 : Fk2) : list Fk3 + comp_error :=
    match map_fk_img Fk2_eq_dec M2 k2 with
    | Some (_, p) => inl p
    | None => inr (ce_no_fk_image k2)
    end.

  (* A middle path made into a target path: the M2-paths of its foreign
     keys, concatenated in order. *)
  Definition mc_path (M2 : MP23) (p : list Fk2) : list Fk3 + comp_error :=
    match mc_traverse (mc_fk_path M2) p with
    | inr e => inr e
    | inl ps => inl (concat ps)
    end.

  (* A middle schema term translated along M2 (Mapping.trans with no
     generators and no labelled nulls; the private `subst`). *)
  Definition mc_term (M2 : MP23) (t : sch_term V Ty Sym Fk2 Att2 Obj)
      : sch_term V Ty Sym Fk3 Att3 Obj + comp_error :=
    match map_trans_term (Gen := Empty_set) (Sk := Empty_set)
            V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t with
    | tr_ok u => inl u
    | tr_err (te_no_fk_image k) => inr (ce_no_fk_image k)
    | tr_err (te_no_att_image a) => inr (ce_no_att_image a)
    end.

  (* One entry of M1's entity map. *)
  Definition mc_en_entry (M2 : MP23) (p : En1 * En2)
      : (En1 * En3) + comp_error :=
    match mc_en M2 (snd p) with
    | inr e => inr e
    | inl e3 => inl (fst p, e3)
    end.

  (* One entry of M1's foreign-key map. *)
  Definition mc_fk_entry (M2 : MP23) (p : Fk1 * (En2 * list Fk2))
      : (Fk1 * (En3 * list Fk3)) + comp_error :=
    match mc_en M2 (fst (snd p)) with
    | inr e => inr e
    | inl e3 =>
        match mc_path M2 (snd (snd p)) with
        | inr e => inr e
        | inl l => inl (fst p, (e3, l))
        end
    end.

  (* One entry of M1's attribute map. *)
  Definition mc_att_entry (M2 : MP23) (p : Att1 * AI2)
      : (Att1 * AI3) + comp_error :=
    match mc_en M2 (ai_en (snd p)) with
    | inr e => inr e
    | inl e3 =>
        match mc_term M2 (ai_term (snd p)) with
        | inr e => inr e
        | inl t => inl (fst p, Build_att_image (ai_var (snd p)) e3 t)
        end
    end.

  (* Mapping.compose. *)
  Definition map_compose (M1 : MP12) (M2 : MP23) : comp_result :=
    if sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
         Att2_eq_dec Obj_eq_dec (map_dst M1) (map_src M2)
    then
      match mc_traverse (mc_en_entry M2) (map_ens M1) with
      | inr e => cr_err e
      | inl ens =>
      match mc_traverse (mc_fk_entry M2) (map_fks M1) with
      | inr e => cr_err e
      | inl fks =>
      match mc_traverse (mc_att_entry M2) (map_atts M1) with
      | inr e => cr_err e
      | inl atts => cr_ok (Build_mapping (map_src M1) (map_dst M2) ens fks atts)
      end end end
    else cr_err ce_schemas_differ.

  (* The needed images all exist in M2: for every entry of M1, the
     image of its middle entity, of every middle foreign key of its
     path, and of every middle foreign key and attribute of its term. *)
  Definition mc_covered (M1 : MP12) (M2 : MP23) : Prop :=
    (forall e1 e2, In (e1, e2) (map_ens M1) ->
       exists e3, map_en_img En2_eq_dec M2 e2 = Some e3)
    /\ (forall k e2 p, In (k, (e2, p)) (map_fks M1) ->
          (exists e3, map_en_img En2_eq_dec M2 e2 = Some e3)
          /\ (forall k2, In k2 p ->
                exists i, map_fk_img Fk2_eq_dec M2 k2 = Some i))
    /\ (forall a img, In (a, img) (map_atts M1) ->
          (exists e3, map_en_img En2_eq_dec M2 (ai_en img) = Some e3)
          /\ (forall k2, In k2 (term_fks (ai_term img)) ->
                exists i, map_fk_img Fk2_eq_dec M2 k2 = Some i)
          /\ (forall a2, In a2 (term_atts (ai_term img)) ->
                exists i, map_att_img Att2_eq_dec M2 a2 = Some i)).

End Compose.

Arguments ce_cod_dom {En2 Fk2 Att2}.
Arguments ce_schemas_differ {En2 Fk2 Att2}.
Arguments ce_no_en_image {En2 Fk2 Att2} e.
Arguments ce_no_fk_image {En2 Fk2 Att2} k.
Arguments ce_no_att_image {En2 Fk2 Att2} a.
Arguments cr_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} M.
Arguments cr_err {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} e.
Arguments mc_en {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj} En2_eq_dec M2 e2.
Arguments mc_fk_path {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj} Fk2_eq_dec M2 k2.
Arguments mc_path {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj} Fk2_eq_dec M2 p.
Arguments mc_term {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj}
  V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t.
Arguments mc_en_entry {V Ty Sym En1 En2 Fk2 Att2 En3 Fk3 Att3 Obj}
  En2_eq_dec M2 p.
Arguments mc_fk_entry {V Ty Sym Fk1 En2 Fk2 Att2 En3 Fk3 Att3 Obj}
  En2_eq_dec Fk2_eq_dec M2 p.
Arguments mc_att_entry {V Ty Sym Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj}
  V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec M2 p.
Arguments map_compose {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj}
  V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
  M1 M2.
Arguments mc_covered {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj}
  En2_eq_dec Fk2_eq_dec Att2_eq_dec M1 M2.

(* ------------------------------------------------------------------ *)
(* Steps 1 and 2 together: `[ M1; M2 ]`.                              *)
(* ------------------------------------------------------------------ *)

(* MapExpComp: typing first (ty1, ty2 are the types of M1 and M2: each
   a pair (source expression, target expression), resolved); only a
   pair that passes typing is evaluated (MapExpComp.eval0 calls
   Mapping.compose). *)
Definition map_exp_comp
    {TE IM OK OV NM RT : Type}
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type}
    (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
    (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
    (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
    (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
    (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
    (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (ty1 ty2 : sch_rxp TE IM OK OV NM RT * sch_rxp TE IM OK OV NM RT)
    (M1 : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
    : comp_result V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj :=
  match map_exp_comp_type TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
          RT_eq_dec ty1 ty2 with
  | ctr_cod_dom_differ _ _ => cr_err ce_cod_dom
  | ctr_ok _ _ =>
      map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Obj_eq_dec M1 M2
  end.

(* ------------------------------------------------------------------ *)
(* The variables of a term, and attribute images with one variable.    *)
(* ------------------------------------------------------------------ *)

Section Vars.

  Variables V Ty Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  (* Every variable occurring in t. *)
  Fixpoint mc_term_vars (t : tm) {struct t} : list V :=
    match t with
    | t_var x => [x]
    | t_sym _ args => flat_map mc_term_vars args
    | t_att _ arg => mc_term_vars arg
    | t_fk _ arg => mc_term_vars arg
    | t_gen _ => []
    | t_sk _ => []
    | t_obj _ _ => []
    end.

End Vars.

Arguments mc_term_vars {V Ty Sym Fk Att Gen Sk Obj} _.

(* Every attribute image of M has no variable but its own (CQL reads
   the image term in the context holding that one variable). *)
Definition att_images_one_var
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) : Prop :=
  forall a img x,
    In (a, img) (map_atts M) ->
    In x (mc_term_vars (ai_term img)) ->
    x = ai_var img.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_map_comp.v). Statements only.         *)
(* ------------------------------------------------------------------ *)

(* The computed comparison of resolved schema expressions is
   sch_rxp_same. *)
Definition sch_rxp_sameb_correct : Prop :=
  forall (TE IM OK OV NM RT : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (x1 x2 : sch_rxp TE IM OK OV NM RT),
    sch_rxp_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
      x1 x2 = true
    <-> sch_rxp_same x1 x2.

(* The computed comparison of schema records is sch_equals. *)
Definition sch_equalsb_correct : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (S1 S2 : schema V Ty En Sym Fk Att Obj),
    sch_equalsb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec S1 S2 = true
    <-> sch_equals S1 S2.

(* Typing: the composite has type (source of M1, target of M2) exactly
   when M1's target expression and M2's source expression are the
   same; otherwise the refusal names those two expressions. *)
Definition map_exp_comp_type_correct : Prop :=
  forall (TE IM OK OV NM RT : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (ty1 ty2 : sch_rxp TE IM OK OV NM RT * sch_rxp TE IM OK OV NM RT),
    (sch_rxp_same (snd ty1) (fst ty2) ->
       map_exp_comp_type TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
         RT_eq_dec ty1 ty2 = ctr_ok (fst ty1) (snd ty2))
    /\ (~ sch_rxp_same (snd ty1) (fst ty2) ->
       map_exp_comp_type TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
         RT_eq_dec ty1 ty2 = ctr_cod_dom_differ (snd ty1) (fst ty2)).

(* `[ M1; M2 ]`: refused at typing when the middle expressions differ,
   whatever the records; otherwise the answer of Mapping.compose. *)
Definition map_exp_comp_steps : Prop :=
  forall (TE IM OK OV NM RT : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (ty1 ty2 : sch_rxp TE IM OK OV NM RT * sch_rxp TE IM OK OV NM RT)
         (M1 : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj),
    (~ sch_rxp_same (snd ty1) (fst ty2) ->
       map_exp_comp TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
         V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
         Obj_eq_dec ty1 ty2 M1 M2 = cr_err ce_cod_dom)
    /\ (sch_rxp_same (snd ty1) (fst ty2) ->
       map_exp_comp TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
         V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
         Obj_eq_dec ty1 ty2 M1 M2
       = map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
           Att2_eq_dec Obj_eq_dec M1 M2).

(* Mapping.compose refuses with "schemas differ" exactly when M1's
   target record is not Schema.equals to M2's source record. *)
Definition map_compose_schemas_differ : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (M1 : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj),
    map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec M1 M2 = cr_err ce_schemas_differ
    <-> ~ sch_equals (map_dst M1) (map_src M2).

(* An error of Mapping.compose is true: a missing image is really
   missing from M2, and the typing error never comes from it. *)
Definition map_compose_error_true : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (M1 : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
         (e : comp_error En2 Fk2 Att2),
    map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec M1 M2 = cr_err e ->
    match e with
    | ce_cod_dom => False
    | ce_schemas_differ => True
    | ce_no_en_image e2 => map_en_img En2_eq_dec M2 e2 = None
    | ce_no_fk_image k2 => map_fk_img Fk2_eq_dec M2 k2 = None
    | ce_no_att_image a2 => map_att_img Att2_eq_dec M2 a2 = None
    end.

(* Mapping.compose gives a mapping exactly when the two middle records
   are Schema.equals and M2 has every image the entries of M1 need. *)
Definition map_compose_ok_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (M1 : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj),
    (exists M, map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                 Att2_eq_dec Obj_eq_dec M1 M2 = cr_ok M)
    <-> (sch_equals (map_dst M1) (map_src M2)
         /\ mc_covered En2_eq_dec Fk2_eq_dec Att2_eq_dec M1 M2).

(* What the composite is: source of M1, target of M2, and its images as
   described in the header (entity, foreign key, attribute). A key
   without an M1-image has no image in the composite. *)
Definition map_compose_images : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (M1 : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
         (M : mapping V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Obj),
    map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec M1 M2 = cr_ok M ->
    map_src M = map_src M1
    /\ map_dst M = map_dst M2
    /\ (forall e1,
          map_en_img En1_eq_dec M e1
          = match map_en_img En1_eq_dec M1 e1 with
            | None => None
            | Some e2 => map_en_img En2_eq_dec M2 e2
            end)
    /\ (forall k, map_fk_img Fk1_eq_dec M1 k = None ->
          map_fk_img Fk1_eq_dec M k = None)
    /\ (forall k e2 p, map_fk_img Fk1_eq_dec M1 k = Some (e2, p) ->
          exists e3 imgs,
            map_en_img En2_eq_dec M2 e2 = Some e3
            /\ map (map_fk_img Fk2_eq_dec M2) p = map Some imgs
            /\ map_fk_img Fk1_eq_dec M k = Some (e3, concat (map snd imgs)))
    /\ (forall a, map_att_img Att1_eq_dec M1 a = None ->
          map_att_img Att1_eq_dec M a = None)
    /\ (forall a img, map_att_img Att1_eq_dec M1 a = Some img ->
          exists e3 t,
            map_en_img En2_eq_dec M2 (ai_en img) = Some e3
            /\ map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                 V_eq_dec Fk2_eq_dec Att2_eq_dec M2 (ai_term img) = tr_ok t
            /\ map_att_img Att1_eq_dec M a
               = Some (Build_att_image (ai_var img) e3 t)).

(* The law: translating a term along the composite gives what
   translating it along M1 and then along M2 gives (CQL MappingTest:
   compose(f, g).trans(t) = g.trans(f.trans(t)); Lean collage_comp).
   A term without a translation along M1 has none along the composite,
   with the same error. Assumed: every attribute image of M2 has no
   variable but its own. *)
Definition map_compose_trans : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (M1 : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (M2 : mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
         (M : mapping V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Obj)
         (t : term V Ty Sym Fk1 Att1 Gen Sk Obj),
    map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec M1 M2 = cr_ok M ->
    att_images_one_var M2 ->
    (forall t1,
       map_trans_term (Gen := Gen) (Sk := Sk)
         V_eq_dec Fk1_eq_dec Att1_eq_dec M1 t = tr_ok t1 ->
       exists t3,
         map_trans_term (Gen := Gen) (Sk := Sk)
           V_eq_dec Fk2_eq_dec Att2_eq_dec M2 t1 = tr_ok t3
         /\ map_trans_term (Gen := Gen) (Sk := Sk)
              V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok t3)
    /\ (forall e,
       map_trans_term (Gen := Gen) (Sk := Sk)
         V_eq_dec Fk1_eq_dec Att1_eq_dec M1 t = tr_err e ->
       map_trans_term (Gen := Gen) (Sk := Sk)
         V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_err e).
