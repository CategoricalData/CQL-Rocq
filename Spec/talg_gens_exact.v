(* Piece talg-gens-exact: every generator of the type algebra is a
   labelled null of the collage or an attribute of a row, and its first
   entry in talg_sks holds its declared type.
   A bridge fact about the definitions of base_talg.v, the
   converse of Spec.base_talg.talg_of_null_gens and
   Spec.base_talg.talg_of_att_gens:
     - every entry (g, ty) of talg_sks A is either (inl s, ty) with
       (s, ty) the first entry of s in the collage's labelled nulls, or
       (inr (x, att), ty) with x a row of an entity en of the schema and
       att: en -> ty the first entry of att in the schema's attributes;
     - every generator of A (a key of talg_sks A) has a first entry
       there (what base_term_type's sort check reads with
       Spec.base_term_type.assoc_lookup), and that entry holds the
       declared type above.
   Stated for every schema, collage and table: talg_of builds talg_sks
   from first_keys of the collage's nulls, the schema's entity list, the
   rows of each entity and first_keys of the schema's attributes, so the
   fact needs no hypothesis on how the input was built.
   CQL: TalgSimplifier.talg_h0 puts into in.sks exactly colsks (as
   Chc.inLeftNC) and, for every en of ens, x of en(en), att of
   attsFrom(en), the key Chc.inRightNC(x, att) with sch.atts.get(att)'s
   type; Term.type reads sks.get.
   Not here: the sorts of terms built from the generators (talg-nf-sorts,
   term-sort-transport).*)

From Stdlib Require Import List.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_collage
  Spec.base_saturate Spec.base_term_type Spec.base_talg.

Set Warnings "-register-all".

(* "g is a generator the instance declares, with type ty":
     inl s        s's first entry in the collage's labelled nulls holds
                  ty (as an entry of first_keys, the list talg_of reads,
                  and as key_lookup, the first entry of col_sks);
     inr (x, att) for some entity en of the schema, x is a row of en and
                  att's first entry in the schema's attributes is
                  att: en -> ty (as an entry of first_keys and as
                  key_lookup).
   The forms of Spec.base_talg.talg_of_null_gens and
   Spec.base_talg.talg_of_att_gens, plus the key_lookup reading. *)
Definition talg_gen_declared {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (g : Spec.base_talg.talg_gen Sk Att) (ty : Ty) : Prop :=
  match g with
  | inl s =>
      In (s, ty)
         (Spec.base_saturate.first_keys Sk_eq_dec
            (Spec.base_collage.col_sks C))
      /\ Spec.base_saturate.key_lookup Sk_eq_dec s
           (Spec.base_collage.col_sks C) = Some ty
  | inr (x, att) =>
      exists en : En,
        In en (Spec.base_schema.sch_ens sc)
        /\ In x (Spec.base_saturate.sat_en En_eq_dec T en)
        /\ In (att, (en, ty))
              (Spec.base_saturate.first_keys Att_eq_dec
                 (Spec.base_schema.sch_atts sc))
        /\ Spec.base_saturate.key_lookup Att_eq_dec att
             (Spec.base_schema.sch_atts sc) = Some (en, ty)
  end.

(* For A = talg_of... sc C T:
     (1) every entry (g, ty) of talg_sks A is declared, with ty;
     (2) every generator g of A (In g (map fst (talg_sks A)), the form
         pi_types reads generators in) has a first entry in talg_sks A,
         found by Spec.base_term_type.assoc_lookup with
         Spec.base_talg.talg_gen_eq_dec (as Spec.pi_types.pi_types_sort
         passes it), and the type there is its declared type. *)
Definition talg_of_gens_exact : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
         (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att Obj),
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T
    = Spec.base_talg.ta_ok A ->
    (forall (g : Spec.base_talg.talg_gen Sk Att) (ty : Ty),
        In (g, ty) (Spec.base_talg.talg_sks A) ->
        talg_gen_declared En_eq_dec Att_eq_dec Sk_eq_dec sc C T g ty)
    /\ (forall g : Spec.base_talg.talg_gen Sk Att,
          In g (map fst (Spec.base_talg.talg_sks A)) ->
          exists ty : Ty,
            Spec.base_term_type.assoc_lookup
              (Spec.base_talg.talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
              g (Spec.base_talg.talg_sks A) = Some ty
            /\ talg_gen_declared En_eq_dec Att_eq_dec Sk_eq_dec sc C T g ty).
