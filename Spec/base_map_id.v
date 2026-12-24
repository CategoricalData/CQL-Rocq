(* Piece base-map-id: the identity mapping on a schema.
   The identity mapping on a schema S goes from S to S and sends
     - each entity of S to itself;
     - each foreign key k of S, declared from entity src, to the pair
       (src, [k]): the path of one foreign key, k itself;
     - each attribute a of S, declared on entity en, to the image
       (v, en, a(v)): the term a applied to the variable v.
   The law: translating a term along the identity mapping gives the
   term back, for every term whose foreign keys and attributes are all
   declared in S. This is the form, on terms, of the law that the
   identity schema mapping goes to the identity (Lean
   `SchemaMapping.collage_id`).
   Not here: that the identity passes the shape and equation checks of
   a mapping; composition; Delta along the identity; `include S T`.
   Sources: CQL `Mapping.id`, `MapExpId`, `Mapping.trans`, `Util.id`;
   Lean `SchemaMapping.id`, `collage_id`, `collageIdIso`; paper Def.
   `sch_mapping`, Remark `collagefunctor`.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_typeside
  Spec.base_term_type Spec.base_schema Spec.base_mapping
  Spec.base_translate.

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.

(* ------------------------------------------------------------------ *)
(* The identity mapping.                                               *)
(* ------------------------------------------------------------------ *)

Section MapId.

  (* V, Ty, En, Sym, Fk, Att, Obj as in base_schema.v. The source and
     the target are the same schema, so En1 = En2 = En, Fk1 = Fk2 = Fk,
     Att1 = Att2 = Att. *)
  Variables V Ty En Sym Fk Att Obj : Type.

  Local Abbreviation sch := (schema V Ty En Sym Fk Att Obj).

  (* The image of the attribute a, declared on entity en:
     (v, en, a(v)).
     CQL: new Triple<>(v, s.atts.get(att).first,
                       Term.Att(att, Term.Var(v))). *)
  Definition map_id_att_image (v : V) (a : Att) (en : En)
    : att_image V Ty En Sym Fk Att Obj :=
    Build_att_image v en
      (t_att (Gen := Empty_set) (Sk := Empty_set) a (t_var v)).

  (* The identity mapping on S, with v the variable of every attribute
     image (CQL: the string "v").
       map_src, map_dst  S and S.          CQL: id(s, Optional.of(s))
       map_ens   (e, e) for each entity e of S, in order.
                                           CQL: Util.id(s.ens)
       map_fks   (k, (src, [k])) for each entry (k, (src, tgt)) of the
                 foreign keys of S, in order.
                 CQL: fks.put(fk, new Pair<>(s.fks.get(fk).first,
                                  Collections.singletonList(fk)))
       map_atts  (a, (v, en, a(v))) for each entry (a, (en, ty)) of the
                 attributes of S, in order.
                 CQL: atts.put(att, new Triple<>(v, s.atts.get(att).first,
                                   Term.Att(att, Term.Var(v)))) *)
  Definition map_id (v : V) (S : sch)
    : mapping V Ty Sym En Fk Att En Fk Att Obj :=
    Build_mapping S S
      (map (fun e => (e, e)) (sch_ens S))
      (map (fun kd => (fst kd, (fst (snd kd), [fst kd]))) (sch_fks S))
      (map (fun ad => (fst ad, map_id_att_image v (fst ad) (fst (snd ad))))
           (sch_atts S)).

End MapId.

Arguments map_id_att_image {V Ty En Sym Fk Att Obj} _ _ _.
Arguments map_id {V Ty En Sym Fk Att Obj} _ _.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_map_id.v). Statements only.           *)
(* ------------------------------------------------------------------ *)

(* Reading the identity: an entity of S goes to itself; anything else
   has no image.  CQL: ens.get(e) on Util.id(s.ens). *)
Definition map_id_en_img : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (En_eq_dec : forall x y : En, {x = y} + {x <> y})
         (v : V) (S : schema V Ty En Sym Fk Att Obj) (e : En),
    map_en_img En_eq_dec (map_id v S) e =
      if mem_dec En_eq_dec e (sch_ens S) then Some e else None.

(* Reading the identity: a foreign key k of S, whose (first) entry in S
   is (k, (src, tgt)), goes to (src, [k]); a key S does not declare has
   no image.  CQL: fks.get(k). *)
Definition map_id_fk_img : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
         (v : V) (S : schema V Ty En Sym Fk Att Obj) (k : Fk),
    map_fk_img Fk_eq_dec (map_id v S) k =
      option_map (fun d : En * En => (fst d, [k]))
        (assoc_lookup Fk_eq_dec k (sch_fks S)).

(* Reading the identity: an attribute a of S, whose (first) entry in S
   is (a, (en, ty)), goes to (v, en, a(v)); an attribute S does not
   declare has no image.  CQL: atts.get(a). *)
Definition map_id_att_img : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (v : V) (S : schema V Ty En Sym Fk Att Obj) (a : Att),
    map_att_img Att_eq_dec (map_id v S) a =
      option_map (fun d : En * Ty => map_id_att_image v a (fst d))
        (assoc_lookup Att_eq_dec a (sch_atts S)).

(* The law. Translating a term t along the identity mapping on S gives
   t back, whenever every foreign key and every attribute occurring in
   t is declared in S. The term may hold variables, function symbols,
   generators, labelled nulls and external values of any types; it
   need not be well sorted. Holds for every choice of v. *)
Definition map_id_trans_term : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (v : V) (S : schema V Ty En Sym Fk Att Obj)
         (t : term V Ty Sym Fk Att Gen Sk Obj),
    (forall k, In k (term_fks t) -> has_key (sch_fks S) k) ->
    (forall a, In a (term_atts t) -> has_key (sch_atts S) a) ->
    map_trans_term (Gen := Gen) (Sk := Sk)
      V_eq_dec Fk_eq_dec Att_eq_dec (map_id v S) t = tr_ok t.

(* The other side of the border: when some foreign key or attribute
   occurring in t is not declared in S, translating t along the
   identity gives an error, not a term. *)
Definition map_id_trans_term_undeclared : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (v : V) (S : schema V Ty En Sym Fk Att Obj)
         (t : term V Ty Sym Fk Att Gen Sk Obj),
    ((exists k, In k (term_fks t) /\ no_key (sch_fks S) k) \/
     (exists a, In a (term_atts t) /\ no_key (sch_atts S) a)) ->
    exists e,
      map_trans_term (Gen := Gen) (Sk := Sk)
        V_eq_dec Fk_eq_dec Att_eq_dec (map_id v S) t = tr_err e.
