(* Piece base-mapping: the data of a mapping between two schemas.
   A mapping from a source schema to a target schema over the same
   types and function symbols gives
     - for each source entity, a target entity;
     - for each source foreign key, a target entity (where the path
       starts) and a path: a list of target foreign keys, possibly empty;
     - for each source attribute, a variable, that variable's target
       entity, and a term over the target schema in that one variable.
   This file is the data only. Checking that the data has the right
   shape, checking that the source equations are respected,
   translating terms along a mapping, the identity mapping and
   composition are other pieces.
   Sources: paper Def. `sch_mapping`, Remark `collagefunctor`; Lean
   `SchemaMapping`; CQL `Mapping.java` fields and constructor,
   `MapExpRaw.java`, the `mapExpRaw` grammar.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_typeside
  Spec.base_term_type Spec.base_schema.

(* ------------------------------------------------------------------ *)
(* The image of one attribute.                                         *)
(* ------------------------------------------------------------------ *)

Section AttImage.

  (* V, Ty, Sym, Obj as in base_schema.v; En2, Fk2, Att2 are the
     entities, foreign keys and attributes of the target schema. *)
  Variables V Ty En2 Sym Fk2 Att2 Obj : Type.

  (* lambda x: en. t
     CQL: Triple<String, En2, Term<Ty, En2, Sym, Fk2, Att2, Void, Void>>:
     first the variable, second its entity in the target, third the
     term over the target schema. *)
  Record att_image : Type := Build_att_image {
    ai_var  : V;
    ai_en   : En2;
    ai_term : sch_term V Ty Sym Fk2 Att2 Obj
  }.

End AttImage.

Arguments att_image V Ty En2 Sym Fk2 Att2 Obj : clear implicits.
Arguments Build_att_image {V Ty En2 Sym Fk2 Att2 Obj} _ _ _.
Arguments ai_var {V Ty En2 Sym Fk2 Att2 Obj} _.
Arguments ai_en {V Ty En2 Sym Fk2 Att2 Obj} _.
Arguments ai_term {V Ty En2 Sym Fk2 Att2 Obj} _.

(* ------------------------------------------------------------------ *)
(* The mapping.                                                        *)
(* ------------------------------------------------------------------ *)

Section BaseMapping.

  (* What a mapping is built from. Any ten types.
       V     names of variables                  (CQL: String)
       Ty    types of the typeside, shared        (CQL: Ty)
       Sym   typeside function symbols, shared    (CQL: Sym)
       En1, Fk1, Att1   source entities, foreign keys, attributes
       En2, Fk2, Att2   target entities, foreign keys, attributes
       Obj   external values. LEFT OPEN, as in base_term.v. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.

  (* A mapping.
       map_src   the source schema.                         CQL: src
       map_dst   the target schema.                         CQL: dst
       map_ens   source entity |-> target entity.           CQL: ens
       map_fks   source foreign key |-> (target entity where the path
                 starts, the path as a list of target foreign keys,
                 applied first to last).                    CQL: fks
       map_atts  source attribute |-> its image.            CQL: atts
     Each of map_ens, map_fks, map_atts is a list of (key, value) read
     with maps_to of base_term_type.v: the first entry of a key counts. *)
  Record mapping : Type := Build_mapping {
    map_src  : schema V Ty En1 Sym Fk1 Att1 Obj;
    map_dst  : schema V Ty En2 Sym Fk2 Att2 Obj;
    map_ens  : list (En1 * En2);
    map_fks  : list (Fk1 * (En2 * list Fk2));
    map_atts : list (Att1 * att_image V Ty En2 Sym Fk2 Att2 Obj)
  }.

  (* ---------------------------------------------------------------- *)
  (* Reading the images. None when the key has no entry.               *)
  (* ---------------------------------------------------------------- *)

  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.

  (* The image of a source entity.  CQL: ens.get(en1). *)
  Definition map_en_img (M : mapping) (e : En1) : option En2 :=
    assoc_lookup En1_eq_dec e (map_ens M).

  (* The image of a source foreign key.  CQL: fks.get(fk1). *)
  Definition map_fk_img (M : mapping) (k : Fk1)
    : option (En2 * list Fk2) :=
    assoc_lookup Fk1_eq_dec k (map_fks M).

  (* The image of a source attribute.  CQL: atts.get(att1). *)
  Definition map_att_img (M : mapping) (a : Att1)
    : option (att_image V Ty En2 Sym Fk2 Att2 Obj) :=
    assoc_lookup Att1_eq_dec a (map_atts M).

End BaseMapping.

Arguments mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : clear implicits.
Arguments Build_mapping {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _ _ _.
Arguments map_src {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments map_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments map_ens {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments map_fks {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments map_atts {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments map_en_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _.
Arguments map_fk_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _.
Arguments map_att_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _.
