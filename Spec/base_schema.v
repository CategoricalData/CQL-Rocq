(* Piece base-schema: the data of a schema over a typeside.
   A schema is a typeside, its entities, its foreign keys (each with a
   source entity and a target entity), its attributes (each with a
   source entity and a target type), and its equations (each in one
   variable whose sort is an entity, and two terms).
   This file is the data only. Checking a schema (declared entities and
   types, both sides of one sort,...) is another piece; so are the
   decider and the collage.
   Sources: paper Def. `def:schema_presentation`,
   `def:profunctor_presentation`, `def:category_presentation`; Lean
   `SchemaPres`, `ProfSig`, `ProfPresentation`; CQL `Schema.java` fields,
   constructor and `conv`, `SchExpRaw.eval0`, `Term`, `Fk`, `Att`.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_typeside.

Section BaseSchema.

  (* What a schema is built from. Any seven types.
       V    names of variables                  (CQL: String)
       Ty   types of the typeside                (CQL: Ty)
       En   entities                             (CQL: En)
       Sym  function symbols of the typeside     (CQL: Sym)
       Fk   foreign keys                         (CQL: Fk)
       Att  attributes                           (CQL: Att)
       Obj  external values. LEFT OPEN, as in base_term.v and
            base_typeside.v. *)
  Variables V Ty En Sym Fk Att Obj : Type.

  (* ---------------------------------------------------------------- *)
  (* Terms of a schema.                                                *)
  (* ---------------------------------------------------------------- *)

  (* A schema term: a term of base_term.v with no generators and no
     labelled nulls.
     CQL: Term<Ty, En, Sym, Fk, Att, Void, Void>; Void is Empty_set, a
     type with no values. *)
  Definition sch_term : Type :=
    term V Ty Sym Fk Att Empty_set Empty_set Obj.

  (* ---------------------------------------------------------------- *)
  (* The data.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* One equation  forall (x: en). lhs = rhs.
     CQL: Triple<Pair<String, En>, Term, Term>: first.first is the
     variable, first.second its entity, second and third the two sides.
     Path equations and observation equations are both of this form. As
     in CQL there is no sort field; the common sort of the two sides is
     computed by the check. *)
  Record sch_eq : Type := Build_sch_eq {
    sch_eq_var : V;
    sch_eq_en  : En;
    sch_eq_lhs : sch_term;
    sch_eq_rhs : sch_term
  }.

  (* A schema.
       sch_ts    the typeside it is over.           CQL: typeSide
       sch_ens   the entities.                      CQL: ens
       sch_fks   foreign key |-> (source entity, target entity).
                                                    CQL: fks
       sch_atts  attribute |-> (source entity, target type).
                                                    CQL: atts
       sch_eqs   the equations.                     CQL: eqs
     sch_fks and sch_atts have the shape of td_fks and td_atts in
     base_term_type.v, and are read the same way (maps_to: the first
     entry of a key counts). *)
  Record schema : Type := Build_schema {
    sch_ts   : typeside V Ty Sym Obj;
    sch_ens  : list En;
    sch_fks  : list (Fk * (En * En));
    sch_atts : list (Att * (En * Ty));
    sch_eqs  : list sch_eq
  }.

End BaseSchema.

Arguments sch_term V Ty Sym Fk Att Obj : clear implicits.
Arguments sch_eq V Ty En Sym Fk Att Obj : clear implicits.
Arguments Build_sch_eq {V Ty En Sym Fk Att Obj} _ _ _ _.
Arguments sch_eq_var {V Ty En Sym Fk Att Obj} _.
Arguments sch_eq_en {V Ty En Sym Fk Att Obj} _.
Arguments sch_eq_lhs {V Ty En Sym Fk Att Obj} _.
Arguments sch_eq_rhs {V Ty En Sym Fk Att Obj} _.
Arguments schema V Ty En Sym Fk Att Obj : clear implicits.
Arguments Build_schema {V Ty En Sym Fk Att Obj} _ _ _ _ _.
Arguments sch_ts {V Ty En Sym Fk Att Obj} _.
Arguments sch_ens {V Ty En Sym Fk Att Obj} _.
Arguments sch_fks {V Ty En Sym Fk Att Obj} _.
Arguments sch_atts {V Ty En Sym Fk Att Obj} _.
Arguments sch_eqs {V Ty En Sym Fk Att Obj} _.
