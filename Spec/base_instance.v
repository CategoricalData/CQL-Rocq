(* Piece base-instance: the data of an instance given as a presentation
   (CQL: a literal instance) over a schema.
   An instance presentation is a schema, its generators (each with an
   entity), its labelled nulls (each with a type), and its ground
   equations (each two terms, with no context).
   This file is the data only. Checking a presentation (declared entities
   and types, both sides of one sort, one name given two sorts,...) is
   another piece; so are imports, options, interpret_as_algebra, and the
   instances CQL computes (sigma, delta,...).
   Sources: paper Def. `def:instance_presentation`,
   `def:presented_algebra`, `def:context`; Lean `AlgPresentation`,
   `SchemaPres.instSem`; CQL `InstExpRaw` (parser, fields, `eval0`),
   `LiteralInstance`, `Instance`, `Collage`, `InstExpEmpty`.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_schema.

Section BaseInstance.

  (* What an instance presentation is built from. Any nine types.
       V    names of variables                  (CQL: String)
       Ty   types of the typeside                (CQL: Ty)
       En   entities                             (CQL: En)
       Sym  function symbols of the typeside     (CQL: Sym)
       Fk   foreign keys                         (CQL: Fk)
       Att  attributes                           (CQL: Att)
       Gen  generators                           (CQL: Gen)
       Sk   labelled nulls                       (CQL: Sk)
       Obj  external values. LEFT OPEN, as in base_term.v,
            base_typeside.v and base_schema.v. *)
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  (* ---------------------------------------------------------------- *)
  (* Terms of an instance.                                             *)
  (* ---------------------------------------------------------------- *)

  (* An instance term: a term of base_term.v, with all seven ways of
     building one. CQL: Term<Ty, En, Sym, Fk, Att, Gen, Sk>.
     The equations of a literal instance are ground (CQL reads them in
     the empty context), so a term written with a variable is one the
     check refuses; it is not excluded by the type. *)
  Definition inst_term : Type :=
    term V Ty Sym Fk Att Gen Sk Obj.

  (* ---------------------------------------------------------------- *)
  (* The data.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* One equation  lhs = rhs, with no context.
     CQL: Pair<Term, Term>, fields first and second (the set eqs0 of
     InstExpRaw.eval0, the field eqs of LiteralInstance). As in CQL there
     is no sort field; the common sort of the two sides is computed by
     the check. *)
  Record inst_eq : Type := Build_inst_eq {
    ieq_lhs : inst_term;
    ieq_rhs : inst_term
  }.

  (* An instance presentation.
       inst_sch   the schema it is over.            CQL: schema
       inst_gens  generator |-> entity.             CQL: gens
       inst_sks   labelled null |-> type.           CQL: sks
       inst_eqs   the equations.                    CQL: eqs
     inst_gens and inst_sks have the shape of td_gens and td_sks in
     base_term_type.v, and are read the same way (maps_to: the first
     entry of a key counts). *)
  Record inst_pres : Type := Build_inst_pres {
    inst_sch  : schema V Ty En Sym Fk Att Obj;
    inst_gens : list (Gen * En);
    inst_sks  : list (Sk * Ty);
    inst_eqs  : list inst_eq
  }.

  (* The presentation with no generators, no labelled nulls and no
     equations, over the schema S.
     CQL: the instance expression `empty: S` ("The instance with no
     generators or nulls."). *)
  Definition inst_empty (S : schema V Ty En Sym Fk Att Obj) : inst_pres :=
    Build_inst_pres S [] [] [].

End BaseInstance.

Arguments inst_term V Ty Sym Fk Att Gen Sk Obj : clear implicits.
Arguments inst_eq V Ty Sym Fk Att Gen Sk Obj : clear implicits.
Arguments Build_inst_eq {V Ty Sym Fk Att Gen Sk Obj} _ _.
Arguments ieq_lhs {V Ty Sym Fk Att Gen Sk Obj} _.
Arguments ieq_rhs {V Ty Sym Fk Att Gen Sk Obj} _.
Arguments inst_pres V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments Build_inst_pres {V Ty En Sym Fk Att Gen Sk Obj} _ _ _ _.
Arguments inst_sch {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments inst_gens {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments inst_sks {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments inst_eqs {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments inst_empty {V Ty En Sym Fk Att Gen Sk Obj} _.
