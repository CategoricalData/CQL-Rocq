(* Piece rel-colimit-check: the colimit of instances refuses an
   ill-formed diagram, as pinned CQL does, with the program option
   static_typing as an input (ci_static_typing; CQL's default is false,
   static_typing_default).
   Input: the colimit as written (colim_input): the colimit's schema
   expression and schema, the shape graph literal (its nodes, and its
   edges as written, each with a source and a target node), the colimit
   literal's `nodes` and `edges` bindings as written, each with its
   expression, that expression's type (for an instance: its schema
   expression; for a transform: its source and target instance
   expressions) and its value (an instance presentation; a transform),
   for the schema values compared at evaluation their equations as CQL's
   `eqs` collection holds them, in its iteration order (ci_sch_eqs,
   ci_node_eqs, ci_edge_eqs), and the value of static_typing. The
   diagram passed to the colimit of rel_colimit.v is read off it
   (ci_diagram).
   What is refused, in CQL's order (reading the text, then typing, then
   evaluation):
     1. an edge name of the shape graph given two different (source,
        target) pairs (GraphExpRaw: Util.toMapSafely, "Two distinct
        bindings for...");
     2. a node name of the colimit given two different instance
        expressions, then an edge name given two different transform
        expressions (InstExpColim constructor: Util.toMapSafely, same
        message);
     3. typing: a bound node whose instance's schema expression is not
        the colimit's schema expression, both resolved (InstExpColim.type,
        CqlTyping.eq, SchExpRaw.equals; "The instance for n has schema
        X, not S as expected");
     4. the shape: an edge whose source or target is not a node of the
        shape (DMG.validate, "Not a node: x"; at typing when static_typing
        is true, at evaluation otherwise: in both cases after 3 and
        before 5 and 6);
     5. typing, only when static_typing is true, edge by edge of the
        shape: no transform (CQL: a null-pointer error on TransExp.type);
        the edge's source node has no instance (CQL: a null-pointer error,
        "reqdSrc"); the transform's source instance expression is not the
        source node's ("On e, its source is I but should be J"); the
        same for the target ("reqdDst"; "On e, its target is...");
     6. evaluation, the ColimitInstance constructor: a bound node whose
        instance's schema is not the colimit's schema (Schema.equals,
        which compares the equations with collectionEq: same size, then
        equal position by position in iteration order; the message of
        3); then, edge by edge of the shape, an edge with no transform
        (CQL: a null-pointer error on Transform.src()) or whose
        transform's source instance is not on the colimit's schema ("On
        e, it is on schema..., not S... as expected").
        The value records which equations a schema has, not the order
        CQL's collection walks them in; that order is part of the input,
        and a listing that does not hold exactly the value's equations
        is refused as an ill-formed input (cke_sch_eqs_bad,
        cke_node_eqs_bad, cke_edge_eqs_bad), not answered.
   Not refused by the check, as in CQL: a bound node that is not a node
   of the shape (it joins the colimit: colim_check_extra_node), a bound
   edge that is not an edge of the shape (its transform is not used:
   colim_check_extra_edge); and, when static_typing is false, a shape
   node with no instance and a transform whose source or target is not
   the instance of the edge's source or target node.
   After the check, colimit_checked runs the colimit of rel_colimit.v
   (presentation, divergence pre-check, saturation, type algebra) and
   then, when it finished with fewer than 16 * 1024 rows, the instance
   check of base_instance_check.v on its presentation (CQL: the
   LiteralInstance constructor calls validate(), whose first part is
   validateNoTalg: "On generator..., the entity... is not declared",
   "On labelled null..., the type... is not declared", Term.type on
   each side of each equation, "the entity for generator (v, b) is not
   defined", "... lhs sort is... but rhs sort is...").
   What this does on a sort fault in the presentation (a generator no
   bound node declares, two sides of different sorts): the decider d,
   an input, is built from the presentation before saturation, and every
   decider of this project's Spec files refuses an ill-sorted theory
   with an equation. So such an input stops in the colimit (ccr_run of
   its refusal) before any row exists, at every size, and never reaches
   the instance check. CQL refuses it in validateNoTalg under the size
   guard and accepts it at 16 * 1024 rows or more; these are the two
   places where this statement differs from CQL.
   Not here: the rest of validate() (require_consistency; piece
   base-consistency) and validateMore; the graph's imports; schema
   expressions other than literals and variables naming them; the
   checks on each node instance and each transform on their own
   (base-instance-check, base-transform-shape, base-transform-check);
   the typing and evaluation of the bound expressions themselves; the
   options (base-options-allowed; static_typing is refused on the
   colimit itself there); name resolution of variables.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_transform Spec.base_collage
  Spec.base_saturate Spec.base_diverge_guard Spec.base_transform_shape
  Spec.base_instance_check Spec.rel_colimit.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The colimit as written.                                             *)
(* ------------------------------------------------------------------ *)

(* The types:
     V Ty En Sym Fk Att Gen Sk Obj  those of base_instance.v
     N   names of the shape's nodes    (CQL: String)
     E   names of the shape's edges    (CQL: String)
     IX  instance expressions          (CQL: InstExp; compared with
                                        InstExp.equals, for a variable
                                        its name)
     TX  transform expressions         (CQL: TransExp; TransExp.equals)
     TE IM OK OV NM RT  the parts of a schema expression as written
                        (sch_xp of base_transform_shape.v)
   The fields:
     ci_sch_xp       the colimit's schema expression, resolved to the
                     literal it names (CQL: schema, a SchExp, as
                     CqlTyping.eq resolves it)
     ci_sch          the colimit's schema (CQL: schema.eval)
     ci_shape_nodes  the nodes of the shape graph literal
                     (CQL: GraphExpRaw.nodes)
     ci_shape_edges  the edges of the shape graph literal, as written:
                     name |-> (source node, target node)
                     (CQL: the list passed to GraphExpRaw)
     ci_nodes        the colimit literal's `nodes`, as written: node
                     name |-> (the instance expression, the schema
                     expression its typing gives, resolved, and the
                     instance presentation it evaluates to)
                     (CQL: the list passed to InstExpColim;
                     nodes.get(n).type(G); nodes.get(n).eval)
     ci_edges        the colimit literal's `edges`, as written: edge
                     name |-> (the transform expression, the (source,
                     target) instance expressions its typing gives, and
                     the transform it evaluates to)
                     (CQL: the list passed to InstExpColim;
                     edges.get(e).type(G); edges.get(e).eval)
     ci_sch_eqs      the equations of ci_sch as CQL's collection
                     `schema.eqs` holds them: in its iteration order,
                     with its repeats (CQL: Schema.eqs, a Collection,
                     walked by collectionEq with its iterator)
     ci_node_eqs     for each bound node n, the same for the schema of
                     n's instance (CQL: nodes.get(n).schema().eqs); the
                     first entry of n counts
     ci_edge_eqs     for each bound edge e, the same for the schema of
                     the source of e's transform
                     (CQL: edges.get(e).src().schema().eqs); the first
                     entry of e counts
     ci_static_typing  the program option static_typing, set at the top
                     of the program (CQL: getBoolean of static_typing in
                     the colimit's options; default false,
                     static_typing_default) *)
Record colim_input (V Ty En Sym Fk Att Gen Sk Obj N E IX TX
                    TE IM OK OV NM RT : Type) : Type := Build_colim_input {
  ci_sch_xp      : sch_xp TE IM OK OV NM RT;
  ci_sch         : schema V Ty En Sym Fk Att Obj;
  ci_shape_nodes : list N;
  ci_shape_edges : list (E * (N * N));
  ci_nodes       : list (N * (IX * sch_xp TE IM OK OV NM RT
                               * inst_pres V Ty En Sym Fk Att Gen Sk Obj));
  ci_edges       : list (E * (TX * (IX * IX)
                               * transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj));
  ci_sch_eqs     : list (sch_eq V Ty En Sym Fk Att Obj);
  ci_node_eqs    : list (N * list (sch_eq V Ty En Sym Fk Att Obj));
  ci_edge_eqs    : list (E * list (sch_eq V Ty En Sym Fk Att Obj));
  ci_static_typing : bool
}.

Arguments colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT
  : clear implicits.
Arguments Build_colim_input {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT}
  _ _ _ _ _ _ _ _ _ _.
Arguments ci_sch_eqs {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT} _.
Arguments ci_node_eqs {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT} _.
Arguments ci_edge_eqs {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT} _.
Arguments ci_sch_xp {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT} _.
Arguments ci_sch {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT} _.
Arguments ci_shape_nodes {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT} _.
Arguments ci_shape_edges {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT} _.
Arguments ci_nodes {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT} _.
Arguments ci_edges {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT} _.
Arguments ci_static_typing {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT} _.

(* CQL's default for static_typing (CqlOptions: `case static_typing:
   return false;`). *)
Definition static_typing_default : bool := false.

(* The bindings with only their expressions (what toMapSafely compares)
   and with only their values (what the colimit is built from). *)
Definition ci_node_xps {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type}
    (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
    : list (N * IX) :=
  map (fun p => (fst p, fst (fst (snd p)))) (ci_nodes C).

Definition ci_edge_xps {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type}
    (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
    : list (E * TX) :=
  map (fun p => (fst p, fst (fst (snd p)))) (ci_edges C).

(* The diagram of rel_colimit.v that the colimit is built from: the
   shape as written, each node with its instance, each edge with its
   transform. *)
Definition ci_diagram {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type}
    (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
    : Spec.rel_colimit.diagram V Ty En Sym Fk Att Gen Sk Obj N E :=
  Spec.rel_colimit.Build_diagram (ci_shape_nodes C) (ci_shape_edges C)
    (map (fun p => (fst p, snd (snd p))) (ci_nodes C))
    (map (fun p => (fst p, snd (snd p))) (ci_edges C)).

(* ------------------------------------------------------------------ *)
(* Schema.equals, with the equations in CQL's order.                   *)
(* ------------------------------------------------------------------ *)

(* L lists exactly the equations of the schema value S, as sets (order
   and repeats left free: the value does not record them). *)
Definition eqs_listed {V Ty En Sym Fk Att Obj : Type}
    (L : list (sch_eq V Ty En Sym Fk Att Obj))
    (S : schema V Ty En Sym Fk Att Obj) : Prop :=
  Spec.base_transform_shape.same_elems L (sch_eqs S).

(* CQL Schema.equals on S1 and S2, whose eqs collections walk as L1 and
   L2: ens, fks, atts and typeSide as sch_same compares them, and
   collectionEq(eqs, other.eqs): the same size, then equal position by
   position, i.e. L1 = L2. (this == obj answers true only where these
   all hold.) sch_same also compares the equations as sets; when L1
   and L2 list the equations of S1 and S2 (eqs_listed), L1 = L2 implies
   that. *)
Definition cc_sch_equal {V Ty En Sym Fk Att Obj : Type}
    (S1 : schema V Ty En Sym Fk Att Obj) (L1 : list (sch_eq V Ty En Sym Fk Att Obj))
    (S2 : schema V Ty En Sym Fk Att Obj) (L2 : list (sch_eq V Ty En Sym Fk Att Obj))
    : Prop :=
  Spec.base_transform_shape.sch_same S1 S2 /\ L1 = L2.

(* ------------------------------------------------------------------ *)
(* Well formed, stated without computing anything.                     *)
(* ------------------------------------------------------------------ *)

(* The colimit as written is well formed when
   (1) no edge of the shape is given two different (source, target);
   (2) no node of the colimit is given two different instance
       expressions;
   (3) no edge of the colimit is given two different transform
       expressions;
   (4) each bound node's instance has, as its schema expression, the
       colimit's schema expression (the first binding of the node
       counts);
   (5) every edge of the shape goes from a node of the shape to a node
       of the shape;
   (6) when static_typing is true: every edge of the shape has a
       transform, its source node and its target node have instances,
       and the (source, target) instance expressions of the transform's
       type are those of the edge's source node and target node (the
       first bindings count);
   (7) each bound node's instance is on the colimit's schema
       (Schema.equals, with the equations in CQL's order); the listings
       of the equations given for it and for the colimit's schema hold
       exactly those schemas' equations;
   (8) every edge of the shape has a transform, whose source instance is
       on the colimit's schema (likewise). *)
Definition colim_wf {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type}
    (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
    : Prop :=
  keys_agree (ci_shape_edges C)
  /\ keys_agree (ci_node_xps C)
  /\ keys_agree (ci_edge_xps C)
  /\ (forall n ix X I, maps_to (ci_nodes C) n (ix, X, I) ->
        Spec.base_transform_shape.sch_xp_same X (ci_sch_xp C))
  /\ (forall e a b, In (e, (a, b)) (ci_shape_edges C) ->
        In a (ci_shape_nodes C) /\ In b (ci_shape_nodes C))
  /\ (ci_static_typing C = true ->
      forall e a b, In (e, (a, b)) (ci_shape_edges C) ->
        exists tx gs gd h, maps_to (ci_edges C) e (tx, (gs, gd), h)
          /\ (exists X I, maps_to (ci_nodes C) a (gs, X, I))
          /\ (exists X I, maps_to (ci_nodes C) b (gd, X, I)))
  /\ ((exists n ab, maps_to (ci_nodes C) n ab)
      \/ (exists e ab, In (e, ab) (ci_shape_edges C)) ->
      eqs_listed (ci_sch_eqs C) (ci_sch C))
  /\ (forall n ix X I, maps_to (ci_nodes C) n (ix, X, I) ->
        exists L, maps_to (ci_node_eqs C) n L
          /\ eqs_listed L (inst_sch I)
          /\ cc_sch_equal (inst_sch I) L (ci_sch C) (ci_sch_eqs C))
  /\ (forall e ab, In (e, ab) (ci_shape_edges C) ->
        exists tx st h L, maps_to (ci_edges C) e (tx, st, h)
          /\ maps_to (ci_edge_eqs C) e L
          /\ eqs_listed L (inst_sch (tf_src h))
          /\ cc_sch_equal (inst_sch (tf_src h)) L (ci_sch C) (ci_sch_eqs C)).

(* ------------------------------------------------------------------ *)
(* Reasons for refusing, in CQL's order.                               *)
(* ------------------------------------------------------------------ *)

Inductive colim_check_error (N E IX TX : Type) : Type :=
| cke_edge_two_ends (e : E) (first other : N * N)
    (* the shape's edge e is given the ends `first` and later the
       different `other` (CQL: "Two distinct bindings for e:...") *)
| cke_node_two_insts (n : N) (first other : IX)
    (* the colimit's node n is bound to `first` and later to the
       different `other` (CQL: "Two distinct bindings for n:...") *)
| cke_edge_two_trans (e : E) (first other : TX)
    (* the colimit's edge e is bound to `first` and later to the
       different `other` (CQL: "Two distinct bindings for e:...") *)
| cke_node_sch_xp (n : N)
    (* at typing, n's instance has another schema expression (CQL: "The
       instance for n has schema X, not S as expected") *)
| cke_not_a_node (x : N)
    (* x is an end of an edge of the shape and not a node of it (CQL:
       "Not a node: x") *)
| cke_edge_src_no_inst (e : E)
    (* static typing: the source node of the shape's edge e has no
       instance (CQL: a null-pointer error, "reqdSrc" is null) *)
| cke_edge_src_xp (e : E) (given reqd : IX)
    (* static typing: e's transform has the source instance expression
       `given`, not `reqd`, that of e's source node (CQL: "On e, its
       source is given but should be reqd") *)
| cke_edge_dst_no_inst (e : E)
    (* static typing: the target node of e has no instance (CQL: a
       null-pointer error, "reqdDst" is null) *)
| cke_edge_dst_xp (e : E) (given reqd : IX)
    (* static typing: e's transform has the target instance expression
       `given`, not `reqd` (CQL: "On e, its target is given but should
       be reqd") *)
| cke_node_eqs_bad (n : N)
    (* ill-formed input, not a CQL refusal: no listing of the equations
       of n's instance's schema is given, or the first one given does
       not hold exactly that schema's equations *)
| cke_sch_eqs_bad
    (* ill-formed input, not a CQL refusal: the listing of the colimit
       schema's equations does not hold exactly its equations (reported
       only when a schema is compared with it) *)
| cke_node_sch (n : N)
    (* at evaluation, n's instance is on another schema (CQL: "The
       instance for n has schema X, not S as expected") *)
| cke_no_transform (e : E)
    (* the shape's edge e has no transform (CQL: a null-pointer error, on
       TransExp.type at typing when static_typing is true, on
       Transform.src() at evaluation otherwise) *)
| cke_edge_eqs_bad (e : E)
    (* ill-formed input, not a CQL refusal: no listing of the equations
       of the schema of e's transform's source is given, or the first
       one given does not hold exactly that schema's equations *)
| cke_edge_sch (e : E).
    (* the source of e's transform is on another schema (CQL: "On e, it
       is on schema..., not S... as expected") *)

Arguments cke_edge_two_ends {N E IX TX} e first other.
Arguments cke_node_two_insts {N E IX TX} n first other.
Arguments cke_edge_two_trans {N E IX TX} e first other.
Arguments cke_node_sch_xp {N E IX TX} n.
Arguments cke_not_a_node {N E IX TX} x.
Arguments cke_edge_src_no_inst {N E IX TX} e.
Arguments cke_edge_src_xp {N E IX TX} e given reqd.
Arguments cke_edge_dst_no_inst {N E IX TX} e.
Arguments cke_edge_dst_xp {N E IX TX} e given reqd.
Arguments cke_node_eqs_bad {N E IX TX} n.
Arguments cke_sch_eqs_bad {N E IX TX}.
Arguments cke_node_sch {N E IX TX} n.
Arguments cke_no_transform {N E IX TX} e.
Arguments cke_edge_eqs_bad {N E IX TX} e.
Arguments cke_edge_sch {N E IX TX} e.

Inductive colim_check_result (N E IX TX : Type) : Type :=
| colim_check_ok
| colim_check_bad (err : colim_check_error N E IX TX).

Arguments colim_check_ok {N E IX TX}.
Arguments colim_check_bad {N E IX TX} err.

(* When a complaint is true of the colimit as written. *)
Definition colim_check_error_holds
    {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type}
    (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
    (err : colim_check_error N E IX TX) : Prop :=
  match err with
  | cke_edge_two_ends e p1 p2 =>
      In (e, p1) (ci_shape_edges C) /\ In (e, p2) (ci_shape_edges C) /\ p1 <> p2
  | cke_node_two_insts n x1 x2 =>
      In (n, x1) (ci_node_xps C) /\ In (n, x2) (ci_node_xps C) /\ x1 <> x2
  | cke_edge_two_trans e x1 x2 =>
      In (e, x1) (ci_edge_xps C) /\ In (e, x2) (ci_edge_xps C) /\ x1 <> x2
  | cke_node_sch_xp n =>
      exists ix X I, maps_to (ci_nodes C) n (ix, X, I)
        /\ ~ Spec.base_transform_shape.sch_xp_same X (ci_sch_xp C)
  | cke_not_a_node x =>
      (exists e b, In (e, (x, b)) (ci_shape_edges C)
                   \/ In (e, (b, x)) (ci_shape_edges C))
      /\ ~ In x (ci_shape_nodes C)
  | cke_edge_src_no_inst e =>
      ci_static_typing C = true
      /\ (exists a b, In (e, (a, b)) (ci_shape_edges C)
                     /\ no_key (ci_nodes C) a)
  | cke_edge_src_xp e gs rs =>
      ci_static_typing C = true
      /\ (exists a b tx gd h X I,
            In (e, (a, b)) (ci_shape_edges C)
            /\ maps_to (ci_edges C) e (tx, (gs, gd), h)
            /\ maps_to (ci_nodes C) a (rs, X, I))
      /\ gs <> rs
  | cke_edge_dst_no_inst e =>
      ci_static_typing C = true
      /\ (exists a b, In (e, (a, b)) (ci_shape_edges C)
                     /\ no_key (ci_nodes C) b)
  | cke_edge_dst_xp e gd rd =>
      ci_static_typing C = true
      /\ (exists a b tx gs h X I,
            In (e, (a, b)) (ci_shape_edges C)
            /\ maps_to (ci_edges C) e (tx, (gs, gd), h)
            /\ maps_to (ci_nodes C) b (rd, X, I))
      /\ gd <> rd
  | cke_node_eqs_bad n =>
      exists ix X I, maps_to (ci_nodes C) n (ix, X, I)
        /\ ~ (exists L, maps_to (ci_node_eqs C) n L /\ eqs_listed L (inst_sch I))
  | cke_sch_eqs_bad =>
      ((exists n v, maps_to (ci_nodes C) n v)
       \/ (exists e ab, In (e, ab) (ci_shape_edges C)))
      /\ ~ eqs_listed (ci_sch_eqs C) (ci_sch C)
  | cke_node_sch n =>
      exists ix X I L, maps_to (ci_nodes C) n (ix, X, I)
        /\ maps_to (ci_node_eqs C) n L
        /\ ~ cc_sch_equal (inst_sch I) L (ci_sch C) (ci_sch_eqs C)
  | cke_no_transform e =>
      has_key (ci_shape_edges C) e /\ no_key (ci_edges C) e
  | cke_edge_eqs_bad e =>
      has_key (ci_shape_edges C) e
      /\ exists tx st h, maps_to (ci_edges C) e (tx, st, h)
         /\ ~ (exists L, maps_to (ci_edge_eqs C) e L
                         /\ eqs_listed L (inst_sch (tf_src h)))
  | cke_edge_sch e =>
      has_key (ci_shape_edges C) e
      /\ exists tx st h L, maps_to (ci_edges C) e (tx, st, h)
         /\ maps_to (ci_edge_eqs C) e L
         /\ ~ cc_sch_equal (inst_sch (tf_src h)) L (ci_sch C) (ci_sch_eqs C)
  end.

(* ------------------------------------------------------------------ *)
(* The check. Every loop goes down a list once, so it always ends;     *)
(* there is no step limit.                                             *)
(* ------------------------------------------------------------------ *)

(* Step 1 and 2, for one list: the entries in order, remembering in
   `seen` the first value given to each key. An entry repeating the
   remembered value is passed over (CQL: putSafely accepts an equal
   value); an entry with a different value is reported with the first
   value. *)
Fixpoint first_two_vals {K X : Type}
    (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (X_eq_dec : forall x y : X, {x = y} + {x <> y})
    (seen l : list (K * X)) : option (K * X * X) :=
  match l with
  | [] => None
  | (k, v) :: l' =>
      match Spec.base_term_type.assoc_lookup K_eq_dec k seen with
      | Some v0 =>
          if X_eq_dec v0 v then first_two_vals K_eq_dec X_eq_dec seen l'
          else Some (k, v0, v)
      | None => first_two_vals K_eq_dec X_eq_dec ((k, v) :: seen) l'
      end
  end.

Section ColimitCheck.

  Variables V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable N_eq_dec   : forall x y : N,   {x = y} + {x <> y}.
  Variable E_eq_dec   : forall x y : E,   {x = y} + {x <> y}.
  Variable IX_eq_dec  : forall x y : IX,  {x = y} + {x <> y}.
  Variable TX_eq_dec  : forall x y : TX,  {x = y} + {x <> y}.
  Variable TE_eq_dec  : forall x y : TE,  {x = y} + {x <> y}.
  Variable IM_eq_dec  : forall x y : IM,  {x = y} + {x <> y}.
  Variable OK_eq_dec  : forall x y : OK,  {x = y} + {x <> y}.
  Variable OV_eq_dec  : forall x y : OV,  {x = y} + {x <> y}.
  Variable NM_eq_dec  : forall x y : NM,  {x = y} + {x <> y}.
  Variable RT_eq_dec  : forall x y : RT,  {x = y} + {x <> y}.

  Local Abbreviation CI :=
    (colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT).
  Local Abbreviation SXP := (sch_xp TE IM OK OV NM RT).
  Local Abbreviation pres := (inst_pres V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation tfm := (transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj).
  Local Abbreviation err := (colim_check_error N E IX TX).

  Definition nn_eq_dec (x y : N * N) : {x = y} + {x <> y} :=
    colim_pair_eq_dec N_eq_dec N_eq_dec x y.

  (* CQL: CqlTyping.eq on two resolved schema literals. *)
  Definition cc_xp_same (x1 x2 : SXP) : bool :=
    Spec.base_transform_shape.sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec
      OV_eq_dec NM_eq_dec RT_eq_dec x1 x2.

  Local Abbreviation SEQ := (sch_eq V Ty En Sym Fk Att Obj).

  (* sch_same, computed (Spec.base_transform_shape.sch_sameb). *)
  Definition cc_sch_same (S1 S2 : schema V Ty En Sym Fk Att Obj) : bool :=
    Spec.base_transform_shape.sch_sameb V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec S1 S2.

  (* eqs_listed, computed. *)
  Definition cc_eqs_listed (L : list SEQ) (S : schema V Ty En Sym Fk Att Obj)
      : bool :=
    Spec.base_transform_shape.sch_eqs_sameb V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec L (sch_eqs S).

  (* CQL: Schema.equals (cc_sch_equal), computed: sch_sameb, then the
     two listings compared position by position. *)
  Definition cc_sch_equalb (S1 : schema V Ty En Sym Fk Att Obj) (L1 : list SEQ)
      (S2 : schema V Ty En Sym Fk Att Obj) (L2 : list SEQ) : bool :=
    cc_sch_same S1 S2
    && Spec.base_transform_shape.list_eqb
         (Spec.base_transform_shape.sch_eq_eqb V_eq_dec Ty_eq_dec En_eq_dec
            Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec)
         L1 L2.

  (* Step 3: the bound nodes, each once, in the order of their first
     binding (CQL: nodes.keySet() of a LinkedHashMap). *)
  Fixpoint first_node_bad_xp (XS : SXP) (l : list (N * (IX * SXP * pres)))
      : option err :=
    match l with
    | [] => None
    | (n, (_, X, _)) :: l' =>
        if cc_xp_same X XS then first_node_bad_xp XS l'
        else Some (cke_node_sch_xp n)
    end.

  (* Step 4: the shape's edges, each once; the source, then the target. *)
  Fixpoint first_not_a_node (ns : list N) (l : list (E * (N * N)))
      : option err :=
    match l with
    | [] => None
    | (_, (a, b)) :: l' =>
        if mem_dec N_eq_dec a ns then
          if mem_dec N_eq_dec b ns then first_not_a_node ns l'
          else Some (cke_not_a_node b)
        else Some (cke_not_a_node a)
    end.

  (* Step 5, only when static_typing is true: the shape's edges, each
     once, in order (CQL: g.edges.keySet()). For each: its transform
     (the first binding of its name) and the type of that transform;
     the source node's instance expression, compared with the type's
     source; then the target's likewise (CQL: InstExpColim.type). *)
  Fixpoint first_edge_bad_typing (nd : list (N * (IX * SXP * pres)))
      (tr : list (E * (TX * (IX * IX) * tfm))) (l : list (E * (N * N)))
      : option err :=
    match l with
    | [] => None
    | (e, (a, b)) :: l' =>
        match Spec.base_saturate.key_lookup E_eq_dec e tr with
        | None => Some (cke_no_transform e)
        | Some (_, (gs, gd), _) =>
            match Spec.base_saturate.key_lookup N_eq_dec a nd with
            | None => Some (cke_edge_src_no_inst e)
            | Some (rs, _, _) =>
                if IX_eq_dec rs gs then
                  match Spec.base_saturate.key_lookup N_eq_dec b nd with
                  | None => Some (cke_edge_dst_no_inst e)
                  | Some (rd, _, _) =>
                      if IX_eq_dec rd gd then first_edge_bad_typing nd tr l'
                      else Some (cke_edge_dst_xp e gd rd)
                  end
                else Some (cke_edge_src_xp e gs rs)
            end
        end
    end.

  (* Step 6, nodes: the bound nodes, each once, in order. For each, the
     listing of its schema's equations (the first entry of n in ne),
     then that of the colimit's schema (LS), are checked to hold those
     schemas' equations; then the schemas are compared. *)
  Fixpoint first_node_bad_sch (S : schema V Ty En Sym Fk Att Obj)
      (LS : list SEQ) (ne : list (N * list SEQ))
      (l : list (N * (IX * SXP * pres))) : option err :=
    match l with
    | [] => None
    | (n, (_, _, P)) :: l' =>
        match Spec.base_saturate.key_lookup N_eq_dec n ne with
        | None => Some (cke_node_eqs_bad n)
        | Some L =>
            if cc_eqs_listed L (inst_sch P) then
              if cc_eqs_listed LS S then
                if cc_sch_equalb (inst_sch P) L S LS
                then first_node_bad_sch S LS ne l'
                else Some (cke_node_sch n)
              else Some cke_sch_eqs_bad
            else Some (cke_node_eqs_bad n)
        end
    end.

  (* Step 6, edges: the shape's edges, each once, in order (CQL:
     shape.edges.keySet()); the edge's transform is the first binding of
     its name. Then the listings, as for nodes (the first entry of e in
     ee), and the comparison. *)
  Fixpoint first_edge_bad (S : schema V Ty En Sym Fk Att Obj)
      (LS : list SEQ) (ee : list (E * list SEQ))
      (tr : list (E * (TX * (IX * IX) * tfm))) (l : list (E * (N * N)))
      : option err :=
    match l with
    | [] => None
    | (e, _) :: l' =>
        match Spec.base_saturate.key_lookup E_eq_dec e tr with
        | None => Some (cke_no_transform e)
        | Some (_, _, h) =>
            match Spec.base_saturate.key_lookup E_eq_dec e ee with
            | None => Some (cke_edge_eqs_bad e)
            | Some L =>
                if cc_eqs_listed L (inst_sch (tf_src h)) then
                  if cc_eqs_listed LS S then
                    if cc_sch_equalb (inst_sch (tf_src h)) L S LS
                    then first_edge_bad S LS ee tr l'
                    else Some (cke_edge_sch e)
                  else Some cke_sch_eqs_bad
                else Some (cke_edge_eqs_bad e)
            end
        end
    end.

  (* The check: steps 1 to 6 (step 5 only when static_typing is true).
     The first complaint is returned. *)
  Definition colim_check (C : CI) : colim_check_result N E IX TX :=
    match first_two_vals E_eq_dec nn_eq_dec [] (ci_shape_edges C) with
    | Some (e, p1, p2) => colim_check_bad (cke_edge_two_ends e p1 p2)
    | None =>
    match first_two_vals N_eq_dec IX_eq_dec [] (ci_node_xps C) with
    | Some (n, x1, x2) => colim_check_bad (cke_node_two_insts n x1 x2)
    | None =>
    match first_two_vals E_eq_dec TX_eq_dec [] (ci_edge_xps C) with
    | Some (e, x1, x2) => colim_check_bad (cke_edge_two_trans e x1 x2)
    | None =>
    match first_node_bad_xp (ci_sch_xp C)
            (Spec.base_saturate.first_keys N_eq_dec (ci_nodes C)) with
    | Some x => colim_check_bad x
    | None =>
    match first_not_a_node (ci_shape_nodes C)
            (Spec.base_saturate.first_keys E_eq_dec (ci_shape_edges C)) with
    | Some x => colim_check_bad x
    | None =>
    match (if ci_static_typing C then
             first_edge_bad_typing (ci_nodes C) (ci_edges C)
               (Spec.base_saturate.first_keys E_eq_dec (ci_shape_edges C))
           else None) with
    | Some x => colim_check_bad x
    | None =>
    match first_node_bad_sch (ci_sch C) (ci_sch_eqs C) (ci_node_eqs C)
            (Spec.base_saturate.first_keys N_eq_dec (ci_nodes C)) with
    | Some x => colim_check_bad x
    | None =>
    match first_edge_bad (ci_sch C) (ci_sch_eqs C) (ci_edge_eqs C) (ci_edges C)
            (Spec.base_saturate.first_keys E_eq_dec (ci_shape_edges C)) with
    | Some x => colim_check_bad x
    | None => colim_check_ok
    end end end end end end end end.

End ColimitCheck.

Arguments nn_eq_dec {N} N_eq_dec x y.
Arguments cc_xp_same {TE IM OK OV NM RT}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec x1 x2.
Arguments cc_sch_same {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec S1 S2.
Arguments first_node_bad_xp {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XS l.
Arguments first_not_a_node {N E IX TX} N_eq_dec ns l.
Arguments cc_eqs_listed {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec L S.
Arguments cc_sch_equalb {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  S1 L1 S2 L2.
Arguments first_node_bad_sch {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  N_eq_dec S LS ne l.
Arguments first_edge_bad_typing {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT}
  N_eq_dec E_eq_dec IX_eq_dec nd tr l.
Arguments first_edge_bad {V Ty En Sym Fk Att Gen Sk Obj N E IX TX}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  E_eq_dec S LS ee tr l.
Arguments colim_check {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C.

(* ------------------------------------------------------------------ *)
(* The colimit with its checks.                                        *)
(* ------------------------------------------------------------------ *)

(* CQL's size guard on the instance check of a finished instance
   (LiteralInstance constructor: `if (size() < 16 * 1024)`). *)
Definition colim_check_size_limit : nat := 16 * 1024.

(* CQL: Instance.size() = algebra().size(), the sum of size(en) over the
   schema's entities, size(en) being the number of rows of en. CQL's
   entities are a set; here each entity of the list is counted once
   (nodup). *)
Definition colim_size {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (S : schema V Ty En Sym Fk Att Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) : nat :=
  list_sum (map (sat_size En_eq_dec T) (nodup En_eq_dec (sch_ens S))).

(* The answer.
     ccr_refused x   the check refused, for the reason x
     ccr_pres_bad x  the colimit finished, with fewer than
                     colim_check_size_limit rows, and its presentation
                     (cl_out_pres) is not a well-formed instance
                     presentation, for the reason x of
                     base_instance_check.v (CQL: validateNoTalg). With
                     this project's deciders, a presentation with an
                     equation and a sort fault (e.g. CQL's "the entity
                     for generator (v, b) is not defined") stops earlier,
                     as ccr_run of the decider's refusal; this answer
                     comes only for faults that leave the decider built
     ccr_run r       the colimit of rel_colimit.v, with its answer r: it
                     did not finish (r is not cl_ok), or it finished and
                     the instance check accepted or was not run *)
Inductive colim_checked_result
    (V Ty En Sym Fk Att Gen Sk Obj N E IX TX Cls : Type) : Type :=
| ccr_refused (x : colim_check_error N E IX TX)
| ccr_pres_bad (x : inst_error V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj Cls)
| ccr_run (r : colim_result V Ty En Sym Fk Att Gen Sk Obj N E).

Arguments ccr_refused {V Ty En Sym Fk Att Gen Sk Obj N E IX TX Cls} x.
Arguments ccr_pres_bad {V Ty En Sym Fk Att Gen Sk Obj N E IX TX Cls} x.
Arguments ccr_run {V Ty En Sym Fk Att Gen Sk Obj N E IX TX Cls} r.

Section ColimitChecked.

  Variables V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT Cls : Type.

  (* The external types of the typeside and the test of an external
     value against its class, as in base_instance_check.v. *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable N_eq_dec   : forall x y : N,   {x = y} + {x <> y}.
  Variable E_eq_dec   : forall x y : E,   {x = y} + {x <> y}.
  Variable IX_eq_dec  : forall x y : IX,  {x = y} + {x <> y}.
  Variable TX_eq_dec  : forall x y : TX,  {x = y} + {x <> y}.
  Variable TE_eq_dec  : forall x y : TE,  {x = y} + {x <> y}.
  Variable IM_eq_dec  : forall x y : IM,  {x = y} + {x <> y}.
  Variable OK_eq_dec  : forall x y : OK,  {x = y} + {x <> y}.
  Variable OV_eq_dec  : forall x y : OV,  {x = y} + {x <> y}.
  Variable NM_eq_dec  : forall x y : NM,  {x = y} + {x <> y}.
  Variable RT_eq_dec  : forall x y : RT,  {x = y} + {x <> y}.

  (* The colimit of C: the check; then the colimit of rel_colimit.v on
     the diagram read off C, over C's schema (o, d and fuel as there);
     then, when it finished with fewer than colim_check_size_limit rows,
     the instance check on its presentation. *)
  Definition colimit_checked (o : diverge_opts)
      (d : decider V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj
                   (collage V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj))
      (fuel : nat)
      (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
      : colim_checked_result V Ty En Sym Fk Att Gen Sk Obj N E IX TX Cls :=
    match colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
            Att_eq_dec Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
            TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C with
    | colim_check_bad x => ccr_refused x
    | colim_check_ok =>
        match colimit N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec
                V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Obj_eq_dec o d fuel (ci_sch C) (ci_diagram C) with
        | cl_ok out =>
            if Nat.ltb (colim_size En_eq_dec (ci_sch C) (cl_out_tables out))
                       colim_check_size_limit then
              match inst_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
                      Sym_eq_dec Fk_eq_dec Att_eq_dec
                      (colim_pair_eq_dec N_eq_dec Gen_eq_dec)
                      (colim_pair_eq_dec N_eq_dec Sk_eq_dec)
                      (cl_out_pres out) with
              | inst_bad x => ccr_pres_bad x
              | inst_ok => ccr_run (cl_ok out)
              end
            else ccr_run (cl_ok out)
        | r => ccr_run r
        end
    end.

End ColimitChecked.

Arguments colimit_checked
  {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec
  TX_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  o d fuel C.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/rel_colimit_check.v). Statements only.     *)
(* ------------------------------------------------------------------ *)

(* The check accepts exactly the well-formed colimits. *)
Definition colim_check_correct : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (IX_eq_dec  : forall x y : IX,  {x = y} + {x <> y})
         (TX_eq_dec  : forall x y : TX,  {x = y} + {x <> y})
         (TE_eq_dec  : forall x y : TE,  {x = y} + {x <> y})
         (IM_eq_dec  : forall x y : IM,  {x = y} + {x <> y})
         (OK_eq_dec  : forall x y : OK,  {x = y} + {x <> y})
         (OV_eq_dec  : forall x y : OV,  {x = y} + {x <> y})
         (NM_eq_dec  : forall x y : NM,  {x = y} + {x <> y})
         (RT_eq_dec  : forall x y : RT,  {x = y} + {x <> y})
         (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT),
    colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C
      = colim_check_ok
    <-> colim_wf C.

(* A complaint from the check is true of the colimit as written. *)
Definition colim_check_error_true : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (IX_eq_dec  : forall x y : IX,  {x = y} + {x <> y})
         (TX_eq_dec  : forall x y : TX,  {x = y} + {x <> y})
         (TE_eq_dec  : forall x y : TE,  {x = y} + {x <> y})
         (IM_eq_dec  : forall x y : IM,  {x = y} + {x <> y})
         (OK_eq_dec  : forall x y : OK,  {x = y} + {x <> y})
         (OV_eq_dec  : forall x y : OV,  {x = y} + {x <> y})
         (NM_eq_dec  : forall x y : NM,  {x = y} + {x <> y})
         (RT_eq_dec  : forall x y : RT,  {x = y} + {x <> y})
         (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
         (err : colim_check_error N E IX TX),
    colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C
      = colim_check_bad err
    -> colim_check_error_holds C err.

(* Every complaint, when true, rules well-formedness out. *)
Definition colim_check_error_refutes_wf : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type)
         (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
         (err : colim_check_error N E IX TX),
    colim_check_error_holds C err -> ~ colim_wf C.

(* Not refused: a node bound in the colimit that is not a node of the
   shape, with an instance on the colimit's schema expression and
   schema (Schema.equals, with a listing L of its equations), is
   accepted, and joins the colimit's nodes. *)
Definition colim_check_extra_node : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (IX_eq_dec  : forall x y : IX,  {x = y} + {x <> y})
         (TX_eq_dec  : forall x y : TX,  {x = y} + {x <> y})
         (TE_eq_dec  : forall x y : TE,  {x = y} + {x <> y})
         (IM_eq_dec  : forall x y : IM,  {x = y} + {x <> y})
         (OK_eq_dec  : forall x y : OK,  {x = y} + {x <> y})
         (OV_eq_dec  : forall x y : OV,  {x = y} + {x <> y})
         (NM_eq_dec  : forall x y : NM,  {x = y} + {x <> y})
         (RT_eq_dec  : forall x y : RT,  {x = y} + {x <> y})
         (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
         (n : N) (ix : IX) (X : sch_xp TE IM OK OV NM RT)
         (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (L : list (sch_eq V Ty En Sym Fk Att Obj)),
    colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C
      = colim_check_ok ->
    ~ In n (ci_shape_nodes C) ->
    no_key (ci_nodes C) n ->
    no_key (ci_node_eqs C) n ->
    Spec.base_transform_shape.sch_xp_same X (ci_sch_xp C) ->
    eqs_listed L (inst_sch I) ->
    eqs_listed (ci_sch_eqs C) (ci_sch C) ->
    cc_sch_equal (inst_sch I) L (ci_sch C) (ci_sch_eqs C) ->
    let C' := Build_colim_input (ci_sch_xp C) (ci_sch C) (ci_shape_nodes C)
                (ci_shape_edges C) (ci_nodes C ++ [(n, (ix, X, I))])
                (ci_edges C) (ci_sch_eqs C) (ci_node_eqs C ++ [(n, L)])
                (ci_edge_eqs C) (ci_static_typing C) in
    colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C'
      = colim_check_ok
    /\ In (n, I) (colim_nodes N_eq_dec (ci_diagram C')).

(* Not refused: an edge bound in the colimit that is not an edge of the
   shape, with any transform (of any type, on any schema), is accepted, and the
   colimit's presentation is the same as without it. *)
Definition colim_check_extra_edge : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (IX_eq_dec  : forall x y : IX,  {x = y} + {x <> y})
         (TX_eq_dec  : forall x y : TX,  {x = y} + {x <> y})
         (TE_eq_dec  : forall x y : TE,  {x = y} + {x <> y})
         (IM_eq_dec  : forall x y : IM,  {x = y} + {x <> y})
         (OK_eq_dec  : forall x y : OK,  {x = y} + {x <> y})
         (OV_eq_dec  : forall x y : OV,  {x = y} + {x <> y})
         (NM_eq_dec  : forall x y : NM,  {x = y} + {x <> y})
         (RT_eq_dec  : forall x y : RT,  {x = y} + {x <> y})
         (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
         (e : E) (tx : TX) (st : IX * IX)
         (h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj),
    colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C
      = colim_check_ok ->
    no_key (ci_shape_edges C) e ->
    no_key (ci_edges C) e ->
    let C' := Build_colim_input (ci_sch_xp C) (ci_sch C) (ci_shape_nodes C)
                (ci_shape_edges C) (ci_nodes C)
                (ci_edges C ++ [(e, (tx, st, h))]) (ci_sch_eqs C) (ci_node_eqs C)
                (ci_edge_eqs C) (ci_static_typing C) in
    colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C'
      = colim_check_ok
    /\ colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec (ci_sch C)
         (ci_diagram C')
       = colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec (ci_sch C)
           (ci_diagram C).

(* After the check accepts, every edge of the shape has a transform: the
   presentation is never refused for a missing one. *)
Definition colim_check_no_transform : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (IX_eq_dec  : forall x y : IX,  {x = y} + {x <> y})
         (TX_eq_dec  : forall x y : TX,  {x = y} + {x <> y})
         (TE_eq_dec  : forall x y : TE,  {x = y} + {x <> y})
         (IM_eq_dec  : forall x y : IM,  {x = y} + {x <> y})
         (OK_eq_dec  : forall x y : OK,  {x = y} + {x <> y})
         (OV_eq_dec  : forall x y : OV,  {x = y} + {x <> y})
         (NM_eq_dec  : forall x y : NM,  {x = y} + {x <> y})
         (RT_eq_dec  : forall x y : RT,  {x = y} + {x <> y})
         (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
         (e : E),
    colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C
      = colim_check_ok ->
    colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec (ci_sch C) (ci_diagram C)
    <> inr (ce_no_transform e).

(* The checked colimit is refused for x exactly when the check refuses
   for x. *)
Definition colimit_checked_refused_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (IX_eq_dec  : forall x y : IX,  {x = y} + {x <> y})
         (TX_eq_dec  : forall x y : TX,  {x = y} + {x <> y})
         (TE_eq_dec  : forall x y : TE,  {x = y} + {x <> y})
         (IM_eq_dec  : forall x y : IM,  {x = y} + {x <> y})
         (OK_eq_dec  : forall x y : OK,  {x = y} + {x <> y})
         (OV_eq_dec  : forall x y : OV,  {x = y} + {x <> y})
         (NM_eq_dec  : forall x y : NM,  {x = y} + {x <> y})
         (RT_eq_dec  : forall x y : RT,  {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj
                      (collage V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj))
         (fuel : nat)
         (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
         (x : colim_check_error N E IX TX),
    colimit_checked java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec N_eq_dec E_eq_dec
      IX_eq_dec TX_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec dv d fuel C
      = ccr_refused x
    <->
    colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C
      = colim_check_bad x.

(* The checked colimit refuses the presentation for x exactly when the
   check accepts, the colimit finishes with fewer than
   colim_check_size_limit rows, and the instance check refuses its
   presentation for x. *)
Definition colimit_checked_pres_bad_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (IX_eq_dec  : forall x y : IX,  {x = y} + {x <> y})
         (TX_eq_dec  : forall x y : TX,  {x = y} + {x <> y})
         (TE_eq_dec  : forall x y : TE,  {x = y} + {x <> y})
         (IM_eq_dec  : forall x y : IM,  {x = y} + {x <> y})
         (OK_eq_dec  : forall x y : OK,  {x = y} + {x <> y})
         (OV_eq_dec  : forall x y : OV,  {x = y} + {x <> y})
         (NM_eq_dec  : forall x y : NM,  {x = y} + {x <> y})
         (RT_eq_dec  : forall x y : RT,  {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj
                      (collage V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj))
         (fuel : nat)
         (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
         (x : inst_error V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj Cls),
    colimit_checked java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec N_eq_dec E_eq_dec
      IX_eq_dec TX_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec dv d fuel C
      = ccr_pres_bad x
    <->
    (colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
       Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
       TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C
       = colim_check_ok
     /\ exists out,
          colimit N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec V_eq_dec Ty_eq_dec
            En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel
            (ci_sch C) (ci_diagram C) = cl_ok out
          /\ colim_size En_eq_dec (ci_sch C) (cl_out_tables out)
             < colim_check_size_limit
          /\ inst_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
               Sym_eq_dec Fk_eq_dec Att_eq_dec
               (colim_pair_eq_dec N_eq_dec Gen_eq_dec)
               (colim_pair_eq_dec N_eq_dec Sk_eq_dec) (cl_out_pres out)
             = inst_bad x).

(* The checked colimit runs the colimit, with answer r, exactly when the
   check accepts, r is the answer of the colimit of rel_colimit.v on the
   diagram read off C, over C's schema, and, when r finished with fewer
   than colim_check_size_limit rows, its presentation passes the
   instance check. *)
Definition colimit_checked_run_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (IX_eq_dec  : forall x y : IX,  {x = y} + {x <> y})
         (TX_eq_dec  : forall x y : TX,  {x = y} + {x <> y})
         (TE_eq_dec  : forall x y : TE,  {x = y} + {x <> y})
         (IM_eq_dec  : forall x y : IM,  {x = y} + {x <> y})
         (OK_eq_dec  : forall x y : OK,  {x = y} + {x <> y})
         (OV_eq_dec  : forall x y : OV,  {x = y} + {x <> y})
         (NM_eq_dec  : forall x y : NM,  {x = y} + {x <> y})
         (RT_eq_dec  : forall x y : RT,  {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj
                      (collage V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj))
         (fuel : nat)
         (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
         (r : colim_result V Ty En Sym Fk Att Gen Sk Obj N E),
    colimit_checked java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec N_eq_dec E_eq_dec
      IX_eq_dec TX_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec dv d fuel C
      = ccr_run r
    <->
    (colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
       Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
       TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C
       = colim_check_ok
     /\ r = colimit N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec V_eq_dec Ty_eq_dec
              En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel
              (ci_sch C) (ci_diagram C)
     /\ (forall out, r = cl_ok out ->
           colim_size En_eq_dec (ci_sch C) (cl_out_tables out)
           < colim_check_size_limit ->
           inst_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
             Sym_eq_dec Fk_eq_dec Att_eq_dec
             (colim_pair_eq_dec N_eq_dec Gen_eq_dec)
             (colim_pair_eq_dec N_eq_dec Sk_eq_dec) (cl_out_pres out)
           = inst_ok)).
