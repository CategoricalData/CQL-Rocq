(* Piece base-transform-shape: the shape check of a transform (CQL: a
   literal transform), the refusals CQL makes before it asks whether
   the source's equations hold in the target.
   The input is the record `transform` of base_transform.v: a source
   instance presentation, a target instance presentation, a list of
   (source generator, image) and a list of (source labelled null,
   image). The check answers ok, or the reason for refusing. What is
   checked, in this order (CQL's order: reading the text, then typing,
   then evaluation, then Transform.validate):
     1. no source generator is given two different images, then no
        source labelled null is (CQL: Util.toMapSafely in the
        TransExpRaw constructor, "Two distinct bindings for...");
     2. the source and target are on the same schema (CQL: "Mismatched
        schemas" at typing, TransExpRaw.type, CqlTyping.eq,
        SchExpRaw.equals): the two schema expressions, as written, have
        the same fields (the typeside expression, the imports, the
        entities, foreign-key and attribute declarations, path
        equations and observation equations, each as a set, and the
        options as a map), and the two schema records hold the same
        entities, foreign keys, attributes, typeside and equations,
        the equations compared as a set;
     3. each entry of the generator list in order: its key is a source
        generator ("... is not a source generator/labelled null"), and
        its image is a term of the target instance, in the empty
        contexts, whose sort is that generator's entity ("Cannot infer
        a well-sorted term... Expected entity:..."); then each entry
        of the labelled-null list in order, the same with the null's
        type ("Expected type:...");
     4. each source generator, in the source's order, has an image
        ("source generator... has no transform"); then each source
        labelled null ("source labelled null... has no transform").
   The sort of an image is term_type of base_term_type.v, unchanged,
   over the target's declarations (CQL: dst().type, Term.type with two
   empty maps).
   Not here: whether the source's equations hold after translation
   (base-transform-check); the checks on the two instances themselves
   (base-instance-check); identity and composition; the transform's
   own imports and options;
   reading CQL's text into the record (the one `generators` list, raw
   terms, the "is ambiguous" and "Cannot infer a unique well-sorted
   term" refusals).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_transform.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* ------------------------------------------------------------------ *)
(* Comparing lists as sets and as maps.                                *)
(* ------------------------------------------------------------------ *)

Section ListSame.

  Variables K X : Type.

  (* l1 and l2 hold the same elements (order and repeats do not count).
     CQL: Set.equals. *)
  Definition same_elems (l1 l2 : list K) : Prop :=
    forall x, In x l1 <-> In x l2.

  (* l1 and l2 are the same map: each key has the same value, read
     with maps_to (the first entry of a key counts), or no value in
     both. CQL: Map.equals. *)
  Definition same_map (l1 l2 : list (K * X)) : Prop :=
    forall k v, maps_to l1 k v <-> maps_to l2 k v.

  Variable K_eq_dec : forall x y : K, {x = y} + {x <> y}.
  (* How two values are compared; given as a boolean test. *)
  Variable X_eqb : X -> X -> bool.

  Definition same_elemsb (l1 l2 : list K) : bool :=
    forallb (fun x => mem_dec K_eq_dec x l2) l1
    && forallb (fun x => mem_dec K_eq_dec x l1) l2.

  Definition opt_eqb (a b : option X) : bool :=
    match a, b with
    | Some x, Some y => X_eqb x y
    | None, None => true
    | _, _ => false
    end.

  (* Every key written in either list is looked up in both. A key
     written in neither has no value in both. *)
  Definition same_mapb (l1 l2 : list (K * X)) : bool :=
    forallb (fun k => opt_eqb (assoc_lookup K_eq_dec k l1)
                              (assoc_lookup K_eq_dec k l2))
            (map fst (l1 ++ l2)).

End ListSame.

Arguments same_elems {K} _ _.
Arguments same_map {K X} _ _.
Arguments same_elemsb {K} K_eq_dec l1 l2.
Arguments opt_eqb {X} X_eqb a b.
Arguments same_mapb {K X} K_eq_dec X_eqb l1 l2.

(* l1 and l2 hold the same elements, two elements being the same when
   the boolean test f says so (computed form of same_elems when f
   decides equality). *)
Definition same_elems_by {K : Type} (f : K -> K -> bool) (l1 l2 : list K)
    : bool :=
  forallb (fun x => existsb (fun y => f x y) l2) l1
  && forallb (fun y => existsb (fun x => f x y) l1) l2.

(* Boolean equality from a decision. *)
Definition dec_eqb {A : Type} (d : forall x y : A, {x = y} + {x <> y})
    (x y : A) : bool :=
  if d x y then true else false.

(* Boolean equality of pairs, component by component. *)
Definition pair_eqb {A B : Type} (fa : A -> A -> bool) (fb : B -> B -> bool)
    (p q : A * B) : bool :=
  fa (fst p) (fst q) && fb (snd p) (snd q).

(* Boolean equality of lists: same length, equal position by position. *)
Fixpoint list_eqb {A : Type} (f : A -> A -> bool) (xs ys : list A) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => f x y && list_eqb f xs' ys'
  | _, _ => false
  end.

(* Equality on the empty type (CQL: Void), for the term comparisons of
   typeside and schema terms. *)
Definition empty_eq_dec (x y : Empty_set) : {x = y} + {x <> y} :=
  match x with end.

(* ------------------------------------------------------------------ *)
(* Same schema, by content.  CQL: Schema.equals, TypeSide.equals.       *)
(* ------------------------------------------------------------------ *)

Section SchemaSame.

  Variables V Ty En Sym Fk Att Obj : Type.

  Local Abbreviation SCH  := (schema V Ty En Sym Fk Att Obj).
  Local Abbreviation TS   := (typeside V Ty Sym Obj).
  Local Abbreviation TSEQ := (ts_eq V Ty Sym Obj).

  (* Two typeside equations are the same: the same context as a map
     (CQL: Map<String, Ty>), the same left side, the same right side. *)
  Definition ts_eq_same (e1 e2 : TSEQ) : Prop :=
    same_map (ts_eq_ctx e1) (ts_eq_ctx e2)
    /\ ts_eq_lhs e1 = ts_eq_lhs e2
    /\ ts_eq_rhs e1 = ts_eq_rhs e2.

  (* Two lists of typeside equations hold the same equations, as sets
     (CQL: TypeSide.eqs is a Set). *)
  Definition ts_eqs_same (l1 l2 : list TSEQ) : Prop :=
    (forall e1, In e1 l1 -> exists e2, In e2 l2 /\ ts_eq_same e1 e2)
    /\ (forall e2, In e2 l2 -> exists e1, In e1 l1 /\ ts_eq_same e1 e2).

  (* Two typesides are the same.  CQL: TypeSide.equals compares eqs (a
     set), js, syms (a map), tys (a set). The external types (js) are
     not part of the typeside record; see statement.md. *)
  Definition ts_same (T1 T2 : TS) : Prop :=
    ts_eqs_same (ts_eqs T1) (ts_eqs T2)
    /\ same_map (sig_syms (ts_sig T1)) (sig_syms (ts_sig T2))
    /\ same_elems (sig_sorts (ts_sig T1)) (sig_sorts (ts_sig T2)).

  (* Two schemas hold the same content: ens (a set), fks (a map), atts
     (a map), the typeside, and the equations as a set (order and
     repeats do not count). CQL: SchExpRaw.equals compares ens, fks,
     atts, p_eqs and t_eqs with Set.equals; Schema.equals compares ens,
     fks, atts and typeSide. *)
  Definition sch_same (S1 S2 : SCH) : Prop :=
    same_elems (sch_ens S1) (sch_ens S2)
    /\ same_map (sch_fks S1) (sch_fks S2)
    /\ same_map (sch_atts S1) (sch_atts S2)
    /\ ts_same (sch_ts S1) (sch_ts S2)
    /\ same_elems (sch_eqs S1) (sch_eqs S2).

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Definition ts_term_eqb (t u : ts_term V Ty Sym Obj) : bool :=
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec empty_eq_dec empty_eq_dec
             empty_eq_dec empty_eq_dec Obj_eq_dec t u.

  Definition sch_term_eqb (t u : sch_term V Ty Sym Fk Att Obj) : bool :=
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
             empty_eq_dec empty_eq_dec Obj_eq_dec t u.

  Definition ts_eq_sameb (e1 e2 : TSEQ) : bool :=
    same_mapb V_eq_dec (dec_eqb Ty_eq_dec) (ts_eq_ctx e1) (ts_eq_ctx e2)
    && ts_term_eqb (ts_eq_lhs e1) (ts_eq_lhs e2)
    && ts_term_eqb (ts_eq_rhs e1) (ts_eq_rhs e2).

  Definition ts_eqs_sameb (l1 l2 : list TSEQ) : bool :=
    forallb (fun e1 => existsb (fun e2 => ts_eq_sameb e1 e2) l2) l1
    && forallb (fun e2 => existsb (fun e1 => ts_eq_sameb e1 e2) l1) l2.

  Definition ts_sameb (T1 T2 : TS) : bool :=
    ts_eqs_sameb (ts_eqs T1) (ts_eqs T2)
    && same_mapb Sym_eq_dec
         (pair_eqb (list_eqb (dec_eqb Ty_eq_dec)) (dec_eqb Ty_eq_dec))
         (sig_syms (ts_sig T1)) (sig_syms (ts_sig T2))
    && same_elemsb Ty_eq_dec (sig_sorts (ts_sig T1)) (sig_sorts (ts_sig T2)).

  Definition sch_eq_eqb (e1 e2 : sch_eq V Ty En Sym Fk Att Obj) : bool :=
    dec_eqb V_eq_dec (sch_eq_var e1) (sch_eq_var e2)
    && dec_eqb En_eq_dec (sch_eq_en e1) (sch_eq_en e2)
    && sch_term_eqb (sch_eq_lhs e1) (sch_eq_lhs e2)
    && sch_term_eqb (sch_eq_rhs e1) (sch_eq_rhs e2).

  (* Two lists of schema equations hold the same equations, as sets. *)
  Definition sch_eqs_sameb (l1 l2 : list (sch_eq V Ty En Sym Fk Att Obj))
      : bool :=
    forallb (fun e1 => existsb (fun e2 => sch_eq_eqb e1 e2) l2) l1
    && forallb (fun e2 => existsb (fun e1 => sch_eq_eqb e1 e2) l1) l2.

  (* The computed comparison of sch_same. *)
  Definition sch_sameb (S1 S2 : SCH) : bool :=
    same_elemsb En_eq_dec (sch_ens S1) (sch_ens S2)
    && same_mapb Fk_eq_dec (pair_eqb (dec_eqb En_eq_dec) (dec_eqb En_eq_dec))
         (sch_fks S1) (sch_fks S2)
    && same_mapb Att_eq_dec (pair_eqb (dec_eqb En_eq_dec) (dec_eqb Ty_eq_dec))
         (sch_atts S1) (sch_atts S2)
    && ts_sameb (sch_ts S1) (sch_ts S2)
    && sch_eqs_sameb (sch_eqs S1) (sch_eqs S2).

End SchemaSame.

Arguments ts_eq_same {V Ty Sym Obj} e1 e2.
Arguments ts_eqs_same {V Ty Sym Obj} l1 l2.
Arguments ts_same {V Ty Sym Obj} T1 T2.
Arguments sch_same {V Ty En Sym Fk Att Obj} S1 S2.
Arguments ts_term_eqb {V Ty Sym Obj} V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec t u.
Arguments sch_term_eqb {V Ty Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec t u.
Arguments ts_eq_sameb {V Ty Sym Obj} V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec e1 e2.
Arguments ts_eqs_sameb {V Ty Sym Obj} V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec l1 l2.
Arguments ts_sameb {V Ty Sym Obj} V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec T1 T2.
Arguments sch_eq_eqb {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec e1 e2.
Arguments sch_eqs_sameb {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec l1 l2.
Arguments sch_sameb {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec S1 S2.

(* ------------------------------------------------------------------ *)
(* A schema expression as written.  CQL: SchExpRaw.equals.              *)
(* ------------------------------------------------------------------ *)

(* At typing CQL compares the two schema *expressions*, each resolved
   to the literal it names (CqlTyping.eq; SchExpVar.resolve follows the
   variable, so the schema's own name does not count). SchExpRaw.equals
   compares its fields (SchExpRaw.java lines 211-223), built by the
   constructor from the text as written:
     sxp_ts       the typeside expression the schema is written over.
                  CQL: typeSide, a TyExp; a typeside variable is
                  compared by its name (TyExpVar.equals).
     sxp_imports  the schemas imported.  CQL: imports, a Set<SchExp>.
     sxp_opts     option name |-> value. CQL: options, a
                  Map<String, String>.
     sxp_ens      the entities written in this literal (not those of
                  its imports).  CQL: ens, a Set<String>.
     sxp_fks      the foreign keys written, (name, (source, target)).
                  CQL: fks, a Set<Pair<String, Pair<String, String>>>.
     sxp_peqs     the path equations written, (left path, right path),
                  each path a list of names.
                  CQL: p_eqs, a Set<Pair<List<String>, List<String>>>.
     sxp_atts     the attributes written, (name, (entity, type)).
                  CQL: atts, a Set<Pair<String, Pair<String, String>>>.
     sxp_teqs     the observation equations written, (variable,
                  variable's entity if written or None, left side,
                  right side).
                  CQL: t_eqs, a Set<Quad<String, String, RawTerm,
                  RawTerm>>, the second component null when not
                  written.
   They are values of types TE (typeside expressions), IM (schema
   expressions), OK, OV (option names and values), NM (names; CQL:
   String) and RT (raw terms; CQL: RawTerm), each with a decider given
   by the caller (CQL: TyExp.equals, SchExp.equals, String.equals,
   RawTerm.equals). *)
Record sch_xp (TE IM OK OV NM RT : Type) : Type := Build_sch_xp {
  sxp_ts      : TE;
  sxp_imports : list IM;
  sxp_opts    : list (OK * OV);
  sxp_ens     : list NM;
  sxp_fks     : list (NM * (NM * NM));
  sxp_peqs    : list (list NM * list NM);
  sxp_atts    : list (NM * (NM * NM));
  sxp_teqs    : list (NM * option NM * RT * RT)
}.

Arguments sch_xp TE IM OK OV NM RT : clear implicits.
Arguments Build_sch_xp {TE IM OK OV NM RT} _ _ _ _ _ _ _ _.
Arguments sxp_ts {TE IM OK OV NM RT} _.
Arguments sxp_imports {TE IM OK OV NM RT} _.
Arguments sxp_opts {TE IM OK OV NM RT} _.
Arguments sxp_ens {TE IM OK OV NM RT} _.
Arguments sxp_fks {TE IM OK OV NM RT} _.
Arguments sxp_peqs {TE IM OK OV NM RT} _.
Arguments sxp_atts {TE IM OK OV NM RT} _.
Arguments sxp_teqs {TE IM OK OV NM RT} _.

Section SchExpParts.

  Variables TE IM OK OV NM RT : Type.

  Local Abbreviation SXP := (sch_xp TE IM OK OV NM RT).

  (* SchExpRaw.equals: the same typeside expression, the options the
     same map, and every other field the same set. *)
  Definition sch_xp_same (x1 x2 : SXP) : Prop :=
    sxp_ts x1 = sxp_ts x2
    /\ same_elems (sxp_imports x1) (sxp_imports x2)
    /\ same_map (sxp_opts x1) (sxp_opts x2)
    /\ same_elems (sxp_ens x1) (sxp_ens x2)
    /\ same_elems (sxp_fks x1) (sxp_fks x2)
    /\ same_elems (sxp_peqs x1) (sxp_peqs x2)
    /\ same_elems (sxp_atts x1) (sxp_atts x2)
    /\ same_elems (sxp_teqs x1) (sxp_teqs x2).

  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.

  (* Boolean equality of a name, of a declaration (name, (a, b)), of a
     path equation, of an observation equation. *)
  Definition nm_eqb : NM -> NM -> bool := dec_eqb NM_eq_dec.

  Definition decl_eqb : NM * (NM * NM) -> NM * (NM * NM) -> bool :=
    pair_eqb nm_eqb (pair_eqb nm_eqb nm_eqb).

  Definition peq_eqb : list NM * list NM -> list NM * list NM -> bool :=
    pair_eqb (list_eqb nm_eqb) (list_eqb nm_eqb).

  Definition teq_eqb : NM * option NM * RT * RT -> NM * option NM * RT * RT
      -> bool :=
    pair_eqb (pair_eqb (pair_eqb nm_eqb (opt_eqb nm_eqb)) (dec_eqb RT_eq_dec))
             (dec_eqb RT_eq_dec).

  Definition sch_xp_sameb (x1 x2 : SXP) : bool :=
    dec_eqb TE_eq_dec (sxp_ts x1) (sxp_ts x2)
    && same_elemsb IM_eq_dec (sxp_imports x1) (sxp_imports x2)
    && same_mapb OK_eq_dec (dec_eqb OV_eq_dec) (sxp_opts x1) (sxp_opts x2)
    && same_elemsb NM_eq_dec (sxp_ens x1) (sxp_ens x2)
    && same_elems_by decl_eqb (sxp_fks x1) (sxp_fks x2)
    && same_elems_by peq_eqb (sxp_peqs x1) (sxp_peqs x2)
    && same_elems_by decl_eqb (sxp_atts x1) (sxp_atts x2)
    && same_elems_by teq_eqb (sxp_teqs x1) (sxp_teqs x2).

End SchExpParts.

Arguments sch_xp_same {TE IM OK OV NM RT} x1 x2.
Arguments nm_eqb {NM} NM_eq_dec _ _.
Arguments decl_eqb {NM} NM_eq_dec _ _.
Arguments peq_eqb {NM} NM_eq_dec _ _.
Arguments teq_eqb {NM RT} NM_eq_dec RT_eq_dec _ _.
Arguments sch_xp_sameb {TE IM OK OV NM RT}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec x1 x2.

(* ------------------------------------------------------------------ *)
(* The shape of a transform.                                           *)
(* ------------------------------------------------------------------ *)

Section TransformShape.

  (* What a transform is built from (see base_transform.v), and
       Cls  what an external type is given as its class of values
            (CQL: a String naming a Java class). LEFT OPEN, as in
            base_term_type.v. *)
  Variables V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.

  (* The types of the schema expressions as written (sch_xp above):
     typeside expressions, imported schema expressions, option names,
     option values, names, raw terms. *)
  Variables TE IM OK OV NM RT : Type.

  Local Abbreviation TF  := (transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation SXP := (sch_xp TE IM OK OV NM RT).
  Local Abbreviation dtm := (inst_term V Ty Sym Fk Att Gen2 Sk2 Obj).
  Local Abbreviation srt := (sort Ty En).
  Local Abbreviation reason :=
    (type_reason V Ty En Sym Fk Att Gen2 Sk2 Obj Cls).

  (* The external types of the typeside (js.java_tys) and the test of an
     external value against its class. These are passed in, as for
     base_term_type.v; the typeside record has no field for them. *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  (* What dst().type hands to Term.type besides the two (empty)
     contexts: the target schema's typeside types and symbols, the
     external types, the target schema's entities, attributes and
     foreign keys, and the target's generators and labelled nulls. *)
  Definition tsh_decls (T : TF) : term_decls Ty En Sym Fk Att Gen2 Sk2 Cls :=
    Build_term_decls (ts_sig (sch_ts (inst_sch (tf_dst T)))) java_tys
      (sch_ens (inst_sch (tf_dst T))) (sch_atts (inst_sch (tf_dst T)))
      (sch_fks (inst_sch (tf_dst T)))
      (inst_gens (tf_dst T)) (inst_sks (tf_dst T)).

  (* "u is a term of the target instance of sort s": u has sort s over
     the target's declarations with no variable standing for a type and
     none standing for an entity. *)
  Definition tsh_has_sort (T : TF) (u : dtm) (s : srt) : Prop :=
    has_sort obj_test (tsh_decls T) [] [] u s.

  (* ---------------------------------------------------------------- *)
  (* The shape is right, stated without computing anything.            *)
  (* ---------------------------------------------------------------- *)

  (* XS and XD are the schema expressions as written (sch_xp) of the
     schema of the source instance and of the one of the target
     instance (CQL: InstExpRaw.type returns that schema
     expression; CqlTyping.eq resolves it).
     A transform has the right shape when
     (1) no source generator is given two different images, and no
         source labelled null is;
     (2) source and target are on the same schema: the same schema
         expression as written (sch_xp_same) and the same content
         (sch_same);
     (3) every key of the generator list is a source generator;
     (4) every image in the generator list has, as a term of the target
         instance, the sort of its generator's entity (the entity of
         the source's first entry for that generator);
     (5) every key of the labelled-null list is a source labelled null;
     (6) every image in the labelled-null list has the sort of its
         null's type;
     (7) every source generator has an image;
     (8) every source labelled null has an image. *)
  Definition tf_shape_wf (XS XD : SXP) (T : TF) : Prop :=
    keys_agree (tf_gens T)
    /\ keys_agree (tf_sks T)
    /\ sch_xp_same XS XD
    /\ sch_same (inst_sch (tf_src T)) (inst_sch (tf_dst T))
    /\ (forall g u, In (g, u) (tf_gens T) -> has_key (inst_gens (tf_src T)) g)
    /\ (forall g u en, In (g, u) (tf_gens T) ->
          maps_to (inst_gens (tf_src T)) g en -> tsh_has_sort T u (s_en en))
    /\ (forall s u, In (s, u) (tf_sks T) -> has_key (inst_sks (tf_src T)) s)
    /\ (forall s u ty, In (s, u) (tf_sks T) ->
          maps_to (inst_sks (tf_src T)) s ty -> tsh_has_sort T u (s_ty ty))
    /\ (forall g en, In (g, en) (inst_gens (tf_src T)) -> has_key (tf_gens T) g)
    /\ (forall s ty, In (s, ty) (inst_sks (tf_src T)) -> has_key (tf_sks T) s).

  (* ---------------------------------------------------------------- *)
  (* Reasons for refusing, in CQL's order.                             *)
  (* ---------------------------------------------------------------- *)

  Inductive tf_shape_error : Type :=
  | tse_gen_two_images (g : Gen1) (first other : dtm)
      (* g is given the image `first` and later the different `other`
         (CQL: "Two distinct bindings for g:...") *)
  | tse_sk_two_images (s : Sk1) (first other : dtm)
      (* the same for a labelled null *)
  | tse_schemas_differ
      (* source and target are not on the same schema
         (CQL: "Mismatched schemas", "Differing instance schemas") *)
  | tse_gen_not_source (g : Gen1)
      (* g is a key of the generator list and not a source generator
         (CQL: "g is not a source generator/labelled null") *)
  | tse_gen_image_fault (g : Gen1) (w : dtm) (r : reason)
      (* g's image has no sort: term_type stops at w for r
         (CQL: "Cannot infer a well-sorted term...") *)
  | tse_gen_image_sort (g : Gen1) (got : srt) (want : En)
      (* g's image has sort `got`, and g's entity is `want`
         (CQL: "Cannot infer a well-sorted term... Expected entity") *)
  | tse_sk_not_source (s : Sk1)
      (* s is a key of the labelled-null list and not a source null *)
  | tse_sk_image_fault (s : Sk1) (w : dtm) (r : reason)
      (* s's image has no sort: term_type stops at w for r *)
  | tse_sk_image_sort (s : Sk1) (got : srt) (want : Ty)
      (* s's image has sort `got`, and s's type is `want`
         (CQL: "Cannot infer a well-sorted term... Expected type") *)
  | tse_gen_no_image (g : Gen1)
      (* the source generator g has no image
         (CQL: "source generator g has no transform. en") *)
  | tse_sk_no_image (s : Sk1).
      (* the source labelled null s has no image
         (CQL: "source labelled null s has no transform") *)

  Inductive tf_shape_result : Type :=
  | tf_shape_ok
  | tf_shape_bad (err : tf_shape_error).

  (* When a complaint is true of the transform T. *)
  Definition tf_shape_error_holds (XS XD : SXP) (T : TF)
      (err : tf_shape_error) : Prop :=
    match err with
    | tse_gen_two_images g u1 u2 =>
        In (g, u1) (tf_gens T) /\ In (g, u2) (tf_gens T) /\ u1 <> u2
    | tse_sk_two_images s u1 u2 =>
        In (s, u1) (tf_sks T) /\ In (s, u2) (tf_sks T) /\ u1 <> u2
    | tse_schemas_differ =>
        ~ (sch_xp_same XS XD
           /\ sch_same (inst_sch (tf_src T)) (inst_sch (tf_dst T)))
    | tse_gen_not_source g =>
        has_key (tf_gens T) g /\ no_key (inst_gens (tf_src T)) g
    | tse_gen_image_fault g w r =>
        exists u en,
          In (g, u) (tf_gens T) /\ maps_to (inst_gens (tf_src T)) g en
          /\ first_fault obj_test (tsh_decls T) [] [] u w r
    | tse_gen_image_sort g got want =>
        exists u,
          In (g, u) (tf_gens T) /\ maps_to (inst_gens (tf_src T)) g want
          /\ tsh_has_sort T u got /\ got <> s_en want
    | tse_sk_not_source s =>
        has_key (tf_sks T) s /\ no_key (inst_sks (tf_src T)) s
    | tse_sk_image_fault s w r =>
        exists u ty,
          In (s, u) (tf_sks T) /\ maps_to (inst_sks (tf_src T)) s ty
          /\ first_fault obj_test (tsh_decls T) [] [] u w r
    | tse_sk_image_sort s got want =>
        exists u,
          In (s, u) (tf_sks T) /\ maps_to (inst_sks (tf_src T)) s want
          /\ tsh_has_sort T u got /\ got <> s_ty want
    | tse_gen_no_image g =>
        has_key (inst_gens (tf_src T)) g /\ no_key (tf_gens T) g
    | tse_sk_no_image s =>
        has_key (inst_sks (tf_src T)) s /\ no_key (tf_sks T) s
    end.

  (* ---------------------------------------------------------------- *)
  (* The check. It needs to compare variables, types, entities,        *)
  (* symbols, foreign keys, attributes, both instances' generators and *)
  (* labelled nulls, and external values, and the passed-in test of     *)
  (* external values; nothing else. Every loop goes down a list or a   *)
  (* term once, so it always ends; there is no step limit.             *)
  (* ---------------------------------------------------------------- *)

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable En_eq_dec   : forall x y : En,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y}.
  Variable IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y}.
  Variable OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y}.
  Variable OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y}.
  Variable NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y}.
  Variable RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y}.

  (* Are two images the same term?  term_eqb of base_term.v. *)
  Definition dtm_eqb (u v : dtm) : bool :=
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
             Gen2_eq_dec Sk2_eq_dec Obj_eq_dec u v.

  (* Step 1, for one list: the entries in order, remembering in `seen`
     the first image given to each key. An entry repeating the
     remembered image is passed over (CQL: the bindings are first put in
     a set, so an identical binding is one binding); an entry with a
     different image is reported with the first image. *)
  Fixpoint first_two_images {K : Type}
      (K_eq_dec : forall x y : K, {x = y} + {x <> y})
      (seen l : list (K * dtm)) : option (K * dtm * dtm) :=
    match l with
    | [] => None
    | (k, u) :: l' =>
        match assoc_lookup K_eq_dec k seen with
        | Some u0 =>
            if dtm_eqb u0 u then first_two_images K_eq_dec seen l'
            else Some (k, u0, u)
        | None => first_two_images K_eq_dec ((k, u) :: seen) l'
        end
    end.

  (* The sort of a term of the target instance.  CQL: dst().type, that
     is Term.type with two empty contexts. *)
  Definition tsh_type (T : TF) (u : dtm)
    : type_result V Ty En Sym Fk Att Gen2 Sk2 Obj Cls :=
    term_type obj_test (tsh_decls T) [] []
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen2_eq_dec Sk2_eq_dec u.

  (* Step 3, generators: each entry of the generator list in order; its
     key must be a source generator, then its image must have the sort
     of that generator's entity. *)
  Fixpoint first_bad_gen_entry (T : TF) (l : list (Gen1 * dtm))
    : option tf_shape_error :=
    match l with
    | [] => None
    | (g, u) :: l' =>
        match assoc_lookup Gen1_eq_dec g (inst_gens (tf_src T)) with
        | None => Some (tse_gen_not_source g)
        | Some en =>
            match tsh_type T u with
            | type_bad w r => Some (tse_gen_image_fault g w r)
            | type_ok s =>
                if sort_eqb Ty_eq_dec En_eq_dec s (s_en en)
                then first_bad_gen_entry T l'
                else Some (tse_gen_image_sort g s en)
            end
        end
    end.

  (* Step 3, labelled nulls: the same with the null's type. *)
  Fixpoint first_bad_sk_entry (T : TF) (l : list (Sk1 * dtm))
    : option tf_shape_error :=
    match l with
    | [] => None
    | (s, u) :: l' =>
        match assoc_lookup Sk1_eq_dec s (inst_sks (tf_src T)) with
        | None => Some (tse_sk_not_source s)
        | Some ty =>
            match tsh_type T u with
            | type_bad w r => Some (tse_sk_image_fault s w r)
            | type_ok so =>
                if sort_eqb Ty_eq_dec En_eq_dec so (s_ty ty)
                then first_bad_sk_entry T l'
                else Some (tse_sk_image_sort s so ty)
            end
        end
    end.

  (* Step 4, generators: the source generators in the source's order;
     the first one with no image. *)
  Fixpoint first_gen_without_image (T : TF) (gs : list (Gen1 * En))
    : option tf_shape_error :=
    match gs with
    | [] => None
    | (g, _) :: gs' =>
        match assoc_lookup Gen1_eq_dec g (tf_gens T) with
        | None => Some (tse_gen_no_image g)
        | Some _ => first_gen_without_image T gs'
        end
    end.

  (* Step 4, labelled nulls. *)
  Fixpoint first_sk_without_image (T : TF) (ss : list (Sk1 * Ty))
    : option tf_shape_error :=
    match ss with
    | [] => None
    | (s, _) :: ss' =>
        match assoc_lookup Sk1_eq_dec s (tf_sks T) with
        | None => Some (tse_sk_no_image s)
        | Some _ => first_sk_without_image T ss'
        end
    end.

  (* The check: steps 1 to 4. The first complaint is returned. *)
  Definition tf_shape_check (XS XD : SXP) (T : TF) : tf_shape_result :=
    match first_two_images Gen1_eq_dec [] (tf_gens T) with
    | Some (g, u0, u) => tf_shape_bad (tse_gen_two_images g u0 u)
    | None =>
    match first_two_images Sk1_eq_dec [] (tf_sks T) with
    | Some (s, u0, u) => tf_shape_bad (tse_sk_two_images s u0 u)
    | None =>
    if (sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
          XS XD
        && sch_sameb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
             Att_eq_dec Obj_eq_dec (inst_sch (tf_src T)) (inst_sch (tf_dst T)))%bool
    then
      match first_bad_gen_entry T (tf_gens T) with
      | Some err => tf_shape_bad err
      | None =>
      match first_bad_sk_entry T (tf_sks T) with
      | Some err => tf_shape_bad err
      | None =>
      match first_gen_without_image T (inst_gens (tf_src T)) with
      | Some err => tf_shape_bad err
      | None =>
      match first_sk_without_image T (inst_sks (tf_src T)) with
      | Some err => tf_shape_bad err
      | None => tf_shape_ok
      end end end end
    else tf_shape_bad tse_schemas_differ
    end end.

End TransformShape.

Arguments tsh_decls {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} java_tys T.
Arguments tsh_has_sort {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test T u s.
Arguments tf_shape_wf {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls TE IM OK OV NM RT}
  java_tys obj_test XS XD T.
Arguments tse_gen_two_images {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} g first other.
Arguments tse_sk_two_images {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} s first other.
Arguments tse_schemas_differ {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}.
Arguments tse_gen_not_source {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} g.
Arguments tse_gen_image_fault {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} g w r.
Arguments tse_gen_image_sort {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} g got want.
Arguments tse_sk_not_source {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} s.
Arguments tse_sk_image_fault {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} s w r.
Arguments tse_sk_image_sort {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} s got want.
Arguments tse_gen_no_image {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} g.
Arguments tse_sk_no_image {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} s.
Arguments tf_shape_ok {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}.
Arguments tf_shape_bad {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} err.
Arguments tf_shape_error_holds {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls TE IM OK OV NM RT}
  java_tys obj_test XS XD T err.
Arguments dtm_eqb {V Ty Sym Fk Att Gen2 Sk2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec
  Obj_eq_dec u v.
Arguments first_two_images {V Ty Sym Fk Att Gen2 Sk2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec
  Obj_eq_dec {K} K_eq_dec seen l.
Arguments tsh_type {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen2_eq_dec Sk2_eq_dec T u.
Arguments first_bad_gen_entry {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen1_eq_dec Gen2_eq_dec Sk2_eq_dec T l.
Arguments first_bad_sk_entry {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec T l.
Arguments first_gen_without_image {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  Gen1_eq_dec T gs.
Arguments first_sk_without_image {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  Sk1_eq_dec T ss.
Arguments tf_shape_check {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls TE IM OK OV NM RT}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XS XD T.

(* Is the term a generator with foreign keys applied to it, and nothing
   else?  (CQL: the Java type of a generator's image,
   Term<Void, En, Void, Fk, Void, Gen2, Void>.) *)
Fixpoint term_is_fk_path {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : term V Ty Sym Fk Att Gen Sk Obj) : bool :=
  match t with
  | t_gen _ => true
  | t_fk _ a => term_is_fk_path a
  | _ => false
  end.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_transform_shape.v). Statements only.  *)
(* ------------------------------------------------------------------ *)

(* The computed schema comparison answers true exactly when the two
   schemas are the same. *)
Definition sch_sameb_correct : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (S1 S2 : schema V Ty En Sym Fk Att Obj),
    sch_sameb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
              Obj_eq_dec S1 S2 = true
    <-> sch_same S1 S2.

(* The computed comparison of two schema expressions as written answers true
   exactly when they are the same. *)
Definition sch_xp_sameb_correct : Prop :=
  forall (TE IM OK OV NM RT : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (x1 x2 : sch_xp TE IM OK OV NM RT),
    sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
      x1 x2 = true
    <-> sch_xp_same x1 x2.

(* The check accepts exactly the transforms of the right shape. *)
Definition tf_shape_check_correct : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls TE IM OK OV NM RT : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (XS XD : sch_xp TE IM OK OV NM RT)
         (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj),
    tf_shape_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XS XD T = tf_shape_ok
    <-> tf_shape_wf java_tys obj_test XS XD T.

(* A complaint from the check is true of the transform. *)
Definition tf_shape_check_error_true : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls TE IM OK OV NM RT : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (XS XD : sch_xp TE IM OK OV NM RT)
         (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (err : tf_shape_error V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls),
    tf_shape_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XS XD T = tf_shape_bad err
    -> tf_shape_error_holds java_tys obj_test XS XD T err.

(* Every complaint, when true, rules the shape out: an error is only
   ever returned for a transform whose shape is wrong. *)
Definition tf_shape_error_refutes_wf : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls TE IM OK OV NM RT : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (XS XD : sch_xp TE IM OK OV NM RT)
         (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (err : tf_shape_error V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls),
    tf_shape_error_holds java_tys obj_test XS XD T err
    -> ~ tf_shape_wf java_tys obj_test XS XD T.

(* In a transform of the right shape, every generator's image is a
   target generator with foreign keys applied: no variable, typeside
   symbol, attribute, labelled null or external value. *)
Definition tf_shape_gen_image_fk_path : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls TE IM OK OV NM RT : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (XS XD : sch_xp TE IM OK OV NM RT)
         (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (g : Gen1) (u : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj),
    tf_shape_wf java_tys obj_test XS XD T -> In (g, u) (tf_gens T)
    -> term_is_fk_path u = true.
