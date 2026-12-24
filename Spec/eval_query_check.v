(* Piece eval-query-check: the checks CQL runs when a query Q: S -> T is
   built, as one function that answers "ok", "ok, equations not checked",
   or the first reason for refusing.
   In CQL's order (the Query constructor, then Query.validate):
     1. totality: one block per target entity and none for anything
        else; one return clause per target attribute and none for
        anything else; one clause per target foreign key and none for
        anything else (Query.totalityCheck);
     2. each block, read as an instance on S (its frozen instance), is
        well sorted: its generators' entities and its labelled nulls'
        types are declared, and the two sides of each WHERE equation
        have one sort (Frozen's constructor, Instance.validateNoTalg);
     3. each target foreign key's transform, from the frozen instance of
        its target entity's block to that of its source entity's block,
        is checked as CQL's Transform.validate does, with that foreign
        key's own dont_validate_unsafe (LiteralTransform's constructor);
     4. unless the query-level dont_validate_unsafe is true
        (Query.validate):
        a. each return term has a sort in the frozen instance of its
           attribute's block (the sort is not compared with anything);
        b. each target equation, carried over to the block of its
           entity, is answered "equal" by that block's decider: a
           type-sorted equation once, its attributes replaced by their
           return terms carried along the foreign keys applied before
           them; an entity-sorted equation once for each generator of
           the block of its sort, carried along the foreign keys of each
           side;
        c. each foreign key's transform is checked again, with the
           decider part on.
   Not here: reading a query literal (and the comparison of a return
   term's sort with the target attribute's type, QueryExpRaw.processAtt,
   which eval-query-read makes while reading the literal),
   aggregates, query_remove_redundancy, option parsing, message texts;
   and three checks named in statement.md: the schema comparison at the
   start of Transform.validate (both sides are on S, so it cannot
   fail), the frozen instance of each source type (it cannot fail), and
   the instance comparison inside ComposeTransform (left out).
   Sources: CQL Query.java constructor,
   totalityCheck, validate, transT, transP, compose; Frozen.java;
   Instance.java; Transform.java; LiteralTransform, ComposeTransform,
   IdentityTransform.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.base_decide Spec.base_collage Spec.base_transform_check
  Spec.rel_query.

(* Coq warns that no "All" scheme is registered for a type nested in
   another. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* The first element of l for which f answers Some, and that answer. *)
Fixpoint eqc_first {A B : Type} (f : A -> option B) (l : list A)
  : option B :=
  match l with
  | [] => None
  | x :: l' =>
      match f x with
      | Some b => Some b
      | None => eqc_first f l'
      end
  end.

Section EvalQueryCheck.

  (* What a query is built from (see rel_query.v), and
       Cls  what a type is given as its class of external values
            (CQL: a String naming a Java class). LEFT OPEN, as in
            base_term_type.v. *)
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type.

  Local Abbreviation QRY  :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation BLK  := (Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation qtm  := (Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation qeq  := (Spec.rel_query.q_eq V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation ttm  := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation teq  := (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation SCH1 := (Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation FRZ  :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 V V Obj).
  Local Abbreviation TF   :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 V V V V Obj).
  Local Abbreviation srt1 := (Spec.base_term_type.sort Ty En1).
  Local Abbreviation srt2 := (Spec.base_term_type.sort Ty En2).
  Local Abbreviation reason1 :=
    (Spec.base_term_type.type_reason V Ty En1 Sym Fk1 Att1 V V Obj Cls).
  Local Abbreviation reason2 :=
    (Spec.base_term_type.type_reason V Ty En2 Sym Fk2 Att2
       Empty_set Empty_set Obj Cls).
  Local Abbreviation COL  :=
    (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj).
  Local Abbreviation DP   := (Spec.base_decide.built V Ty En1 Sym Fk1 Att1 V V Obj).
  Local Abbreviation tce  :=
    (Spec.base_transform_check.tfc_error V Ty En1 Sym Fk1 Att1 V V V V Obj Cls).
  Local Abbreviation qmiss := (Spec.rel_query.q_missing En2 Fk2).
  Local Abbreviation tmiss := (Spec.base_transform.tf_missing V V).
  Local Abbreviation side := Spec.base_transform_check.tfc_side.

  (* ---------------------------------------------------------------- *)
  (* What is passed in.                                                *)
  (* ---------------------------------------------------------------- *)

  (* The external types of the source and of the target typeside
     (js.java_tys), and the test of an external value against its class.
     LEFT OPEN: passed in, as for base_term_type.v. *)
  Variable src_java_tys : list (Ty * Cls).
  Variable dst_java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

  (* The decider of each block's frozen instance. CQL: Frozen.dp() =
     CqlProver.createInstance(options, collage(), schema), where the
     options are the block's own (they may name a different CQL prover per
     block); here d_of e is the decider chosen for the block of the
     target entity e, built on the collage of that block's frozen
     instance with the step limit fuel. *)
  Variable d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj COL.
  Variable fuel : nat.

  Definition q_dp (e : En2) (I : FRZ) : DP :=
    d_of e fuel (Spec.base_collage.inst_collage I).

  (* ---------------------------------------------------------------- *)
  (* Reasons for refusing.                                             *)
  (* ---------------------------------------------------------------- *)

  (* Why a block's frozen instance is refused (CQL: validateNoTalg;
     the constructor wraps it as "In block for entity e,..."). *)
  Inductive q_block_error : Type :=
  | qbe_gen_entity (x : V) (en : En1)
      (* the FROM variable x is of the entity en, not declared in S
         ("On generator x, the entity en is not declared") *)
  | qbe_sk_type (x : V) (ty : Ty)
      (* the FROM variable x is of the type ty, not declared in S's
         typeside ("On labelled null x, the type ty is not declared") *)
  | qbe_eq_side (e : qeq) (sd : side) (w : qtm) (r : reason1)
      (* that side of the WHERE equation e has no sort: term_type stops
         at w for r (CQL: Instance.type throws) *)
  | qbe_eq_sorts (e : qeq) (sl sr : srt1).
      (* the two sides of e have the different sorts sl and sr
         ("In instance equation..., lhs sort is... but rhs sort is") *)

  (* Why a foreign key's transform is refused (CQL: Transform.validate
     on the LiteralTransform; the constructor wraps it as "In transform
     for foreign key k,..."). *)
  Inductive q_fk_error : Type :=
  | qfe_missing (m : qmiss)
      (* the transform cannot be built: q_fk_transform's reason
         (CQL: a null pointer on a missing block or key) *)
  | qfe_gen_no_image (x : V) (en : En1)
      (* the source generator x (of entity en) has no image
         ("source generator x has no transform") *)
  | qfe_gen_image_fault (x : V) (u : qtm) (w : qtm) (r : reason1)
      (* x's image u has no sort in the target frozen instance *)
  | qfe_gen_image_sort (x : V) (got : srt1) (want : En1)
      (* x's image has sort got, not the entity want
         ("source generator x transforms to..., which has sort...") *)
  | qfe_sk_no_image (x : V) (ty : Ty)
      (* the source labelled null x has no image *)
  | qfe_sk_image_fault (x : V) (u : qtm) (w : qtm) (r : reason1)
  | qfe_sk_image_sort (x : V) (got : srt1) (want : Ty)
  | qfe_eqs (err : tce).
      (* the source equations: tf_eqs_check of base_transform_check.v *)

  (* Why a target equation cannot be carried over to a block, or the
     block's decider cannot be found (CQL: transT, transP, compose). *)
  Inductive q_carry_fail : Type :=
  | qcf_anomaly
      (* a term of a form transT or transP does not handle
         (CQL: "Anomaly: please report") *)
  | qcf_no_return (a : Att2)
      (* the attribute a has no return clause (CQL: atts.get(a) null) *)
  | qcf_att_not_target (a : Att2)
      (* a is not an attribute of T (CQL: dst.atts.get(a) null) *)
  | qcf_no_transform (k : Fk2) (m : qmiss)
      (* k's transform does not exist: q_fk_transform's reason
         (CQL: fks.get(k) or dst.fks.get(k) null) *)
  | qcf_no_block (e : En2)
      (* the target entity e has no block (CQL: ens.get(e) null) *)
  | qcf_image (k : Fk2) (m : tmiss).
      (* carrying a term along k's transform meets a generator or
         labelled null without an image (CQL: trans meets null) *)

  Inductive eqc_error : Type :=
  (* 1. totality *)
  | qce_no_block (e : En2)
      (* the target entity e has no block ("no query for e") *)
  | qce_block_not_target (e : En2)
      (* a block for e, not a target entity ("there is a query for e,
         which is not an entity in the target") *)
  | qce_no_return (a : Att2) (e : En2)
      (* the target attribute a, of entity e, has no return clause *)
  | qce_return_not_target (a : Att2)
      (* a return clause for a, not a target attribute *)
  | qce_no_fk_clause (k : Fk2)
      (* the target foreign key k has no clause ("no transform for
         foreign key k") *)
  | qce_fk_clause_not_target (k : Fk2)
      (* a clause for k, not a target foreign key *)
  (* 2. blocks *)
  | qce_block (e : En2) (err : q_block_error)
  (* 3. foreign-key transforms, with each key's own switch *)
  | qce_fk (k : Fk2) (err : q_fk_error)
  (* 4a. return terms *)
  | qce_att_missing (a : Att2) (f : q_carry_fail)
      (* a's entity, return term or block cannot be found *)
  | qce_att_type (a : Att2) (w : qtm) (r : reason1)
      (* a's return term has no sort in its block's frozen instance:
         term_type stops at w for r (CQL: fr.type throws) *)
  (* 4b. target equations; start is None for a type-sorted equation and
     Some u for an entity-sorted one checked at the generator u *)
  | qce_teq_type (e : teq) (w : ttm) (r : reason2)
      (* the left side of e has no sort in T (CQL: dst.type throws) *)
  | qce_teq_carry (e : teq) (start : option V) (sd : side) (f : q_carry_fail)
      (* that side of e cannot be carried over *)
  | qce_teq_no_block (e : teq) (en : En2)
      (* the block whose generators or decider are needed is missing *)
  | qce_teq_not_provable (e : teq) (start : option V) (l r : qtm)
      (* e carries over to l = r and the block's decider answers "not
         equal" ("Target equation... not respected: transforms to
         l = r, which is not provable in the sub-query for...") *)
  | qce_teq_undecided (e : teq) (start : option V) (l r : qtm)
      (why : Spec.base_decide.decide_reason)
      (* the block's decider did not decide, or was refused when built *)
  (* 4c. foreign-key transforms again, with the decider part on *)
  | qce_fk_again (k : Fk2) (err : q_fk_error).

  Inductive eqc_result : Type :=
  | eqc_ok
      (* every check passed, the query-level switch being off *)
  | eqc_skipped
      (* steps 1 to 3 passed; the query-level switch was on, so step 4
         was not run *)
  | eqc_bad (err : eqc_error).

  (* ---------------------------------------------------------------- *)
  (* 1. Totality (Query.totalityCheck).                                *)
  (* ---------------------------------------------------------------- *)

  Definition q_totality (Q : QRY) : option eqc_error :=
    let D := Spec.rel_query.q_dst Q in
    match eqc_first (fun e =>
            match Spec.base_term_type.assoc_lookup En2_eq_dec e
                    (Spec.rel_query.q_ens Q) with
            | Some _ => None
            | None => Some (qce_no_block e)
            end) (Spec.base_schema.sch_ens D) with
    | Some err => Some err
    | None =>
    match eqc_first (fun (p : En2 * BLK) =>
            if Spec.base_term_type.mem_dec En2_eq_dec (fst p)
                 (Spec.base_schema.sch_ens D)
            then None else Some (qce_block_not_target (fst p)))
          (Spec.rel_query.q_ens Q) with
    | Some err => Some err
    | None =>
    match eqc_first (fun (p : Att2 * (En2 * Ty)) =>
            match Spec.base_term_type.assoc_lookup Att2_eq_dec (fst p)
                    (Spec.rel_query.q_atts Q) with
            | Some _ => None
            | None => Some (qce_no_return (fst p) (fst (snd p)))
            end) (Spec.base_schema.sch_atts D) with
    | Some err => Some err
    | None =>
    match eqc_first (fun (p : Att2 * qtm) =>
            match Spec.base_term_type.assoc_lookup Att2_eq_dec (fst p)
                    (Spec.base_schema.sch_atts D) with
            | Some _ => None
            | None => Some (qce_return_not_target (fst p))
            end) (Spec.rel_query.q_atts Q) with
    | Some err => Some err
    | None =>
    match eqc_first (fun (p : Fk2 * (En2 * En2)) =>
            match Spec.base_term_type.assoc_lookup Fk2_eq_dec (fst p)
                    (Spec.rel_query.q_fks Q) with
            | Some _ => None
            | None => Some (qce_no_fk_clause (fst p))
            end) (Spec.base_schema.sch_fks D) with
    | Some err => Some err
    | None =>
    eqc_first (fun (p : Fk2 * Spec.rel_query.q_fk V Ty Sym Fk1 Att1 Obj) =>
        match Spec.base_term_type.assoc_lookup Fk2_eq_dec (fst p)
                (Spec.base_schema.sch_fks D) with
        | Some _ => None
        | None => Some (qce_fk_clause_not_target (fst p))
        end) (Spec.rel_query.q_fks Q)
    end end end end end.

  (* ---------------------------------------------------------------- *)
  (* 2. Each block's frozen instance (Instance.validateNoTalg).        *)
  (* ---------------------------------------------------------------- *)

  (* What Instance.type hands to Term.type for the frozen instance of
     b on S: S's typeside, external types, entities, attributes and
     foreign keys, and b's generators and labelled nulls. *)
  Definition q_frozen_decls (S : SCH1) (b : BLK)
    : Spec.base_term_type.term_decls Ty En1 Sym Fk1 Att1 V V Cls :=
    Spec.base_term_type.Build_term_decls
      (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S)) src_java_tys
      (Spec.base_schema.sch_ens S) (Spec.base_schema.sch_atts S)
      (Spec.base_schema.sch_fks S)
      (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b))
      (Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b)).

  (* The sort of a term of the frozen instance of b.  CQL: Frozen's
     Instance.type, Term.type with two empty contexts. *)
  Definition q_frozen_type (S : SCH1) (b : BLK) (t : qtm)
    : Spec.base_term_type.type_result V Ty En1 Sym Fk1 Att1 V V Obj Cls :=
    Spec.base_term_type.term_type obj_test (q_frozen_decls S b) [] []
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      V_eq_dec V_eq_dec t.

  Definition q_block_eq_check (S : SCH1) (b : BLK) (e : qeq)
    : option q_block_error :=
    match q_frozen_type S b (Spec.base_instance.ieq_lhs e) with
    | Spec.base_term_type.type_bad w r =>
        Some (qbe_eq_side e Spec.base_transform_check.tside_lhs w r)
    | Spec.base_term_type.type_ok sl =>
        match q_frozen_type S b (Spec.base_instance.ieq_rhs e) with
        | Spec.base_term_type.type_bad w r =>
            Some (qbe_eq_side e Spec.base_transform_check.tside_rhs w r)
        | Spec.base_term_type.type_ok sr =>
            if Spec.base_term_type.sort_eqb Ty_eq_dec En1_eq_dec sl sr
            then None else Some (qbe_eq_sorts e sl sr)
        end
    end.

  (* The generators in order, then the labelled nulls in order, then
     the WHERE equations in order. *)
  Definition q_block_check (S : SCH1) (b : BLK) : option q_block_error :=
    match eqc_first (fun (p : V * En1) =>
            if Spec.base_term_type.mem_dec En1_eq_dec (snd p)
                 (Spec.base_schema.sch_ens S)
            then None else Some (qbe_gen_entity (fst p) (snd p)))
          (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b)) with
    | Some err => Some err
    | None =>
    match eqc_first (fun (p : V * Ty) =>
            if Spec.base_term_type.mem_dec Ty_eq_dec (snd p)
                 (Spec.base_sig.sig_sorts
                    (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S)))
            then None else Some (qbe_sk_type (fst p) (snd p)))
          (Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b)) with
    | Some err => Some err
    | None => eqc_first (q_block_eq_check S b) (Spec.rel_query.qb_where b)
    end end.


  (* Over the entries of the query's block list in order; each entity's
     block is its first entry (q_block_of). *)
  Definition q_blocks_check (Q : QRY) : option eqc_error :=
    eqc_first (fun (p : En2 * BLK) =>
        match Spec.rel_query.q_block_of En2_eq_dec Q (fst p) with
        | None => None   (* cannot happen: fst p is a key of the list *)
        | Some b =>
            match q_block_check (Spec.rel_query.q_src Q) b with
            | Some err => Some (qce_block (fst p) err)
            | None => None
            end
        end) (Spec.rel_query.q_ens Q).

  (* ---------------------------------------------------------------- *)
  (* 3. and 4c. Each foreign key's transform (Transform.validate).     *)
  (* ---------------------------------------------------------------- *)

  (* The sort of a term of the target frozen instance of T.  CQL:
     dst().type. *)
  Definition q_tf_dst_type (T : TF) (u : qtm)
    : Spec.base_term_type.type_result V Ty En1 Sym Fk1 Att1 V V Obj Cls :=
    Spec.base_transform_check.tfc_dst_type src_java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      V_eq_dec V_eq_dec T u.

  (* Each source generator in order: it has an image, and the image has
     the sort of the generator's entity. *)
  Definition q_tf_gens_check (T : TF) : option q_fk_error :=
    eqc_first (fun (p : V * En1) =>
        match Spec.base_term_type.assoc_lookup V_eq_dec (fst p)
                (Spec.base_transform.tf_gens T) with
        | None => Some (qfe_gen_no_image (fst p) (snd p))
        | Some u =>
            match q_tf_dst_type T u with
            | Spec.base_term_type.type_bad w r =>
                Some (qfe_gen_image_fault (fst p) u w r)
            | Spec.base_term_type.type_ok s =>
                if Spec.base_term_type.sort_eqb Ty_eq_dec En1_eq_dec s
                     (Spec.base_term_type.s_en (snd p))
                then None else Some (qfe_gen_image_sort (fst p) s (snd p))
            end
        end) (Spec.base_instance.inst_gens (Spec.base_transform.tf_src T)).

  (* The same for each source labelled null and its type. *)
  Definition q_tf_sks_check (T : TF) : option q_fk_error :=
    eqc_first (fun (p : V * Ty) =>
        match Spec.base_term_type.assoc_lookup V_eq_dec (fst p)
                (Spec.base_transform.tf_sks T) with
        | None => Some (qfe_sk_no_image (fst p) (snd p))
        | Some u =>
            match q_tf_dst_type T u with
            | Spec.base_term_type.type_bad w r =>
                Some (qfe_sk_image_fault (fst p) u w r)
            | Spec.base_term_type.type_ok s =>
                if Spec.base_term_type.sort_eqb Ty_eq_dec En1_eq_dec s
                     (Spec.base_term_type.s_ty (snd p))
                then None else Some (qfe_sk_image_sort (fst p) s (snd p))
            end
        end) (Spec.base_instance.inst_sks (Spec.base_transform.tf_src T)).

  (* Transform.validate(dv) on the transform of the target foreign key
     k: build it, check the images, then the source equations (pass 1
     always, pass 2 with the decider of k's source entity's block unless
     dv is true). *)
  Definition q_fk_check (dv : bool) (Q : QRY) (k : Fk2) : option q_fk_error :=
    match Spec.rel_query.q_fk_transform En2_eq_dec Fk2_eq_dec Q k with
    | inr m => Some (qfe_missing m)
    | inl T =>
        match q_tf_gens_check T with
        | Some err => Some err
        | None =>
        match q_tf_sks_check T with
        | Some err => Some err
        | None =>
        match Spec.base_term_type.assoc_lookup Fk2_eq_dec k
                (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q)) with
        | None => Some (qfe_missing (Spec.rel_query.qm_not_fk k))
            (* cannot happen: q_fk_transform found k *)
        | Some (e1, _) =>
            match Spec.base_transform_check.tf_eqs_check src_java_tys obj_test
                    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
                    Att1_eq_dec V_eq_dec V_eq_dec V_eq_dec V_eq_dec
                    dv (q_dp e1 (Spec.base_transform.tf_dst T)) T with
            | Spec.base_transform_check.tfc_bad err => Some (qfe_eqs err)
            | _ => None
            end
        end end end
    end.

  (* Step 3: over the query's foreign-key clauses in order, each with
     its own switch fk_dv k. *)
  Definition q_fks_built (fk_dv : Fk2 -> bool) (Q : QRY) : option eqc_error :=
    eqc_first (fun (p : Fk2 * Spec.rel_query.q_fk V Ty Sym Fk1 Att1 Obj) =>
        match q_fk_check (fk_dv (fst p)) Q (fst p) with
        | Some err => Some (qce_fk (fst p) err)
        | None => None
        end) (Spec.rel_query.q_fks Q).

  (* Step 4c: the same with the decider part on. *)
  Definition q_fks_again (Q : QRY) : option eqc_error :=
    eqc_first (fun (p : Fk2 * Spec.rel_query.q_fk V Ty Sym Fk1 Att1 Obj) =>
        match q_fk_check false Q (fst p) with
        | Some err => Some (qce_fk_again (fst p) err)
        | None => None
        end) (Spec.rel_query.q_fks Q).

  (* ---------------------------------------------------------------- *)
  (* 4a. Return terms.                                                 *)
  (* ---------------------------------------------------------------- *)

  (* For the return clause of a: the target attribute's entity, its
     block, then the sort of the return term in that block's frozen
     instance (computed, not compared). *)
  Definition q_att_check (Q : QRY) (a : Att2) : option eqc_error :=
    match Spec.base_term_type.assoc_lookup Att2_eq_dec a
            (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q)) with
    | None => Some (qce_att_missing a (qcf_att_not_target a))
    | Some (e, _) =>
        match Spec.rel_query.q_att_of Att2_eq_dec Q a with
        | None => Some (qce_att_missing a (qcf_no_return a))
        | Some t =>
            match Spec.rel_query.q_block_of En2_eq_dec Q e with
            | None => Some (qce_att_missing a (qcf_no_block e))
            | Some b =>
                match q_frozen_type (Spec.rel_query.q_src Q) b t with
                | Spec.base_term_type.type_bad w r => Some (qce_att_type a w r)
                | Spec.base_term_type.type_ok _ => None
                end
            end
        end
    end.

  Definition q_atts_check (Q : QRY) : option eqc_error :=
    eqc_first (fun (p : Att2 * qtm) => q_att_check Q (fst p))
      (Spec.rel_query.q_atts Q).

  (* ---------------------------------------------------------------- *)
  (* 4b. Target equations (transT, transP, compose).                   *)
  (* ---------------------------------------------------------------- *)

  Definition eqc_empty_eq_dec (x y : Empty_set) : {x = y} + {x <> y} :=
    match x with end.

  (* The sort of a side of a target equation, in the context of its one
     entity variable.  CQL: dst.type(eq.first, side), Term.type over T
     with no generators and no labelled nulls. *)
  Definition q_dst_type (Q : QRY) (e : teq) (t : ttm)
    : Spec.base_term_type.type_result V Ty En2 Sym Fk2 Att2
        Empty_set Empty_set Obj Cls :=
    let D := Spec.rel_query.q_dst Q in
    Spec.base_term_type.term_type obj_test
      (Spec.base_term_type.Build_term_decls
         (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts D)) dst_java_tys
         (Spec.base_schema.sch_ens D) (Spec.base_schema.sch_atts D)
         (Spec.base_schema.sch_fks D) [] [])
      [] [(Spec.base_schema.sch_eq_var e, Spec.base_schema.sch_eq_en e)]
      V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      eqc_empty_eq_dec eqc_empty_eq_dec t.

  (* transP on a path: the foreign keys from the outside in.  None for a
     term that is not a path (CQL: "Anomaly: please report"). *)
  Fixpoint q_path (t : ttm) : option (list Fk2) :=
    match t with
    | Spec.base_term.t_var _ => Some []
    | Spec.base_term.t_gen _ => Some []
    | Spec.base_term.t_fk k a =>
        match q_path a with
        | Some l => Some (k :: l)
        | None => None
        end
    | _ => None
    end.

  (* compose(l, en): the transforms of the foreign keys of l, in the
     order they are applied.  The empty path needs the block of en
     (the identity on it); otherwise the target foreign key l0, then the
     rest from l0's source entity, then l0's transform. *)
  Fixpoint q_compose (Q : QRY) (l : list Fk2) (en : En2)
    : list (Fk2 * TF) + q_carry_fail :=
    match l with
    | [] =>
        match Spec.rel_query.q_block_of En2_eq_dec Q en with
        | Some _ => inl []
        | None => inr (qcf_no_block en)
        end
    | k :: l' =>
        match Spec.base_term_type.assoc_lookup Fk2_eq_dec k
                (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q)) with
        | None => inr (qcf_no_transform k (Spec.rel_query.qm_not_fk k))
        | Some (e1, _) =>
            match q_compose Q l' e1 with
            | inr f => inr f
            | inl ts =>
                match Spec.rel_query.q_fk_transform En2_eq_dec Fk2_eq_dec Q k with
                | inr m => inr (qcf_no_transform k m)
                | inl T => inl ((k, T) :: ts)
                end
            end
        end
    end.

  (* trans of a composite: apply each transform in turn. *)
  Fixpoint q_apply (ts : list (Fk2 * TF)) (t : qtm) : qtm + q_carry_fail :=
    match ts with
    | [] => inl t
    | (k, T) :: ts' =>
        match Spec.base_transform.tf_apply V_eq_dec V_eq_dec T t with
        | inr m => inr (qcf_image k m)
        | inl t' => q_apply ts' t'
        end
    end.

  (* transP(side, u, en): carry the term u of the block of en along the
     path side. *)
  Definition q_carry (Q : QRY) (side_t : ttm) (u : qtm) (en : En2)
    : qtm + q_carry_fail :=
    match q_path side_t with
    | None => inr qcf_anomaly
    | Some l =>
        match q_compose Q l en with
        | inr f => inr f
        | inl ts => q_apply ts u
        end
    end.

  (* transT: carry a type-sorted side of a target equation to a term of
     the source.  An attribute a applied to a path p becomes a's return
     term carried along p, starting from a's entity. *)
  Fixpoint q_transT (Q : QRY) (t : ttm) {struct t} : qtm + q_carry_fail :=
    match t with
    | Spec.base_term.t_obj o ty => inl (Spec.base_term.t_obj o ty)
    | Spec.base_term.t_sym f args =>
        let fix go (l : list ttm) : list qtm + q_carry_fail :=
          match l with
          | [] => inl []
          | x :: l' =>
              match q_transT Q x with
              | inr err => inr err
              | inl y =>
                  match go l' with
                  | inr err => inr err
                  | inl ys => inl (y :: ys)
                  end
              end
          end in
        match go args with
        | inr err => inr err
        | inl ys => inl (Spec.base_term.t_sym f ys)
        end
    | Spec.base_term.t_att a arg =>
        match Spec.rel_query.q_att_of Att2_eq_dec Q a with
        | None => inr (qcf_no_return a)
        | Some ret =>
            match Spec.base_term_type.assoc_lookup Att2_eq_dec a
                    (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q)) with
            | None => inr (qcf_att_not_target a)
            | Some (en, _) => q_carry Q arg ret en
            end
        end
    | Spec.base_term.t_sk s => match s with end
    | _ => inr qcf_anomaly
    end.

  (* Ask the decider of the block of en whether l = r. *)
  Definition q_teq_ask (Q : QRY) (e : teq) (start : option V) (l r : qtm)
    : option eqc_error :=
    let en := Spec.base_schema.sch_eq_en e in
    match Spec.rel_query.q_block_of En2_eq_dec Q en with
    | None => Some (qce_teq_no_block e en)
    | Some b =>
        match Spec.base_decide.ask
                (q_dp en (Spec.rel_query.qb_frozen (Spec.rel_query.q_src Q) b))
                [] l r with
        | Spec.base_decide.d_equal => None
        | Spec.base_decide.d_not_equal => Some (qce_teq_not_provable e start l r)
        | Spec.base_decide.d_undecided why =>
            Some (qce_teq_undecided e start l r why)
        end
    end.

  (* One target equation, entity-sorted, at the generator u of the
     block of its sort r. *)
  Definition q_teq_at (Q : QRY) (e : teq) (r : En2) (u : V) : option eqc_error :=
    match q_carry Q (Spec.base_schema.sch_eq_lhs e) (Spec.base_term.t_gen u) r with
    | inr f =>
        Some (qce_teq_carry e (Some u) Spec.base_transform_check.tside_lhs f)
    | inl l =>
        match q_carry Q (Spec.base_schema.sch_eq_rhs e) (Spec.base_term.t_gen u) r with
        | inr f =>
            Some (qce_teq_carry e (Some u) Spec.base_transform_check.tside_rhs f)
        | inl r' => q_teq_ask Q e (Some u) l r'
        end
    end.

  (* One target equation: the sort of its left side only, then the
     type-sorted or the entity-sorted case. *)
  Definition q_teq_check (Q : QRY) (e : teq) : option eqc_error :=
    match q_dst_type Q e (Spec.base_schema.sch_eq_lhs e) with
    | Spec.base_term_type.type_bad w r => Some (qce_teq_type e w r)
    | Spec.base_term_type.type_ok (Spec.base_term_type.s_ty _) =>
        match q_transT Q (Spec.base_schema.sch_eq_lhs e) with
        | inr f => Some (qce_teq_carry e None Spec.base_transform_check.tside_lhs f)
        | inl l =>
            match q_transT Q (Spec.base_schema.sch_eq_rhs e) with
            | inr f =>
                Some (qce_teq_carry e None Spec.base_transform_check.tside_rhs f)
            | inl r => q_teq_ask Q e None l r
            end
        end
    | Spec.base_term_type.type_ok (Spec.base_term_type.s_en r) =>
        match Spec.rel_query.q_block_of En2_eq_dec Q r with
        | None => Some (qce_teq_no_block e r)
        | Some br =>
            eqc_first (fun (p : V * En1) => q_teq_at Q e r (fst p))
              (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from br))
        end
    end.

  Definition q_teqs_check (Q : QRY) : option eqc_error :=
    eqc_first (q_teq_check Q)
      (Spec.base_schema.sch_eqs (Spec.rel_query.q_dst Q)).

  (* ---------------------------------------------------------------- *)
  (* The whole check.                                                  *)
  (* ---------------------------------------------------------------- *)

  (* fk_dv k: the value of dont_validate_unsafe on the clause of k.
     q_dv: the query-level value. *)
  Definition eval_query_check (fk_dv : Fk2 -> bool) (q_dv : bool) (Q : QRY)
    : eqc_result :=
    match q_totality Q with
    | Some err => eqc_bad err
    | None =>
    match q_blocks_check Q with
    | Some err => eqc_bad err
    | None =>
    match q_fks_built fk_dv Q with
    | Some err => eqc_bad err
    | None =>
    if q_dv then eqc_skipped else
    match q_atts_check Q with
    | Some err => eqc_bad err
    | None =>
    match q_teqs_check Q with
    | Some err => eqc_bad err
    | None =>
    match q_fks_again Q with
    | Some err => eqc_bad err
    | None => eqc_ok
    end end end end end end.

  (* ---------------------------------------------------------------- *)
  (* What an accepted query satisfies, as propositions.                *)
  (* ---------------------------------------------------------------- *)

  (* Totality: the blocks, return clauses and foreign-key clauses are
     keyed by exactly the target's entities, attributes and foreign
     keys. *)
  Definition q_total (Q : QRY) : Prop :=
    let D := Spec.rel_query.q_dst Q in
    (forall e, In e (Spec.base_schema.sch_ens D) ->
       Spec.base_term_type.has_key (Spec.rel_query.q_ens Q) e)
    /\ (forall e, Spec.base_term_type.has_key (Spec.rel_query.q_ens Q) e ->
          In e (Spec.base_schema.sch_ens D))
    /\ (forall a, Spec.base_term_type.has_key (Spec.base_schema.sch_atts D) a ->
          Spec.base_term_type.has_key (Spec.rel_query.q_atts Q) a)
    /\ (forall a, Spec.base_term_type.has_key (Spec.rel_query.q_atts Q) a ->
          Spec.base_term_type.has_key (Spec.base_schema.sch_atts D) a)
    /\ (forall k, Spec.base_term_type.has_key (Spec.base_schema.sch_fks D) k ->
          Spec.base_term_type.has_key (Spec.rel_query.q_fks Q) k)
    /\ (forall k, Spec.base_term_type.has_key (Spec.rel_query.q_fks Q) k ->
          Spec.base_term_type.has_key (Spec.base_schema.sch_fks D) k).

  (* Each block's frozen instance is well sorted: its generators'
     entities and labelled nulls' types are declared in S, and both sides
     of each WHERE equation have one sort. *)
  Definition q_blocks_sorted (Q : QRY) : Prop :=
    let S := Spec.rel_query.q_src Q in
    forall e b, Spec.rel_query.q_block_of En2_eq_dec Q e = Some b ->
      (forall x en, In (x, en) (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b)) ->
         In en (Spec.base_schema.sch_ens S))
      /\ (forall x ty, In (x, ty) (Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b)) ->
            In ty (Spec.base_sig.sig_sorts
                     (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S))))
      /\ (forall w, In w (Spec.rel_query.qb_where b) ->
            exists s, q_frozen_type S b (Spec.base_instance.ieq_lhs w)
                        = Spec.base_term_type.type_ok s
                   /\ q_frozen_type S b (Spec.base_instance.ieq_rhs w)
                        = Spec.base_term_type.type_ok s).

  (* The transform of the target foreign key k: e1 -> e2 exists, each
     source generator and labelled null has an image of the right sort,
     and the source equations pass tf_eqs_check with switch dv and the
     decider of e1's block. *)
  Definition q_fk_valid (dv : bool) (Q : QRY) (k : Fk2) : Prop :=
    forall e1 e2,
      Spec.base_term_type.assoc_lookup Fk2_eq_dec k
        (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q)) = Some (e1, e2) ->
      exists T,
        Spec.rel_query.q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl T
        /\ (forall x en,
              In (x, en) (Spec.base_instance.inst_gens (Spec.base_transform.tf_src T)) ->
              exists u, Spec.base_term_type.assoc_lookup V_eq_dec x
                          (Spec.base_transform.tf_gens T) = Some u
                     /\ q_tf_dst_type T u
                          = Spec.base_term_type.type_ok (Spec.base_term_type.s_en en))
        /\ (forall x ty,
              In (x, ty) (Spec.base_instance.inst_sks (Spec.base_transform.tf_src T)) ->
              exists u, Spec.base_term_type.assoc_lookup V_eq_dec x
                          (Spec.base_transform.tf_sks T) = Some u
                     /\ q_tf_dst_type T u
                          = Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty))
        /\ Spec.base_transform_check.tf_eqs_check src_java_tys obj_test
             V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
             V_eq_dec V_eq_dec V_eq_dec V_eq_dec
             dv (q_dp e1 (Spec.base_transform.tf_dst T)) T
           = (if dv then Spec.base_transform_check.tfc_types_only
              else Spec.base_transform_check.tfc_ok).

  (* Each return term has a sort in the frozen instance of the block of
     its attribute's entity. *)
  Definition q_returns_sorted (Q : QRY) : Prop :=
    forall a t e ty,
      Spec.rel_query.q_att_of Att2_eq_dec Q a = Some t ->
      Spec.base_term_type.assoc_lookup Att2_eq_dec a
        (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q)) = Some (e, ty) ->
      exists b s, Spec.rel_query.q_block_of En2_eq_dec Q e = Some b
               /\ q_frozen_type (Spec.rel_query.q_src Q) b t
                    = Spec.base_term_type.type_ok s.

  (* The decider of the block of en answers "equal" on l = r. *)
  Definition q_block_proves (Q : QRY) (en : En2) (l r : qtm) : Prop :=
    exists b, Spec.rel_query.q_block_of En2_eq_dec Q en = Some b
           /\ Spec.base_decide.ask
                (q_dp en (Spec.rel_query.qb_frozen (Spec.rel_query.q_src Q) b))
                [] l r = Spec.base_decide.d_equal.

  (* A target equation is respected: its left side has a sort; if a
     type, both sides carry over and the block of its entity proves
     them equal; if an entity r, then at each generator of r's block
     both sides carry over and are proved equal there. *)
  Definition q_teq_respected (Q : QRY) (e : teq) : Prop :=
    let en := Spec.base_schema.sch_eq_en e in
    (exists ty,
       q_dst_type Q e (Spec.base_schema.sch_eq_lhs e)
         = Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty)
       /\ exists l r,
            q_transT Q (Spec.base_schema.sch_eq_lhs e) = inl l
            /\ q_transT Q (Spec.base_schema.sch_eq_rhs e) = inl r
            /\ q_block_proves Q en l r)
    \/
    (exists rn br,
       q_dst_type Q e (Spec.base_schema.sch_eq_lhs e)
         = Spec.base_term_type.type_ok (Spec.base_term_type.s_en rn)
       /\ Spec.rel_query.q_block_of En2_eq_dec Q rn = Some br
       /\ forall u en1,
            In (u, en1) (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from br)) ->
            exists l r,
              q_carry Q (Spec.base_schema.sch_eq_lhs e) (Spec.base_term.t_gen u) rn = inl l
              /\ q_carry Q (Spec.base_schema.sch_eq_rhs e) (Spec.base_term.t_gen u) rn = inl r
              /\ q_block_proves Q en l r).

End EvalQueryCheck.

Arguments q_block_error V Ty En1 Sym Fk1 Att1 Obj Cls : clear implicits.
Arguments q_fk_error V Ty En1 Sym Fk1 Att1 En2 Fk2 Obj Cls : clear implicits.
Arguments q_carry_fail V En2 Fk2 Att2 : clear implicits.
Arguments eqc_error V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : clear implicits.
Arguments eqc_result V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : clear implicits.
Arguments eqc_ok {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls}.
Arguments eqc_skipped {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls}.
Arguments eqc_bad {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls} err.
Arguments eval_query_check {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  src_java_tys dst_java_tys obj_test
  V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv q_dv Q.
Arguments q_total {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} Q.
Arguments q_blocks_sorted {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  src_java_tys obj_test
  V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Q.
Arguments q_fk_valid {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  src_java_tys obj_test
  V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec d_of fuel dv Q k.
Arguments q_returns_sorted {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  src_java_tys obj_test
  V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Att2_eq_dec Q.
Arguments q_teq_respected {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  dst_java_tys obj_test
  V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
  d_of fuel Q e.

(* ------------------------------------------------------------------ *)
(* Statements.                                                         *)
(* ------------------------------------------------------------------ *)

(* With the query-level switch on, the check never answers eqc_ok. *)
Definition eqc_flag_on_not_ok : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (fuel : nat) (fk_dv : Fk2 -> bool)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    eval_query_check src_java_tys dst_java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv true Q
    <> eqc_ok.

(* With the query-level switch off, the check never answers
   eqc_skipped. *)
Definition eqc_flag_off_not_skipped : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (fuel : nat) (fk_dv : Fk2 -> bool)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    eval_query_check src_java_tys dst_java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv false Q
    <> eqc_skipped.

(* Whatever the switches, an accepted query (eqc_ok or eqc_skipped) is
   total, its blocks are well sorted, and each foreign-key clause's
   transform passes Transform.validate with that clause's switch. *)
Definition eqc_accepted_built : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (fuel : nat) (fk_dv : Fk2 -> bool) (q_dv : bool)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    (eval_query_check src_java_tys dst_java_tys obj_test
       V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv q_dv Q = eqc_ok
     \/ eval_query_check src_java_tys dst_java_tys obj_test
          V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
          En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv q_dv Q = eqc_skipped) ->
    q_total Q
    /\ q_blocks_sorted src_java_tys obj_test
         V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Q
    /\ (forall k, Spec.base_term_type.has_key (Spec.rel_query.q_fks Q) k ->
          q_fk_valid src_java_tys obj_test
            V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
            En2_eq_dec Fk2_eq_dec d_of fuel (fk_dv k) Q k).

(* An answer eqc_ok means, besides the above: every return term has a
   sort in its block, every target equation is respected in the sense
   of q_teq_respected, and every foreign-key clause's transform passes
   Transform.validate(false). *)
Definition eqc_ok_validated : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (fuel : nat) (fk_dv : Fk2 -> bool)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    eval_query_check src_java_tys dst_java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv false Q = eqc_ok ->
    q_returns_sorted src_java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Att2_eq_dec Q
    /\ (forall e, In e (Spec.base_schema.sch_eqs (Spec.rel_query.q_dst Q)) ->
          q_teq_respected dst_java_tys obj_test
            V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
            d_of fuel Q e)
    /\ (forall k, Spec.base_term_type.has_key (Spec.rel_query.q_fks Q) k ->
          q_fk_valid src_java_tys obj_test
            V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
            En2_eq_dec Fk2_eq_dec d_of fuel false Q k).

(* Refusals are exact: the check answers eqc_bad only when one of the
   conditions above fails.  Stated for the switch off: an answer other
   than eqc_ok means one of the conditions fails. *)
Definition eqc_ok_complete : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (fuel : nat) (fk_dv : Fk2 -> bool)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    q_total Q ->
    q_blocks_sorted src_java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Q ->
    (forall k, Spec.base_term_type.has_key (Spec.rel_query.q_fks Q) k ->
       q_fk_valid src_java_tys obj_test
         V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec d_of fuel (fk_dv k) Q k) ->
    q_returns_sorted src_java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Att2_eq_dec Q ->
    (forall e, In e (Spec.base_schema.sch_eqs (Spec.rel_query.q_dst Q)) ->
       q_teq_respected dst_java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
         d_of fuel Q e) ->
    (forall k, Spec.base_term_type.has_key (Spec.rel_query.q_fks Q) k ->
       q_fk_valid src_java_tys obj_test
         V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec d_of fuel false Q k) ->
    eval_query_check src_java_tys dst_java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv false Q = eqc_ok.

(* With the query-level switch on, the answer is exact: a query that is
   total, whose blocks are well sorted, and whose every foreign-key
   clause's transform passes Transform.validate with that clause's own
   switch fk_dv k, is answered eqc_skipped.  Together with
   eqc_accepted_built this pins the switch-on answer: steps 1-3 run,
   each clause with its own switch, and nothing after them. *)
Definition eqc_skipped_complete : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (fuel : nat) (fk_dv : Fk2 -> bool)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    q_total Q ->
    q_blocks_sorted src_java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Q ->
    (forall k, Spec.base_term_type.has_key (Spec.rel_query.q_fks Q) k ->
       q_fk_valid src_java_tys obj_test
         V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec d_of fuel (fk_dv k) Q k) ->
    eval_query_check src_java_tys dst_java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel fk_dv true Q = eqc_skipped.
