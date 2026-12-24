(* Shared helpers for the examples of piece eval-query-id. Not an example by itself.
   Nothing here is used by the spec. All carriers are strings.

   Contents
   1. qid: the spec's query_id with V = string; the three readers with
      string_dec (from Examples.rel_query_kit).
   2. Boolean checks of the three propositions on one schema and a list
      of keys to try (they compute; they are not proofs): for each key,
      the In side when the key is a key of the schema, the not-In side
      otherwise. They take the query as an argument, so the same check
      can be run on programs other than query_id (section 3).
   3. Other programs, to see what the three propositions do and do not
      pin down (the "trivial program" question).
   4. The schemas of the examples: cut-down copies of CQL's built-in
      examples (Query.cql, All_Syntax.cql) and small own ones.
   5. Comparison helpers: `frozen Q X` printed with a chosen decider;
      the input line for `query NAME = identity SCH`. *)

From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.rel_query Spec.eval_query_id
  Examples.base_saturate_kit Examples.base_talg_kit
  Examples.base_talg_simplify_kit Examples.rel_query_kit Show.cql_input.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. The piece with strings *)
Definition qid (v : string) (S : SCH) : QRY := Spec.eval_query_id.query_id v S.
Definition qblk (v e : string) : QB := Spec.eval_query_id.query_id_block v e.
Definition qatt (v a : string) : TM := Spec.eval_query_id.query_id_att v a.
Definition qfk (v k : string) : QK := Spec.eval_query_id.query_id_fk v k.

(* 2. Boolean checks *)
Definition smem (x : string) (l : list string) : bool :=
  existsb (fun y => if string_dec x y then true else false) l.

Definition tm_eqb (t u : TM) : bool :=
  Spec.base_term.term_eqb string_dec string_dec string_dec string_dec string_dec
    string_dec string_dec string_dec t u.

Definition pair_tm_eqb (p q : string * TM) : bool :=
  (if string_dec (fst p) (fst q) then true else false) && tm_eqb (snd p) (snd q).

Fixpoint list_eqb {A : Type} (f : A -> A -> bool) (l m : list A) : bool :=
  match l, m with
  | [], [] => true
  | x :: l', y :: m' => f x y && list_eqb f l' m'
  | _, _ => false
  end.

Definition from_eqb (p q : string * (string + string)) : bool :=
  (if string_dec (fst p) (fst q) then true else false) &&
  match snd p, snd q with
  | inl a, inl b => if string_dec a b then true else false
  | inr a, inr b => if string_dec a b then true else false
  | _, _ => false
  end.

Definition blk_eqb (b c : QB) : bool :=
  list_eqb from_eqb (qb_from b) (qb_from c) &&
  list_eqb (fun e f => tm_eqb (ieq_lhs e) (ieq_lhs f) && tm_eqb (ieq_rhs e) (ieq_rhs f))
    (qb_where b) (qb_where c).

Definition qk_eqb (c d : QK) : bool :=
  list_eqb pair_tm_eqb (qk_gens c) (qk_gens d) && list_eqb pair_tm_eqb (qk_sks c) (qk_sks d).

Definition opt_eqb {A : Type} (f : A -> A -> bool) (x y : option A) : bool :=
  match x, y with
  | Some a, Some b => f a b
  | None, None => true
  | _, _ => false
  end.

(* query_id_block_of on S, at each key of ks *)
Definition chk_block (v : string) (S : SCH) (Q : QRY) (ks : list string) : bool :=
  forallb (fun e =>
    if smem e (sch_ens S) then opt_eqb blk_eqb (blk_of Q e) (Some (qblk v e))
    else opt_eqb blk_eqb (blk_of Q e) None) ks.

(* query_id_att_of on S, at each key of ks *)
Definition chk_att (v : string) (S : SCH) (Q : QRY) (ks : list string) : bool :=
  forallb (fun a =>
    if smem a (map fst (sch_atts S)) then opt_eqb tm_eqb (att_of Q a) (Some (qatt v a))
    else opt_eqb tm_eqb (att_of Q a) None) ks.

(* query_id_fk_of on S, at each key of ks *)
Definition chk_fk (v : string) (S : SCH) (Q : QRY) (ks : list string) : bool :=
  forallb (fun k =>
    if smem k (map fst (sch_fks S)) then opt_eqb qk_eqb (fk_of Q k) (Some (qfk v k))
    else opt_eqb qk_eqb (fk_of Q k) None) ks.

(* The keys to try on S: every entity, attribute and foreign key name of
   S, plus the given outsiders, all tried in all three readers (an
   entity name is also tried as an attribute and as a foreign key). *)
Definition keys (S : SCH) (outsiders : list string) : list string :=
  sch_ens S ++ map fst (sch_atts S) ++ map fst (sch_fks S) ++ outsiders.

Definition chk_all (v : string) (S : SCH) (Q : QRY) (outsiders : list string) : bool :=
  let ks := keys S outsiders in
  chk_block v S Q ks && chk_att v S Q ks && chk_fk v S Q ks.

(* 3. Other programs *)
(* (a) the right lookups, but source and target replaced by another
       schema (the three propositions never read q_src or q_dst). *)
Definition prog_wrong_sides (v : string) (S S' : SCH) : QRY :=
  let Q := qid v S in Build_query S' S' (q_ens Q) (q_atts Q) (q_fks Q).
(* (b) every entry listed twice, in reverse order. *)
Definition prog_dup_rev (v : string) (S : SCH) : QRY :=
  let Q := qid v S in
  Build_query S S (rev (q_ens Q) ++ q_ens Q) (rev (q_atts Q) ++ q_atts Q)
    (rev (q_fks Q) ++ q_fks Q).
(* (c) attributes ignored. *)
Definition prog_no_atts (v : string) (S : SCH) : QRY :=
  let Q := qid v S in Build_query S S (q_ens Q) [] (q_fks Q).
(* (d) a block that binds its variable to the wrong entity: the first
       entity for every key. *)
Definition prog_wrong_sort (v : string) (S : SCH) : QRY :=
  let Q := qid v S in
  let e0 := hd "" (sch_ens S) in
  Build_query S S (map (fun e => (e, qblk v e0)) (sch_ens S)) (q_atts Q) (q_fks Q).
(* (e) an extra key that is not in the schema. *)
Definition prog_extra_key (v : string) (S : SCH) : QRY :=
  let Q := qid v S in
  Build_query S S (q_ens Q ++ [("Extra", qblk v "Extra")]) (q_atts Q) (q_fks Q).

(* 4. Schemas *)
(* Query.cql (built-in), cut down as in rel_query_kit: qc_Ty, qc_Source,
   qc_Target are reused from there. *)

(* All_Syntax.cql (built-in), lines 24-43 and 52-75, cut down: typeside
   ty4 with types String, Nat and the constant zero (external types,
   functions and equations left out); schema s3 with its three path
   equations and four attributes (the import of s1, the observation
   equation and the options left out). *)
Definition as_ty4 : TS := mk_ts ["String"; "Nat"] [("zero", ([], "Nat"))] [].
Definition as_s3 : SCH := mk_sch as_ty4 ["Employee"; "Department"]
  [("manager", ("Employee", "Employee")); ("worksIn", ("Employee", "Department"));
   ("secretary", ("Department", "Employee"))]
  [("ename", ("Employee", "String")); ("age", ("Employee", "Nat"));
   ("cummulative_age", ("Employee", "Nat")); ("dname", ("Department", "String"))]
  [seq "x" "Employee" (spath "x" ["manager"; "manager"]) (spath "x" ["manager"]);
   seq "x" "Employee" (spath "x" ["manager"; "worksIn"]) (spath "x" ["worksIn"]);
   seq "x" "Department" (spath "x" ["secretary"; "worksIn"]) (spath "x" [])].

(* All_Syntax.cql line 23 and 50: typeside ty1 = empty, schema s1 =
   empty: ty1. *)
Definition as_ty1 : TS := mk_ts [] [] [].
Definition as_s1 : SCH := mk_sch as_ty1 [] [] [] [].

(* Own: one entity, no attributes, no foreign keys. *)
Definition own_one : SCH := mk_sch ts0 ["A"] [] [] [].
(* Own: one entity with a foreign key to itself, no equation. *)
Definition own_loop : SCH := mk_sch ts0 ["A"] [("f", ("A", "A"))] [] [].
(* Own: repeated keys: entity A twice, attribute a twice (once on A, once
   on B), foreign key f twice with different ends. *)
Definition own_dup : SCH := mk_sch qc_Ty ["A"; "B"; "A"]
  [("f", ("A", "B")); ("f", ("B", "A"))]
  [("a", ("A", "String")); ("a", ("B", "Bool"))] [].
(* Own, ill-formed: an attribute and a foreign key whose source entity is
   not an entity of the schema; a foreign key whose target is not one
   either; an attribute of a type the typeside does not have. *)
Definition own_dangling : SCH := mk_sch qc_Ty ["A"]
  [("g", ("Ghost", "A")); ("h", ("A", "Ghost"))]
  [("b", ("Ghost", "String")); ("c", ("A", "NoSuchType"))] [].
(* Own: a name used for an entity, an attribute and a foreign key at
   once (the three maps are separate). *)
Definition own_samename : SCH := mk_sch qc_Ty ["x"; "y"] [("x", ("x", "y"))]
  [("x", ("y", "String"))] [].

(* 5. Comparison helpers *)
(* frozen Q X printed with decider d (rel_query_kit.frozen_cmp fixes the
   congruence decider; a schema with path equations needs another). *)
Definition frozen_cmp_d (name : string) (d : DEC) (Q : QRY) (x : string)
    (opts : list (string * string)) : list string :=
  match frozen_exp Q x with
  | Some F => cmp_ts name d 200 F (written F) opts
  | None => ["error frozen: " ++ x ++ " is neither a target entity with a block nor a source type"]
  end.

(* query NAME = identity SCH: the schemas the query holds are printed
   too, marked (within "query" NAME). These lines are read by hand
   against the.cql file. *)
Definition identity_lines (name schname tsname : string) (Q : QRY) : list string :=
  List.concat [
    schema_lines str_shows schname tsname (Some ("query", name)) [] (q_src Q);
    schema_lines str_shows schname tsname (Some ("query", name)) [] (q_dst Q);
    [ci_sx ["query"; ci_q name; ci_q "identity"; ci_q schname]] ].
