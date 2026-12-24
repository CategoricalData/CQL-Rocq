(* Shared helpers for the examples of piece rel-query. Not an example by itself.
   Nothing here is used by the spec. All ten carriers are strings.

   Contents
   1. Abbreviations and builders for blocks, clauses and queries.
   2. The cut-down copy of CQL's built-in examples/cql/Query.cql
      (typeside Ty, schemas Source and Target, query Q).
   3. `frozen Q X` as CQL's InstExpFrozen.eval0 reads it: the block of
      X if X is a target entity with a block, else the block CQL keeps
      for a source type X (Query.tys, here q_ty_block "_y_" X).
   4. The comparison format: the frozen instance saturated and printed
      by the base-talg-simplify kit (rows, fks, attribute cells).
   5. Input lines for a query (the s-expression style of
      Show/cql_input.v; that file has no query block, so these lines
      are read by hand against the.cql file). *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_transform Spec.rel_query
  Examples.base_saturate_kit Examples.base_talg_kit
  Examples.base_talg_simplify_kit Show.cql_input.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. Abbreviations and builders *)
Abbreviation QRY := (query string string string string string string string string string string).
Abbreviation QB := (q_block string string string string string string string).
Abbreviation QK := (q_fk string string string string string string).
Abbreviation TF := (transform string string string string string string string string string string string).
Abbreviation QMISS := (q_missing string string).

Definition ent (x e : string) : string * (string + string) := (x, inl e).
Definition tyv (x t : string) : string * (string + string) := (x, inr t).
Definition blk (from : list (string * (string + string))) (wh : list (TM * TM)) : QB :=
  Build_q_block from (map (fun p => ieq (fst p) (snd p)) wh).
Definition clause (gs sks : list (string * TM)) : QK := Build_q_fk gs sks.

(* The spec's functions with string_dec as every decider. *)
Definition blk_of (Q : QRY) (e : string) : option QB := q_block_of sd Q e.
Definition att_of (Q : QRY) (a : string) : option TM := q_att_of sd Q a.
Definition fk_of (Q : QRY) (k : string) : option QK := q_fk_of sd Q k.
Definition fk_tr (Q : QRY) (k : string) : TF + QMISS := q_fk_transform sd sd Q k.

(* 2. Cut-down copy of CQL's examples/cql/Query.cql, lines 1-56: the
   external types String and Bool are plain types here, with the
   constants true and false (CQL's file reads `true` with an external
   parser). Source, Target and Q are as written there. *)
Definition qc_Ty : TS := mk_ts ["String"; "Bool"] [("true", ([], "Bool")); ("false", ([], "Bool"))] [].
Definition qc_Source : SCH := mk_sch qc_Ty ["Man"; "Woman"] []
  [("fav_book_m", ("Man", "String")); ("fav_book_w", ("Woman", "String"));
   ("name_m", ("Man", "String")); ("name_w", ("Woman", "String")); ("paying", ("Man", "Bool"))] [].
Definition qc_Target : SCH := mk_sch qc_Ty ["Male"; "GoodMatch"; "PayingGoodMatch"]
  [("is_a", ("PayingGoodMatch", "GoodMatch")); ("for_man", ("GoodMatch", "Male"))]
  [("man_name", ("Male", "String")); ("woman_name", ("GoodMatch", "String"))] [].
Definition qc_Q : QRY := Build_query qc_Source qc_Target
  [("GoodMatch", blk [ent "m" "Man"; ent "w" "Woman"]
                     [(att "fav_book_m" (gen "m"), att "fav_book_w" (gen "w"))]);
   ("Male", blk [ent "man" "Man"] []);
   ("PayingGoodMatch", blk [ent "man" "Man"; ent "woman" "Woman"]
                     [(att "fav_book_m" (gen "man"), att "fav_book_w" (gen "woman"));
                      (att "paying" (gen "man"), app "true" [])])]
  [("woman_name", att "name_w" (gen "w")); ("man_name", att "name_m" (gen "man"))]
  [("for_man", clause [("man", gen "m")] []);
   ("is_a", clause [("m", gen "man"); ("w", gen "woman")] [])].

(* 3. frozen Q X, as InstExpFrozen.eval0:
     if (Q.ens.containsKey(I)) return Q.ens.get(I); return Q.tys.get(I);
   Q.tys holds, for each source type ty, {"_y_": ty} (Query.java). *)
Definition frozen_exp (Q : QRY) (x : string) : option IP :=
  match blk_of Q x with
  | Some b => Some (qb_frozen (q_src Q) b)
  | None =>
      if existsb (fun t => if string_dec t x then true else false)
           (sig_sorts (ts_sig (sch_ts (q_src Q))))
      then Some (qb_frozen (q_src Q) (q_ty_block "_y_" x))
      else None
  end.

(* 4. The comparison lines: the frozen instance, its equations in the
   written order, congruence decider (CQL's prover auto picks
   congruence for ground equations and no schema or typeside
   equations), fuel 200, the options of the.cql file. *)
Definition frozen_cmp (name : string) (Q : QRY) (x : string) (opts : list (string * string))
    : list string :=
  match frozen_exp Q x with
  | Some F => cmp_ts name dcong 200 F (written F) opts
  | None => ["error frozen: " ++ x ++ " is neither a target entity with a block nor a source type"]
  end.

(* 5. Input lines for a query. *)
Definition qst : TM -> string :=
  show_term (fun s => s) (fun s => s) (fun s => s) (fun s => s) (fun s => s)
            (fun s => s) (fun s => s) (fun s => s).

Definition from_line (e : string) (p : string * (string + string)) : string :=
  match p with
  | (x, inl en) => ci_sx ["from"; ci_q e; ci_q x; ci_q "entity"; ci_q en]
  | (x, inr ty) => ci_sx ["from"; ci_q e; ci_q x; ci_q "type"; ci_q ty]
  end.

(* The block a foreign-key clause sits in: the source entity of the
   foreign key in the target schema; "" when the target has no such
   foreign key (the check then matches the clause in any block). *)
Definition rqk_fk_block (S : SCH) (k : string) : string :=
  match find (fun e => String.eqb (fst e) k) (sch_fks S) with
  | Some (_, (a, _)) => a
  | None => ""
  end.

(* query NAME = literal: SRC -> DST {... }; the two schemas it holds
   are printed too, marked (within "query" NAME). Each foreign-key clause
   prints a (fkclause ENTITY FK) line, so an empty clause `g -> {}` is
   printed too. *)
Definition query_lines (name srcname dstname tsname : string) (xs : list cql_extra) (Q : QRY)
    : list string :=
  List.concat [
    schema_lines str_shows srcname tsname (Some ("query", name)) [] (q_src Q);
    schema_lines str_shows dstname tsname (Some ("query", name)) [] (q_dst Q);
    [ci_sx ["query"; ci_q name; ci_q srcname; ci_q dstname]];
    flat_map (fun eb =>
      ci_sx ["block"; ci_q (fst eb)]
      :: List.app (map (from_line (fst eb)) (qb_from (snd eb)))
           (map (fun w => ci_sx ["where"; ci_q (fst eb); qst (ieq_lhs w); qst (ieq_rhs w)])
              (qb_where (snd eb))))
      (q_ens Q);
    map (fun p => ci_sx ["return"; ci_q (fst p); qst (snd p)]) (q_atts Q);
    flat_map (fun kc =>
      ci_sx ["fkclause"; ci_q (rqk_fk_block (q_dst Q) (fst kc)); ci_q (fst kc)] ::
      List.app
        (map (fun p => ci_sx ["fkgen"; ci_q (fst kc); ci_q (fst p); qst (snd p)]) (qk_gens (snd kc)))
        (map (fun p => ci_sx ["fksk"; ci_q (fst kc); ci_q (fst p); qst (snd p)]) (qk_sks (snd kc))))
      (q_fks Q);
    map show_cql_extra xs ].

(* instance NAME = frozen Q X *)
Definition frozen_line (name qname x : string) : list string :=
  [ci_sx ["instance"; ci_q name; ci_q "frozen"; ci_q qname; ci_q x]].
