(* Shared helpers for the examples of piece rel-toquery. Not an example by itself.
   Nothing here is used by the spec.

   Carriers: everything is a string, except the foreign keys and
   attributes of the mapping's SOURCE schema, which are a type K1 left
   open: plain strings, or (entity, name) pairs as CQL keys them (needed
   for CQL's built-in Delta.cql, where T1 and T2 both have attributes
   `first` and `last`). This is the MPg K1 of Examples.delta_inst_kit.
   The query to_query builds then goes from the mapping's target (string
   keys) to its source (K1 keys).

   Contents
   1. to_query instantiated (deciders string_dec / qk_dec).
   2. `frozen Q E` for a target entity E of the query (CQL
      InstExpFrozen.eval0: Q.ens.get(E) read as an instance on Q's
      source), printed in the comparison format by the
      base-talg-simplify kit (cmp_ts).
   3. Input lines for `query Q = toQuery F { options... }`. *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_transform Spec.rel_query Spec.rel_toquery
  Examples.base_saturate_kit Examples.base_talg_kit
  Examples.base_talg_simplify_kit Examples.delta_inst_kit Show.cql_input.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. to_query instantiated *)
Abbreviation QRYg K1 := (query string string string string string string string K1 K1 string).
Abbreviation TQMg K1 := (tq_missing string K1 K1).
Abbreviation QTM := (term string string string string string string string string).
Abbreviation TFS := (transform string string string string string string string string string string string).

Section Generic.
Variable K1 : Type.
Variable K1_dec : forall x y : K1, {x = y} + {x <> y}.
Variable k1_str : K1 -> string.

Definition tqg (v : string) (M : MPg K1) : QRYg K1 + TQMg K1 :=
  to_query string_dec string_dec K1_dec K1_dec v M.

Definition miss_str (m : TQMg K1) : string :=
  match m with
  | tqm_no_en e => "no image for entity " ++ e
  | tqm_no_att a => "no image for attribute " ++ k1_str a
  | tqm_no_fk k => "no image for foreign key " ++ k1_str k
  end.

(* 2. frozen Q E, E a target entity of Q (a source entity of F). *)
Definition tq_frozen (Q : QRYg K1) (e : string) : option IP :=
  match q_block_of string_dec Q e with
  | Some b => Some (qb_frozen (q_src Q) b)
  | None => None
  end.

(* `query Q = toQuery F`, then `instance <name> = frozen Q <E>` for each
   (name, E) in `fr`, each printed by cmp_ts (decider d, fuel, the
   instance's equations in the written order, no options). A refusal of
   to_query is one error line. *)
Definition tq_cmp (v : string) (M : MPg K1) (fr : list (string * string))
    (d : DEC) (fuel : nat) : list string :=
  match tqg v M with
  | inr m => ["error toQuery: " ++ miss_str m]
  | inl Q =>
      flat_map (fun p =>
        match tq_frozen Q (snd p) with
        | Some F => cmp_ts (fst p) d fuel F (written F) []
        | None => ["error frozen: no block for " ++ snd p]
        end) fr
  end.

(* fk transform of the built query, for a source foreign key k of F. *)
Definition tq_fk_tr (v : string) (M : MPg K1) (k : K1) : option TFS :=
  match tqg v M with
  | inl Q => match q_fk_transform string_dec K1_dec Q k with
             | inl T => Some T
             | inr _ => None
             end
  | inr _ => None
  end.
End Generic.

Arguments tqg {K1} _ _ _.
Arguments miss_str {K1} _ _.
Arguments tq_frozen {K1} _ _.
Arguments tq_cmp {K1} _ _ _ _ _ _ _.
Arguments tq_fk_tr {K1} _ _ _ _.

(* string keys / pair keys *)
Definition tq (v : string) (M : MP) : QRYg string + TQMg string := tqg sd v M.
Definition tqq (v : string) (M : MPQ) : QRYg QK + TQMg QK := tqg qk_dec v M.

(* query terms (generators and nulls named by strings) *)
Definition qgen (g : string) : QTM := t_gen _ _ _ _ _ _ _ _ g.
Definition qvar (x : string) : QTM := t_var _ _ _ _ _ _ _ _ x.
Definition qfk (k : string) (t : QTM) : QTM := t_fk _ _ _ _ _ _ _ _ k t.
Definition qatt (a : string) (t : QTM) : QTM := t_att _ _ _ _ _ _ _ _ a t.
Definition qsym (f : string) (xs : list QTM) : QTM := t_sym _ _ _ _ _ _ _ _ f xs.
Definition qobj (o ty : string) : QTM := t_obj _ _ _ _ _ _ _ _ o ty.

(* the expected block {v: en} and fk clause v |-> t *)
Definition eblk (v en : string) := Build_q_block (V:=string) (Ty:=string) (En1:=string)
  (Sym:=string) (Fk1:=string) (Att1:=string) (Obj:=string) [(v, inl en)] [].
Definition eclause (v : string) (t : QTM) := Build_q_fk (V:=string) (Ty:=string)
  (Sym:=string) (Fk1:=string) (Att1:=string) (Obj:=string) [(v, t)] [].

(* 3. Input lines: query NAME = toQuery MAPNAME { options... } *)
Definition toquery_lines (name mname : string) (xs : list cql_extra) : list string :=
  ci_sx ["query"; ci_q name; ci_q "toQuery"; ci_q mname] :: map show_cql_extra xs.

(* instance NAME = frozen Q E *)
Definition frozen_lines (qname : string) (fr : list (string * string)) : list string :=
  map (fun p => ci_sx ["instance"; ci_q (fst p); ci_q "frozen"; ci_q qname; ci_q (snd p)]) fr.

(* printing of a source key (entity, name) as its name *)
Definition shq : shows string string string string QK QK string string string :=
  mk_shows str_id str_id str_id str_id snd snd str_id str_id str_id.

(* 4. Shared inputs. *)

(* 4a. CQL's built-in examples/cql/Delta.cql, lines 1-44 (typeside Ty,
   schemas C and D, mapping F).
   C's attributes are keyed (entity, name). Path-syntax attribute images
   (`last -> last0`) get CQL's variable "_x" (CombinatorParser.mapExpRaw). *)
Definition dl_java : list (string * string) := [("string", "java.lang.String")].
Definition dl_parsers : list (string * string) := [("string", "x => x")].
Definition dl_Ty : TS := mk_ts ["int"; "string"]
  [("100", ([], "int")); ("150", ([], "int")); ("200", ([], "int"));
   ("250", ([], "int")); ("300", ([], "int"))] [].
Definition dl_C : SCHQ := mk_schq dl_Ty ["T1"; "T2"] []
  [(("T1", "ssn"), ("T1", "string")); (("T1", "first"), ("T1", "string")); (("T1", "last"), ("T1", "string"));
   (("T2", "first"), ("T2", "string")); (("T2", "last"), ("T2", "string")); (("T2", "salary"), ("T2", "int"))].
Definition dl_D : SCH := mk_sch dl_Ty ["T"] []
  [("ssn0", ("T", "string")); ("first0", ("T", "string")); ("last0", ("T", "string"));
   ("salary0", ("T", "int"))] [].
Definition dl_F : MPQ := mk_mapq dl_C dl_D [("T1", "T"); ("T2", "T")] []
  [(("T1", "ssn"), ai "x" "T" (satt "ssn0" (svar "x")));
   (("T1", "first"), ai "x" "T" (satt "first0" (svar "x")));
   (("T1", "last"), ai "_x" "T" (satt "last0" (svar "_x")));
   (("T2", "last"), ai "_x" "T" (satt "last0" (svar "_x")));
   (("T2", "salary"), ai "_x" "T" (satt "salary0" (svar "_x")));
   (("T2", "first"), ai "_x" "T" (satt "first0" (svar "_x")))].

(* 4b. CQL's built-in All_Syntax.cql, schema s3 cut down to its entities,
   foreign keys and path equations,
   and mapping m3 (lines 84-104) without its attributes. *)
Definition as_S : SCH := sch0 ["Employee"; "Department"]
  [("manager", ("Employee", "Employee")); ("worksIn", ("Employee", "Department"));
   ("secretary", ("Department", "Employee"))]
  [Build_sch_eq "_" "Employee" (spath "_" ["manager"; "manager"]) (spath "_" ["manager"]);
   Build_sch_eq "_" "Employee" (spath "_" ["manager"; "worksIn"]) (spath "_" ["worksIn"]);
   Build_sch_eq "_" "Department" (spath "_" ["secretary"; "worksIn"]) (svar "_")].
Definition as_m3 : MP := mk_map as_S as_S [("Employee", "Employee"); ("Department", "Department")]
  [("manager", ("Employee", ["manager"; "manager"])); ("worksIn", ("Employee", ["worksIn"]));
   ("secretary", ("Department", ["secretary"]))] [].

(* 4c. Own example: a mapping that is not onto (W, Y have no preimage),
   a foreign key sent to a path of length 2 (k -> g.h), one sent to the
   empty path (l -> identity), and an attribute sent to a term with a
   binary typeside function (n -> lambda x. f(x.p, x.g.h.q)). *)
Definition ow_Ty : TS := mk_ts ["String"]
  [("c", ([], "String")); ("f", (["String"; "String"], "String"))] [].
Definition ow_S : SCH := mk_sch ow_Ty ["A"; "B"]
  [("k", ("A", "B")); ("l", ("A", "A"))] [("n", ("A", "String"))] [].
Definition ow_T : SCH := mk_sch ow_Ty ["X"; "Y"; "Z"; "W"]
  [("g", ("X", "Y")); ("h", ("Y", "Z"))] [("p", ("X", "String")); ("q", ("Z", "String"))] [].
Definition ow_F : MP := mk_map ow_S ow_T [("A", "X"); ("B", "Z")]
  [("k", ("X", ["g"; "h"])); ("l", ("X", []))]
  [("n", ai "x" "X" (sapp "f" [satt "p" (svar "x"); satt "q" (spath "x" ["g"; "h"])]))].
