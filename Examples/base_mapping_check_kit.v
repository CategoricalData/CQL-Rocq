(* Shared helpers for the examples and comparison examples of piece
   base-mapping-check. Not an example by itself; the other
   base_mapping_check_*.v files import it. Nothing here is used by the
   spec; nothing here is trusted by it.

   Contents
   1. map_check of Spec/base_mapping_check.v with CQL's encoding (from
      Examples/base_mapping_kit.v): names are strings; a foreign key or an
      attribute is (its entity, name), as CQL's Fk.Fk / Att.Att.
      The path variable is "v", as CQL's  String v = ("v").
   2. A printer of the answer in the comparison line format:
      "accepted", or "error <what>".
   3. kshows: how the input printer (Show/cql_input.v) prints these
      carriers: a key (entity, name) prints its name, as the.cql writes it.
   4. The typeside of the small comparison examples. *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_mapping_check.
From CqlCoq Require Export Examples.base_mapping_kit.
From CqlCoq Require Export Show.cql_input.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. The check, instantiated.                                         *)
(* ------------------------------------------------------------------ *)

Abbreviation MRES :=
  (map_check_result string string string string K K string K K string string).
Abbreviation MERR :=
  (map_error string string string string K K string K K string string).

(* With external types `java` and path variable `fv`. *)
Definition mchk_with (java : list (string * string)) (fv : string) (M : MAP)
  : MRES :=
  map_check java jtest fv
    string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec pair_dec pair_dec string_dec M.

(* No external types, path variable "v" (CQL's). *)
Definition mchk (M : MAP) : MRES := mchk_with [] "v" M.

Definition okm (r : MRES) : bool := match r with map_ok => true | _ => false end.

(* ------------------------------------------------------------------ *)
(* 2. Printing.                                                        *)
(* ------------------------------------------------------------------ *)

Definition show_key (k : K) : string := fst k ++ "." ++ snd k.

Definition show_fkimg (p : string * list K) : string :=
  fst p ++ ":[" ++ String.concat "." (map snd (snd p)) ++ "]".

Definition show_ai (i : AI) : string :=
  "lambda " ++ ai_var i ++ ":" ++ ai_en i ++ ". " ++ show_stm (ai_term i).

Definition show_merr (e : MERR) : string :=
  match e with
  | mape_en_conflict x was now =>
      "two distinct bindings for entity " ++ x ++ ": " ++ was ++ " and " ++ now
  | mape_fk_conflict k was now =>
      "two distinct bindings for foreign key " ++ show_key k ++ ": "
      ++ show_fkimg was ++ " and " ++ show_fkimg now
  | mape_att_conflict a was now =>
      "two distinct bindings for attribute " ++ show_key a ++ ": "
      ++ show_ai was ++ " and " ++ show_ai now
  | mape_en_image_not_target x e2 =>
      "the mapping for " ++ x ++ ", namely " ++ e2
      ++ ", does not appear in the target schema"
  | mape_en_not_source x => x ++ " does not appear in the source schema"
  | mape_fk_not_source k => "not a foreign key in source: " ++ show_key k
  | mape_fk_no_source_image k s1 =>
      "foreign key " ++ show_key k ++ ": its source entity " ++ s1
      ++ " has no image"
  | mape_fk_start k g x =>
      "proposed source of foreign key mapping for " ++ show_key k ++ " is "
      ++ g ++ " and not " ++ x ++ " as expected"
  | mape_fk_path k w r =>
      "in foreign key mapping " ++ show_key k ++ ": at " ++ show_stm w ++ ": "
      ++ show_reason r
  | mape_fk_no_target_image k t1 =>
      "foreign key " ++ show_key k ++ ": its target entity " ++ t1
      ++ " has no image"
  | mape_fk_end k got want =>
      "source foreign key " ++ show_key k ++ " maps to a path of sort "
      ++ show_srt got ++ ", not " ++ want ++ " as expected"
  | mape_att_not_source a => show_key a ++ " is not a source attribute"
  | mape_att_no_entity_image a en =>
      "no entity mapping for " ++ en ++ ", required for " ++ show_key a
  | mape_att_var_entity a g x =>
      "in mapping for " ++ show_key a ++ ", the given entity for the variable, "
      ++ g ++ ", is not " ++ x ++ " as expected"
  | mape_att_type_not_in_target a ty =>
      "in mapping for " ++ show_key a ++ ", type " ++ ty
      ++ " does not exist in target typeside"
  | mape_att_term a w r =>
      "in mapping for " ++ show_key a ++ ": at " ++ show_stm w ++ ": "
      ++ show_reason r
  | mape_att_sort a got want =>
      "in mapping for " ++ show_key a ++ ": the term has sort " ++ show_srt got
      ++ ", not " ++ want
  | mape_en_missing x => "source entity " ++ x ++ " has no mapping"
  | mape_att_missing a => "source attribute " ++ show_key a ++ " has no mapping"
  | mape_fk_missing k => "source foreign key " ++ show_key k ++ " has no mapping"
  end.

Definition mshow (r : MRES) : list string :=
  match r with
  | map_ok => ["accepted"]
  | map_bad e => ["error " ++ show_merr e]
  end.

(* ------------------------------------------------------------------ *)
(* 3. Printing the input (Show/cql_input.v).                           *)
(* ------------------------------------------------------------------ *)

Definition kshows : shows string string string string K K string string string :=
  mk_shows str_id str_id str_id str_id (fun k : K => snd k) (fun a : K => snd a)
           str_id str_id str_id.

(* typeside Ty, schemas SRC and TGT over it, mapping NAME: SRC -> TGT. *)
Definition map_input (tsname srcname dstname name : string) (M : MAP)
  : list string :=
  input_of [typeside_block kshows tsname [] (sch_ts (map_src M));
            schema_block kshows srcname tsname [] (map_src M);
            schema_block kshows dstname tsname [] (map_dst M);
            mapping_block kshows kshows name srcname dstname tsname [] M].

(* ------------------------------------------------------------------ *)
(* 4. The typeside of the small comparison examples:                   *)
(*    typeside Ty = literal { types String Int                         *)
(*      constants gecko frog: String  one: Int }                     *)
(* ------------------------------------------------------------------ *)

Definition ty0 : TS :=
  mk_ts ["String"; "Int"] (consts "String" ["gecko"; "frog"] ++ consts "Int" ["one"]) [].
