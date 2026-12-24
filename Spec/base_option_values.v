(* Piece base-option-values: an option's value is read according to the
   option's type, and a value that cannot be read as that type is
   refused.  This holds for the program's top-level `options` block and
   for an expression's own `options` block.
   Here: the type of each of CQL's 106 options (CQL: the reader
   CqlOptions.getFromMap calls for it), the readers (boolean, int, long, float, character, string, and "as written"), reading a
   whole block in written order, the order in which an expression's own
   options are read (for a top-level declaration: timeout, then
   always_reload, then the whole block; for a sub-expression evaluated
   by its parent: always_reload, then the whole block),
   the expression's values laid over the program's, and what the readers
   guarantee.
   Not here: the check that an expression allows an option name
   ("Option not allowed", CqlTyping; piece base-options-allowed), the
   default value of each option (each piece that uses an option names
   its default), what any option's value does, and the parser (the
   value arrives as the bytes the parser gives for it, read here as
   UTF-8 into Java text).
   Sources: CqlOptions, CqlProver,
   CombinatorParser, Util.toMapSafely, Program, CqlEnv, the unit,
   counit, mapping and Sigma expressions, CqlOptionsTest, ProgramTest,
   CqlMultiDriver, Exp, InstExpRaw; JDK 21 Integer, Long, Float,
   FloatingDecimal, Files.readString, String (UTF-8 decoding, length),
   sun.nio.cs.UTF_8, Character, CharacterData, CharacterDataLatin1 and
   CharacterData00 (digit, isDigit, and CharacterData00's X, Y and A
   tables, copied as the text of their Java string literals).*)

From Stdlib Require Import List String Ascii ZArith Bool PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_mapping_eqs.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* CQL's prover names.  CQL: CqlProver.ProverName.                     *)
(* ------------------------------------------------------------------ *)

Inductive ov_prover : Type :=
| pn_auto | pn_monoidal | pn_monoidal_fixed | pn_program | pn_completion
| pn_congruence | pn_fail | pn_free | pn_e | pn_vampire | pn_egglog.

(* The constant's name, as ProverName.valueOf compares it. *)
Definition ov_prover_text (p : ov_prover) : string :=
  match p with
  | pn_auto => "auto"
  | pn_monoidal => "monoidal"
  | pn_monoidal_fixed => "monoidal_fixed"
  | pn_program => "program"
  | pn_completion => "completion"
  | pn_congruence => "congruence"
  | pn_fail => "fail"
  | pn_free => "free"
  | pn_e => "e"
  | pn_vampire => "vampire"
  | pn_egglog => "egglog"
  end.

Definition ov_all_provers : list ov_prover :=
  [pn_auto; pn_monoidal; pn_monoidal_fixed; pn_program; pn_completion;
   pn_congruence; pn_fail; pn_free; pn_e; pn_vampire; pn_egglog].

(* CQL: getDPName = ProverName.valueOf(text): the text must be one of
   the names exactly, letter case included.  None: no such constant. *)
Definition ov_read_prover (s : string) : option ov_prover :=
  find (fun p => String.eqb (ov_prover_text p) s) ov_all_provers.

(* ------------------------------------------------------------------ *)
(* The type of each option: the reader getFromMap calls for it.        *)
(* ------------------------------------------------------------------ *)

Inductive ov_type : Type :=
| ot_bool        (* getBoolean *)
| ot_int         (* getInteger: Integer.parseInt *)
| ot_long        (* getLong: Long.parseLong *)
| ot_float       (* getFloat: Float.parseFloat *)
| ot_char        (* getChar *)
| ot_string      (* getString *)
| ot_prover      (* getDPName *)
| ot_as_written. (* map.get: the text kept as written (completion_precedence) *)

(* CqlOptions.getFromMap, one entry per case, in the order of the
   source.  The type of an option is its reader here, not the type of
   its default (toCoQuery_max_term_size: default 3, read as a boolean). *)
Definition ov_option_types : list (string * ov_type) := [
    ("center_gui_cells", ot_bool);
    ("jdbc_is_hive", ot_bool);
    ("emit_nulls", ot_bool);
    ("csv_import_skolem_nulls", ot_bool);
    ("use_egglog_for_chase", ot_bool);
    ("egglog_path", ot_string);
    ("egglog_bound", ot_int);
    ("egglog_allow_exists_without_unique", ot_bool);
    ("csv_row_sort_order", ot_string);
    ("csv_utf8_bom", ot_bool);
    ("oracle_schema_mode", ot_bool);
    ("jdbc_zero", ot_string);
    ("tinkerpop_host", ot_string);
    ("tinkerpop_port", ot_int);
    ("tinkerpop_graph_name", ot_string);
    ("bitsy_db_path", ot_string);
    ("active_domain", ot_bool);
    ("allow_aggregation_unsafe", ot_bool);
    ("fast_consistency_check", ot_bool);
    ("csv_entity_name", ot_string);
    ("left_bias", ot_bool);
    ("static_timeout", ot_long);
    ("jena_reasoner", ot_string);
    ("allow_sql_import_all_unsafe", ot_bool);
    ("import_sql_direct_prefix", ot_string);
    ("check_warn_instead_of_fail", ot_bool);
    ("sql_constraints_simple", ot_bool);
    ("interpet_as_frozen", ot_bool);
    ("simplify_names", ot_bool);
    ("gui_show_atts", ot_bool);
    ("second_prover", ot_prover);
    ("talg_reduction", ot_int);
    ("prover_simplify_max", ot_int);
    ("jdbc_quote_char", ot_string);
    ("simple_query_entity", ot_string);
    ("check_command_export_file", ot_string);
    ("program_allow_nonconfluence_unsafe", ot_bool);
    ("jdbc_query_export_convert_type", ot_string);
    ("jdbc_no_distinct_unsafe", ot_bool);
    ("jdbc_export_truncate_after", ot_int);
    ("prepend_entity_on_ids", ot_bool);
    ("import_null_on_err_unsafe", ot_bool);
    ("import_missing_is_empty", ot_bool);
    ("import_col_seperator", ot_string);
    ("toCoQuery_max_term_size", ot_bool);
    ("csv_generate_ids", ot_bool);
    ("csv_file_extension", ot_string);
    ("map_nulls_arbitrarily_unsafe", ot_bool);
    ("coproduct_allow_type_collisions_unsafe", ot_bool);
    ("coproduct_allow_entity_collisions_unsafe", ot_bool);
    ("start_ids_at", ot_int);
    ("eval_max_temp_size", ot_int);
    ("eval_reorder_joins", ot_bool);
    ("num_threads", ot_int);
    ("gui_max_table_size", ot_int);
    ("gui_max_graph_size", ot_int);
    ("gui_max_string_size", ot_int);
    ("random_seed", ot_int);
    ("allow_java_eqs_unsafe", ot_bool);
    ("completion_precedence", ot_as_written);
    ("prover", ot_prover);
    ("require_consistency", ot_bool);
    ("timeout", ot_long);
    ("dont_verify_is_appropriate_for_prover_unsafe", ot_bool);
    ("completion_compose", ot_bool);
    ("completion_filter_subsumed", ot_bool);
    ("completion_sort", ot_bool);
    ("completion_syntactic_ac", ot_bool);
    ("dont_validate_unsafe", ot_bool);
    ("static_typing", ot_bool);
    ("always_reload", ot_bool);
    ("csv_escape_char", ot_char);
    ("csv_field_delim_char", ot_char);
    ("id_column_name", ot_string);
    ("csv_quote_char", ot_char);
    ("varchar_length", ot_int);
    ("program_allow_nontermination_unsafe", ot_bool);
    ("eval_join_selectivity", ot_float);
    ("eval_max_plan_depth", ot_int);
    ("eval_use_indices", ot_bool);
    ("gui_rows_to_display", ot_int);
    ("query_remove_redundancy", ot_bool);
    ("eval_approx_sql_unsafe", ot_bool);
    ("eval_use_sql_above", ot_int);
    ("eval_sql_persistent_indices", ot_bool);
    ("jdbc_default_class", ot_string);
    ("jdbc_default_string", ot_string);
    ("interpret_as_algebra", ot_bool);
    ("js_env_name", ot_string);
    ("import_dont_check_closure_unsafe", ot_bool);
    ("gui_sample", ot_bool);
    ("gui_sample_size", ot_int);
    ("maedmax_path", ot_string);
    ("allow_empty_sorts_unsafe", ot_bool);
    ("chase_style", ot_string);
    ("emit_ids", ot_bool);
    ("e_path", ot_string);
    ("vampire_path", ot_string);
    ("completion_unfailing", ot_bool);
    ("prover_allow_fresh_constants", ot_bool);
    ("diverge_limit", ot_int);
    ("diverge_warn", ot_bool);
    ("graal_language", ot_string);
    ("triviality_check_best_effort", ot_bool);
    ("e_use_auto", ot_bool);
    ("is_oracle", ot_bool)
  ]%string.

(* The type of the option named k.  None: k names no option (CQL:
   CqlOption.valueOf(k) throws "No enum constant..."). *)
Definition ov_type_of (k : string) : option ov_type :=
  match find (fun e => String.eqb (fst e) k) ov_option_types with
  | Some (_, t) => Some t
  | None => None
  end.

(* ------------------------------------------------------------------ *)
(* Text helpers.  A string is a list of bytes (Coq ascii, 0..255).     *)
(* ------------------------------------------------------------------ *)

Definition ov_byte (c : ascii) : nat := nat_of_ascii c.

(* Every byte is below 128: the text is plain ASCII. *)
Definition ov_ascii_only (s : string) : bool :=
  forallb (fun c => Nat.ltb (ov_byte c) 128) (list_ascii_of_string s).

Definition ov_is_digit (c : ascii) : bool :=
  andb (Nat.leb 48 (ov_byte c)) (Nat.leb (ov_byte c) 57).

Definition ov_is_hex (c : ascii) : bool :=
  ov_is_digit c
  || (andb (Nat.leb 97 (ov_byte c)) (Nat.leb (ov_byte c) 102))   (* a-f *)
  || (andb (Nat.leb 65 (ov_byte c)) (Nat.leb (ov_byte c) 70)).   (* A-F *)

(* The number written by a list of decimal digit values, most
   significant first. *)
Definition ov_digits_value (ds : list Z) : Z :=
  fold_left (fun acc d => acc * 10 + d) ds 0.

Definition ov_in (c : ascii) (cs : string) : bool :=
  existsb (Ascii.eqb c) (list_ascii_of_string cs).

(* The longest prefix whose bytes satisfy p, and the rest. *)
Fixpoint ov_span (p : ascii -> bool) (l : list ascii)
  : list ascii * list ascii :=
  match l with
  | [] => ([], [])
  | c :: r =>
      if p c then let (a, b) := ov_span p r in (c :: a, b) else ([], l)
  end.

Definition ov_nonempty {A : Type} (l : list A) : bool :=
  match l with [] => false | _ => true end.

(* ------------------------------------------------------------------ *)
(* Java text.  A value's bytes are the UTF-8 bytes of the program file *)
(* (Files.readString and FileReader both decode UTF-8); Java holds the *)
(* decoded text as UTF-16 code units (String's Javadoc: index values  *)
(* refer to char code units).  A unit is a Z in 0..65535.              *)
(* ------------------------------------------------------------------ *)

(* A byte as Java's `int b1 = src[sp++]` sees it: a signed byte. *)
Definition ov_sbyte (c : ascii) : Z :=
  let n := Z.of_nat (nat_of_ascii c) in if n <? 128 then n else n - 256.

(* A byte as a number 0..255. *)
Definition ov_ubyte (c : ascii) : Z := Z.of_nat (nat_of_ascii c).

Definition ov_bytes (s : string) : list Z := map ov_ubyte (list_ascii_of_string s).

(* (char) x: the low 16 bits. *)
Definition ov_to_char (x : Z) : Z := Z.land x 65535.

(* Character.isSurrogate, isSupplementaryCodePoint, highSurrogate,
   lowSurrogate (JDK 21 Character.java). *)
Definition ov_is_surrogate (c : Z) : bool := (55296 <=? c) && (c <? 57343 + 1).
Definition ov_is_supplementary (cp : Z) : bool :=
  (65536 <=? cp) && (cp <? 1114111 + 1).
Definition ov_high_surrogate (cp : Z) : Z :=
  ov_to_char (Z.shiftr cp 10 + (55296 - Z.shiftr 65536 10)).
Definition ov_low_surrogate (cp : Z) : Z :=
  ov_to_char (Z.land cp 1023 + 56320).

(* String.java: isNotContinuation, isMalformed3, isMalformed4, decode2,
   decode3, decode4, on signed bytes, as written there. *)
Definition ov_not_cont (b : Z) : bool := negb (Z.land b 192 =? 128).
Definition ov_malformed3 (b1 b2 b3 : Z) : bool :=
  ((b1 =? -32) && (Z.land b2 224 =? 128))
  || negb (Z.land b2 192 =? 128) || negb (Z.land b3 192 =? 128).
Definition ov_malformed4 (b2 b3 b4 : Z) : bool :=
  negb (Z.land b2 192 =? 128) || negb (Z.land b3 192 =? 128)
  || negb (Z.land b4 192 =? 128).
Definition ov_decode2 (b1 b2 : Z) : Z :=
  ov_to_char (Z.lxor (Z.lxor (Z.shiftl b1 6) b2)
                     (Z.lxor (Z.shiftl (-64) 6) (-128))).
Definition ov_decode3 (b1 b2 b3 : Z) : Z :=
  ov_to_char (Z.lxor (Z.lxor (Z.shiftl b1 12) (Z.shiftl b2 6))
                     (Z.lxor b3 (Z.lxor (Z.lxor (Z.shiftl (-32) 12)
                                                (Z.shiftl (-128) 6)) (-128)))).
Definition ov_decode4 (b1 b2 b3 b4 : Z) : Z :=
  Z.lxor (Z.lxor (Z.lxor (Z.shiftl b1 18) (Z.shiftl b2 12)) (Z.shiftl b3 6))
         (Z.lxor b4 (Z.lxor (Z.lxor (Z.lxor (Z.shiftl (-16) 18)
                                            (Z.shiftl (-128) 12))
                                    (Z.shiftl (-128) 6)) (-128))).

(* String.decodeUTF8_UTF16 with doReplace = false, as reached from
   Files.readString (newStringNoRepl, newStringUTF8NoRepl): every path
   that would put the replacement character throws instead, here None.
   The input is signed bytes; the output is UTF-16 units.  (The Latin-1
   fast path of newStringUTF8NoRepl decodes C2/C3 + continuation with
   the same decode2 and otherwise hands the rest to this loop.) *)
Fixpoint ov_utf8_units (bs : list Z) : option (list Z) :=
  match bs with
  | [] => Some []
  | b1 :: r =>
      if 0 <=? b1 then
        match ov_utf8_units r with Some us => Some (b1 :: us) | None => None end
      else if (Z.shiftr b1 5 =? -2) && negb (Z.land b1 30 =? 0) then
        match r with
        | b2 :: r' =>
            if ov_not_cont b2 then None
            else match ov_utf8_units r' with
                 | Some us => Some (ov_decode2 b1 b2 :: us)
                 | None => None
                 end
        | [] => None
        end
      else if Z.shiftr b1 4 =? -2 then
        match r with
        | b2 :: b3 :: r' =>
            if ov_malformed3 b1 b2 b3 then None
            else if ov_is_surrogate (ov_decode3 b1 b2 b3) then None
            else match ov_utf8_units r' with
                 | Some us => Some (ov_decode3 b1 b2 b3 :: us)
                 | None => None
                 end
        | _ => None
        end
      else if Z.shiftr b1 3 =? -2 then
        match r with
        | b2 :: b3 :: b4 :: r' =>
            if ov_malformed4 b2 b3 b4
               || negb (ov_is_supplementary (ov_decode4 b1 b2 b3 b4))
            then None
            else match ov_utf8_units r' with
                 | Some us =>
                     Some (ov_high_surrogate (ov_decode4 b1 b2 b3 b4)
                           :: ov_low_surrogate (ov_decode4 b1 b2 b3 b4) :: us)
                 | None => None
                 end
        | _ => None
        end
      else None
  end.

(* The Java text of a value's bytes: its UTF-16 units, or None when the
   bytes are not well-formed UTF-8. *)
Definition ov_utf8_decode (s : string) : option (list Z) :=
  ov_utf8_units (map ov_sbyte (list_ascii_of_string s)).

(* ------------------------------------------------------------------ *)
(* Character.digit(char, 10), as the JDK 21 code computes it:          *)
(* CharacterData.of(ch) chooses                                        *)
(* CharacterDataLatin1 for ch >>> 8 == 0 and CharacterData00 for the    *)
(* rest of plane 0 (surrogates included); each has its own digit.       *)
(* ------------------------------------------------------------------ *)

(* CharacterDataLatin1.DIGITS, the whole table, code points 0..255. *)
Definition ov_latin1_digits : list Z := [
    -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1;
    -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1;
    -1; -1; -1; -1; -1; -1; -1; -1;  0;  1;  2;  3;  4;  5;  6;  7;  8;  9; -1; -1;
    -1; -1; -1; -1; -1; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24;
    25; 26; 27; 28; 29; 30; 31; 32; 33; 34; 35; -1; -1; -1; -1; -1; -1; 10; 11; 12;
    13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31; 32;
    33; 34; 35; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1;
    -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1;
    -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1;
    -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1;
    -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1;
    -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1;
    -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1; -1 ].

(* Character.MIN_RADIX, Character.MAX_RADIX, Character.DECIMAL_DIGIT_NUMBER. *)
Definition ov_min_radix : Z := 2.
Definition ov_max_radix : Z := 36.
Definition ov_decimal_digit_number : Z := 9.

(* Array access a[i]: None when i is outside the array (Java would throw
   ArrayIndexOutOfBoundsException; that is not decided here). *)
Definition ov_at (a : list Z) (i : Z) : option Z :=
  if i <? 0 then None else nth_error a (Z.to_nat i).

(* CharacterDataLatin1.digit(ch, radix):
   `int value = DIGITS[ch]; return (value >= 0 && value < radix &&
   radix >= MIN_RADIX && radix <= MAX_RADIX) ? value: -1;` *)
Definition ov_latin1_digit (ch radix : Z) : option Z :=
  match ov_at ov_latin1_digits ch with
  | None => None
  | Some value =>
      Some (if (0 <=? value) && (value <? radix)
               && (ov_min_radix <=? radix) && (radix <=? ov_max_radix)
            then value else -1)
  end.

(* CharacterDataLatin1.isDigit(ch): '0' <= ch && ch <= '9'. *)
Definition ov_latin1_is_digit (ch : Z) : bool := (48 <=? ch) && (ch <=? 57).

(* --- The text of a Java string literal, decoded. ------------------- *)
(* The tables of CharacterData00 are Java string literals written only
   with two kinds of escape: backslash-u and four hexadecimal digits (a
   UTF-16 unit in hexadecimal), and backslash and three octal digits,
   the first 0..3 (a unit in octal, 0..255).  Here they are kept as the
   literal's text (between the double quotes) and decoded by those two
   rules.  Anything else (another escape, a plain character, a
   backslash-u with more than one u, or a backslash-u escape giving a
   backslash, a double quote or a line end, which Java reads
   differently) is not decoded: None. *)

Definition ov_hex_val (c : ascii) : option Z :=
  let n := Z.of_nat (nat_of_ascii c) in
  if (48 <=? n) && (n <=? 57) then Some (n - 48)
  else if (65 <=? n) && (n <=? 70) then Some (n - 55)
  else if (97 <=? n) && (n <=? 102) then Some (n - 87)
  else None.

Definition ov_oct_val (c : ascii) : option Z :=
  let n := Z.of_nat (nat_of_ascii c) in
  if (48 <=? n) && (n <=? 55) then Some (n - 48) else None.

Definition ov_cons_opt (x : Z) (r : option (list Z)) : option (list Z) :=
  match r with Some l => Some (x :: l) | None => None end.

Fixpoint ov_java_literal_units (l : list ascii) : option (list Z) :=
  match l with
  | [] => Some []
  | c :: r =>
      if negb (Z.of_nat (nat_of_ascii c) =? 92) then None   (* not \ *)
      else
        match r with
        | e :: x1 :: x2 :: r1 =>
            if Z.of_nat (nat_of_ascii e) =? 117 then
              (* \u x1 x2 x3 x4 *)
              match r1 with
              | x3 :: x4 :: r2 =>
                  match ov_hex_val x1, ov_hex_val x2, ov_hex_val x3,
                        ov_hex_val x4 with
                  | Some a, Some b, Some c', Some d =>
                      let v := ((a * 16 + b) * 16 + c') * 16 + d in
                      if (v =? 92) || (v =? 34) || (v =? 10) || (v =? 13)
                      then None
                      else ov_cons_opt v (ov_java_literal_units r2)
                  | _, _, _, _ => None
                  end
              | _ => None
              end
            else
              (* \ e x1 x2, three octal digits, e in 0..3 *)
              match ov_oct_val e, ov_oct_val x1, ov_oct_val x2 with
              | Some a, Some b, Some d =>
                  if a <=? 3
                  then ov_cons_opt (a * 64 + b * 8 + d)
                         (ov_java_literal_units r1)
                  else None
              | _, _, _ => None
              end
        | _ => None
        end
  end.

(* Literals joined with +: each literal decoded on its own (an escape never
   runs across two literals), then the units joined. *)
Fixpoint ov_java_literals (ls : list string) : option (list Z) :=
  match ls with
  | [] => Some []
  | s :: r =>
      match ov_java_literal_units (list_ascii_of_string s),
            ov_java_literals r with
      | Some a, Some b => Some (a ++ b)
      | _, _ => None
      end
  end.

Open Scope string_scope.

(* ov_cd00_X_text: CharacterData00.java lines 1113-1269,
   one Coq line per Java line, the text between
   the double quotes copied unchanged. *)
Definition ov_cd00_X_text : list string := [
    "\000\020\040\060\100\120\140\160\200\220\240\260\300\320\340\360\200\u0100";
    "\u0110\u0120\u0130\u0140\u0150\u0160\u0170\u0170\u0180\u0190\u01A0\u01B0\u01C0";
    "\u01D0\u01E0\u01F0\u0200\200\u0210\200\u0220\200\200\u0230\u0240\u0250\u0260";
    "\u0270\u0280\u0290\u02A0\u02B0\u02C0\u02D0\u02B0\u02B0\u02E0\u02F0\u0300\u0310";
    "\u0320\u02B0\u02B0\u0330\u0340\u0350\u0360\u0370\u0380\u0390\u03A0\u02B0\u03B0";
    "\u03C0\u03D0\u03E0\u03F0\u0400\u0410\u0420\u0430\u0440\u0450\u0460\u0470\u0480";
    "\u0490\u04A0\u04B0\u04C0\u04D0\u04E0\u04F0\u0500\u0510\u0520\u0530\u0540\u0550";
    "\u0560\u0570\u0580\u0590\u05A0\u05B0\u05C0\u05D0\u05E0\u05F0\u0600\u0610\u0620";
    "\u0630\u0640\u0650\u0660\u0670\u0680\u0690\u06A0\u06B0\u0680\u06C0\u06D0\u06E0";
    "\u06F0\u0700\u0710\u0720\u0680\u0730\u0740\u0750\u0760\u0770\u0780\u0790\u07A0";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u07B0\u0730\u07C0";
    "\u07D0\u07E0\u0730\u07F0\u0730\u0800\u0810\u0820\u0780\u0780\u0830\u0840\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0850\u0860\u0730\u0730\u0870\u0880\u0890\u08A0\u08B0";
    "\u0730\u08C0\u08D0\u08E0\u08F0\u0730\u0900\u0910\u0920\u0930\u0730\u0940\u0950";
    "\u0960\u0970\u0980\u0730\u0990\u09A0\u09B0\u09C0\u0730\u09D0\u09E0\u09F0\u0A00";
    "\u0A10\u0680\u0A20\u0A30\u0A40\u0A50\u0A60\u0A70\u0730\u0A80\u0730\u0A90\u0AA0";
    "\u0AB0\u0AC0\u0AD0\u0AE0\u0AF0\u0B00\u0B10\u0B20\u0B30\u0B40\u0B20\u0170\u0B50";
    "\200\200\200\200\u0B60\200\200\200\u0B70\u0B80\u0B90\u0BA0\u0BB0\u0BC0\u0BD0";
    "\u0BE0\u0BF0\u0C00\u0C10\u0C20\u0C30\u0C40\u0C50\u0C60\u0C70\u0C80\u0C90\u0CA0";
    "\u0CB0\u0CC0\u0CD0\u0CE0\u0CF0\u0D00\u0D10\u0D20\u0D30\u0D40\u0D50\u0D60\u0D70";
    "\u0D80\u0D90\u0DA0\u0DB0\u0DC0\u0DD0\u0DE0\u09B0\u0DF0\u0E00\u0E10\u0E20\u0E30";
    "\u0E40\u0E50\u09B0\u09B0\u09B0\u09B0\u09B0\u0E60\u0E70\u0E80\u0E90\u0EA0\u0EB0";
    "\u0EC0\u0ED0\u0EE0\u0EF0\u0F00\u0F10\u0F20\u0F30\u0F40\u0F50\u0F60\u0F70\u0F80";
    "\u0D90\u0D90\u0D90\u0D90\u0D90\u0D90\u0D90\u0D90\u0F90\u0FA0\u0F90\u0F90\u0FB0";
    "\u0FC0\u0FD0\u0FE0\u0FF0\u1000\u1010\u1020\u1030\u1040\u1050\u1060\u1070\u1080";
    "\u1090\u10A0\u10B0\u09B0\u09B0\u10C0\u10D0\u10E0\u10F0\u1100\200\200\200\u1110";
    "\u1120\u1130\u0730\u1140\u1150\u1160\u1160\u1170\u1180\u1190\u11A0\u0680\u11B0";
    "\u09B0\u09B0\u11C0\u09B0\u09B0\u09B0\u09B0\u09B0\u09B0\u11D0\u11E0\u11F0\u1200";
    "\u0650\u0730\u1210\u0840\u0730\u1220\u1230\u1240\u0730\u0730\u1250\u0730\u09B0";
    "\u1260\u1270\u1280\u1290\u12A0\u12B0\u12C0\u12D0\u0D90\u0D90\u0D90\u0D90\u12E0";
    "\u0D90\u0D90\u12F0\u1300\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u09B0\u09B0\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310";
    "\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1310\u1320\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u1330\u09B0\u1340\u0AB0\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u1350\u1360\200\u1370\u1380\u0730\u0730";
    "\u1390\u13A0\u13B0\200\u13C0\u13D0\u13E0\u13F0\u1400\u1410\u1420\u0730\u1430";
    "\u1440\u1450\u1460\u1470\u1480\u1490\u14A0\u14B0\u03D0\u14C0\u14D0\u14E0\u0730";
    "\u14F0\u1500\u1510\u0730\u1520\u1530\u1540\u1550\u1560\u1570\u1580\u1120\u1120";
    "\u0730\u1590\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730\u0730";
    "\u15A0\u15B0\u15C0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0";
    "\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0";
    "\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0";
    "\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0";
    "\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0\u15D0";
    "\u15D0\u15D0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0";
    "\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u15E0\u1310\u1310\u1310\u15F0\u1310\u1600";
    "\u1610\u1620\u1310\u1310\u1310\u1630\u1310\u1310\u1640\u0680\u1650\u1660\u1670";
    "\u02B0\u02B0\u1680\u1690\u02B0\u02B0\u02B0\u02B0\u02B0\u02B0\u02B0\u02B0\u02B0";
    "\u02B0\u16A0\u16B0\u02B0\u16C0\u02B0\u16D0\u16E0\u16F0\u1700\u1710\u1720\u02B0";
    "\u02B0\u02B0\u1730\u1740\040\u1750\u1760\u1770\u0950\u1780\u1790"
  ].

(* ov_cd00_Y_text: CharacterData00.java lines 1274-1677,
   one Coq line per Java line, the text between
   the double quotes copied unchanged. *)
Definition ov_cd00_Y_text : list string := [
    "\000\000\000\000\002\004\006\000\000\000\000\000\000\000\010\004\012\014\016";
    "\020\022\024\026\030\032\032\032\032\032\034\036\040\042\044\044\044\044\044";
    "\044\044\044\044\044\044\044\046\050\052\054\056\056\056\056\056\056\056\056";
    "\056\056\056\056\060\062\064\000\000\066\000\000\000\000\000\000\000\000\000";
    "\000\000\000\000\070\072\072\074\076\100\102\104\106\110\112\114\116\120\122";
    "\124\126\126\126\126\126\126\126\126\126\126\126\130\126\126\126\132\134\134";
    "\134\134\134\134\134\134\134\134\134\136\134\134\134\140\142\142\142\142\142";
    "\142\142\142\142\142\142\142\142\142\142\142\142\142\142\142\142\142\142\142";
    "\144\142\142\142\146\150\150\150\150\150\150\150\152\142\142\142\142\142\142";
    "\142\142\142\142\142\142\142\142\142\142\142\142\142\142\142\142\142\154\150";
    "\150\152\156\142\142\160\162\164\166\170\172\162\174\176\142\200\202\204\142";
    "\142\142\206\210\212\142\206\214\216\150\220\142\222\142\224\226\226\230\232";
    "\234\230\236\150\150\150\150\150\150\150\240\142\142\142\142\142\142\142\142";
    "\142\242\234\142\244\142\142\142\142\246\142\142\142\142\142\142\142\142\142";
    "\212\212\212\250\252\254\256\260\262\142\142\142\142\142\264\266\270\272\274";
    "\276\300\212\302\304\306\300\310\264\300\312\306\314\316\212\212\212\306\212";
    "\320\322\212\306\324\326\330\212\212\332\334\212\212\212\306\300\212\212\212";
    "\212\212\212\212\212\336\336\336\336\340\342\344\344\336\346\346\350\350\350";
    "\350\350\344\346\346\346\346\346\346\346\336\336\352\346\346\346\354\356\346";
    "\346\346\346\346\346\346\346\360\360\360\360\360\360\360\360\360\360\360\360";
    "\360\360\360\360\360\360\362\360\360\360\360\360\360\360\360\360\360\360\360";
    "\360\360\360\360\360\360\360\360\360\142\142\354\142\364\366\370\372\364\364";
    "\346\374\376\u0100\u0102\u0104\u0106\126\126\126\126\126\126\126\126\u0108";
    "\126\126\126\126\u010A\u010C\u010E\134\134\134\134\134\134\134\134\u0110\134";
    "\134\134\134\u0112\u0114\u0116\u0118\u011A\u011C\142\142\142\142\142\142\142";
    "\142\142\142\142\142\u011E\u0120\u0122\u0124\u0126\142\u0128\u012A\u012C\u012C";
    "\u012C\u012C\u012C\u012C\u012C\u012C\126\126\126\126\126\126\126\126\126\126";
    "\126\126\126\126\126\126\134\134\134\134\134\134\134\134\134\134\134\134\134";
    "\134\134\134\u012E\u012E\u012E\u012E\u012E\u012E\u012E\u012E\142\u0130\360";
    "\360\u0132\142\142\142\142\142\142\142\142\142\142\142\u0134\150\150\150\150";
    "\150\150\u0136\142\142\142\142\142\142\142\142\142\142\142\142\142\142\142";
    "\142\u0138\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u013A";
    "\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u013C\u013E\u0140\u0140\u0140\u0142";
    "\u0144\u0144\u0144\u0144\u0144\u0144\u0144\u0144\u0144\u0144\u0144\u0144\u0144";
    "\u0144\u0144\u0144\u0144\u0144\u0146\u0148\u014A\u014C\u014E\u0150\360\360";
    "\360\360\360\360\360\360\360\360\360\360\360\360\360\u0152\u0152\u0152\u0152";
    "\u0152\u0152\u0152\u0154\u0156\u0158\u0152\u0156\364\364\364\364\u015A\u015A";
    "\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015C\364";
    "\u015E\u015A\u0160\u0162\364\364\364\364\364\u0164\u0164\u0164\u0166\u0168";
    "\u016A\u016C\u016E\u0152\u0152\u0152\u0152\u0152\u0170\u0172\u0174\u0176\u0176";
    "\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176";
    "\u0176\u0178\u0176\u0176\u0176\u0176\u017A\u0152\u0152\u0152\u0152\u0152\u0152";
    "\u017C\u0152\u0152\u0152\u017E\u017E\u017E\u017E\u017E\u0180\u0182\u0176\u0184";
    "\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176";
    "\u0176\u0176\u0176\u0176\u0186\u0152\u0152\u0152\u0188\u018A\u017C\u0152\u018C";
    "\u018E\u0190\360\u017C\u0176\u0192\u0192\u0192\u0192\u0192\u0176\u0194\u0196";
    "\u0174\u0174\u0174\u0174\u0174\u0174\u0174\u0198\u017A\u0176\u0176\u0176\u0176";
    "\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0152\u0152";
    "\u0152\u0152\u0152\u0152\u0152\u0152\360\360\360\360\360\u019A\u019C\u0176";
    "\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0152\u0152";
    "\u0152\u0152\u0152\u0184\364\364\364\364\364\364\364\u019E\u019E\u019E\u019E";
    "\u019E\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015A";
    "\u015A\u015A\u015A\u015A\u01A0\360\360\360\360\u01A2\074\020\u01A4\u0150\u01A6";
    "\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u015A\u0152\360";
    "\u01A8\u0152\u0152\u0152\u0152\u01A8\u0152\u01A8\u0152\u01AA\364\u01AC\u01AC";
    "\u01AC\u01AC\u01AC\u01AC\u01AC\u0162\u015A\u015A\u015A\u015A\u015A\u015A\u015A";
    "\u015A\u015A\u015A\u015A\u015A\u01A0\360\364\u0162\u0176\u0176\u0176\u0176";
    "\u0176\u01AE\364\364\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176";
    "\u0176\u0176\u0176\u01B0\u0176\u0176\u01AE\u0164\364\364\364\360\360\360\360";
    "\u0176\u0176\u0176\u0176\u01B2\360\360\360\360\360\u0152\u0152\u0152\u0152";
    "\u0152\u0152\360\u01B4\u0152\u0152\u0152\360\360\360\u0152\u0152\u0152\u0152";
    "\u0152\u0152\u0152\u0152\u0152\u01B6\226\226\226\226\226\226\226\226\226\226";
    "\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\u01B6";
    "\u01B8\u01BA\u01BC\u0152\u0152\u0152\u01B6\u01BA\u01BE\u01BA\u01C0\360\u017C";
    "\u0152\226\226\226\226\226\u0152\u0140\u01C2\u01C2\u01C2\u01C2\u01C2\u01C4";
    "\226\226\226\226\226\226\226\u01C6\u01BA\u01C8\226\226\226\u01CA\u01C8\u01CA";
    "\u01C8\226\226\226\226\226\226\226\226\226\226\u01CA\226\226\226\u01CA\u01CA";
    "\364\226\226\364\u01B8\u01BA\u01BC\u0152\u01CC\u01CE\u01D0\u01CE\u01BE\u01CA";
    "\364\364\364\u01CE\364\364\226\u01C8\226\u0152\364\u01C2\u01C2\u01C2\u01C2";
    "\u01C2\226\072\u01D2\u01D2\u01D4\u01D6\u01D8\u019A\u01DA\u01B6\u01C8\226\226";
    "\u01CA\364\u01C8\u01CA\u01C8\226\226\226\226\226\226\226\226\226\226\u01CA";
    "\226\226\226\u01CA\226\u01C8\u01CA\226\364\u019A\u01BA\u01BC\u01CC\364\u01DA";
    "\u01CC\u01DA\u01AA\364\u01DA\364\364\364\u01C8\226\u01CA\u01CA\364\364\364";
    "\u01C2\u01C2\u01C2\u01C2\u01C2\u0152\226\u01C6\u01DC\364\364\364\364\u01DA";
    "\u01B6\u01C8\226\226\226\226\u01C8\226\u01C8\226\226\226\226\226\226\226\226";
    "\226\226\u01CA\226\226\226\u01CA\226\u01C8\226\226\364\u01B8\u01BA\u01BC\u0152";
    "\u0152\u01DA\u01B6\u01CE\u01BE\364\u01CA\364\364\364\364\364\364\364\226\u0152";
    "\364\u01C2\u01C2\u01C2\u01C2\u01C2\u01DE\364\364\364\u01C8\u0152\u01AA\360";
    "\u01DA\u01BA\u01C8\226\226\226\u01CA\u01C8\u01CA\u01C8\226\226\226\226\226";
    "\226\226\226\226\226\u01CA\226\226\226\u01CA\226\u01C8\226\226\364\u01B8\u01BC";
    "\u01BC\u0152\u01CC\u01CE\u01D0\u01CE\u01BE\364\364\364\u0150\u01B6\364\364";
    "\226\u01C8\226\u0152\364\u01C2\u01C2\u01C2\u01C2\u01C2\u01E0\u01D2\u01D2\u01D2";
    "\364\364\364\364\364\u01E2\u01C8\226\226\u01CA\364\226\u01CA\226\226\364\u01C8";
    "\u01CA\u01CA\226\364\u01C8\u01CA\364\226\u01CA\364\226\226\226\226\226\226";
    "\364\364\u01BA\u01B6\u01D0\364\u01BA\u01D0\u01BA\u01BE\364\u01CA\364\364\u01CE";
    "\364\364\364\364\364\364\364\u01C2\u01C2\u01C2\u01C2\u01C2\u01E4\u01E6\u016E";
    "\u016E\u014E\u01E8\364\364\u01B6\u01BA\u01E2\226\226\226\u01CA\226\u01CA\226";
    "\226\226\226\226\226\226\226\226\226\226\u01CA\226\226\226\226\226\226\226";
    "\226\364\u01B8\u0152\u01B6\u01BA\u01D0\u0152\u01CC\u0152\u01AA\364\364\364";
    "\u01DA\u01CC\226\u01CA\u01C8\364\226\u0152\364\u01C2\u01C2\u01C2\u01C2\u01C2";
    "\364\364\364\u01EA\u01EC\u01EC\u01EE\u01F0\u01C6\u01BA\u01F2\226\226\226\u01CA";
    "\226\u01CA\226\226\226\226\226\226\226\226\226\226\226\u01CA\226\226\226\226";
    "\226\u01C8\226\226\364\u01B8\u01F4\u01BA\u01BA\u01D0\u01F6\u01D0\u01BA\u01AA";
    "\364\364\364\u01CE\u01D0\364\364\u01C8\u01CA\226\u0152\364\u01C2\u01C2\u01C2";
    "\u01C2\u01C2\u01C8\u01F8\364\364\364\364\364\364\u0152\u01BA\226\226\226\226";
    "\u01CA\226\u01CA\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226";
    "\226\226\226\226\226\u01C0\u01B8\u01BA\u01BC\u0152\u01CC\u01BA\u01D0\u01BA";
    "\u01BE\u01FA\364\364\226\u01F8\u01D2\u01D2\u01D2\u01FC\226\u0152\364\u01C2";
    "\u01C2\u01C2\u01C2\u01C2\u01E4\u01D2\u01D2\u01D2\u01FE\226\226\226\u01DA\u01BA";
    "\u01C8\226\226\226\226\226\226\226\226\u01CA\364\226\226\226\226\226\226\226";
    "\226\226\226\226\226\u01C8\226\226\226\226\u01C8\364\226\226\226\u01CA\364";
    "\u019A\364\u01CE\u01BA\u0152\u01CC\u01CC\u01BA\u01BA\u01BA\u01BA\364\364\364";
    "\u01C2\u01C2\u01C2\u01C2\u01C2\364\u01BA\u01DC\364\364\364\364\364\u01C8\226";
    "\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226";
    "\226\226\226\u01C6\226\u0152\u0152\u0152\u01CC\364\u0200\226\226\226\u0202";
    "\360\360\u017C\u0204\u0206\u0206\u0206\u0206\u0206\u0140\364\364\364\364\364";
    "\364\364\364\364\364\364\364\364\364\364\364\364\364\u01C8\u01CA\u01CA\226";
    "\226\u01CA\226\226\226\226\226\226\226\226\226\226\226\226\u01C8\u01C8\226";
    "\226\226\226\u01C6\226\u0152\u0152\u0152\u017C\u01E2\364\226\226\u01CA\u0208";
    "\360\360\u017C\u019A\u0206\u0206\u0206\u0206\u0206\364\226\226\u01FA\u020A";
    "\u0140\u0140\u0140\u0140\u0140\u0140\u0140\u020C\u020C\u020A\360\u020A\u020A";
    "\u020A\u020E\u020E\u020E\u020E\u020E\u01D2\u01D2\u01D2\u01D2\u01D2\u0130\u0130";
    "\u0130\022\022\u0210\226\226\226\226\u01C8\226\226\226\226\226\226\226\226";
    "\226\226\226\226\226\226\226\226\226\u01CA\364\u01DA\u0152\u0152\u0152\u0152";
    "\u0152\u0152\u01B6\u0152\u0152\u0204\360\226\226\u01C6\u0152\u0152\u0152\u0152";
    "\u0152\u01DA\u0152\u0152\u0152\u0152\u0152\u0152\u0152\u0152\u0152\u0152\u0152";
    "\u0152\u0152\u0152\u0152\u0152\u0152\u01CC\u020A\u020A\u020A\u020A\u0212\u020A";
    "\u020A\u0214\u020A\u0140\u0140\u020C\u020A\u0216\u01DC\364\364\226\226\226";
    "\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\u01F8";
    "\u01BC\u0152\u01B6\u0152\u0152\u01AA\u01BE\u0218\u01BC\u01E2\u020E\u020E\u020E";
    "\u020E\u020E\u0140\u0140\u0140\226\226\226\u01BA\u0152\226\226\u0152\u01E2";
    "\u01BA\u021A\u01F8\u01BA\u01BA\u01BA\226\u01C6\u0152\u01E2\226\226\226\226";
    "\226\226\u01B6\u01BC\u01B6\u01BA\u01BA\u01BC\u01F8\u0206\u0206\u0206\u0206";
    "\u0206\u01BA\u01BC\u020A\u021C\u021C\u021C\u021C\u021C\u021C\u021C\u021C\u021C";
    "\u021C\u021C\u021C\u021C\u021C\u021C\u021C\u021C\u021C\u021C\u021E\364\364";
    "\u021E\364\u0220\u0220\u0220\u0220\u0220\u0220\u0220\u0220\u0220\u0220\u0220";
    "\u0220\u0220\u0220\u0220\u0220\u0220\u0220\u0220\u0220\u0220\u0222\u0224\u0220";
    "\226\226\226\226\u01CA\226\226\364\226\226\226\u01CA\u01CA\226\226\364\226";
    "\226\226\226\u01CA\226\226\364\226\226\226\226\226\226\226\226\226\226\226";
    "\226\226\226\226\226\u01CA\226\226\364\226\226\226\u01CA\u01CA\226\226\364";
    "\226\226\226\226\226\226\226\u01CA\226\226\226\226\226\226\226\226\226\226";
    "\226\226\u01CA\226\226\364\226\226\226\226\226\226\226\226\226\226\226\226";
    "\226\226\226\226\226\u01CA\u0150\360\u0140\u0140\u0140\u0140\u0226\u0228\u0228";
    "\u0228\u0228\u022A\u022C\u01D2\u01D2\u01D2\u022E\364\226\226\226\226\226\226";
    "\226\226\u016E\u016E\u016E\u016E\u016E\364\364\364\u021C\u021C\u021C\u021C";
    "\u021C\u021C\u021C\u021C\u0230\u0230\u0230\364\u0232\u0232\u0232\364\u0234";
    "\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226";
    "\226\226\u01FA\u01F2\226\226\226\226\226\226\226\226\u0236\226\226\226\226";
    "\226\226\226\226\226\226\226\226\u0238\u023A\364\226\226\226\226\226\u01D8";
    "\u0140\u023C\u023E\226\226\226\u01CA\364\364\364\226\226\226\226\226\226\226";
    "\226\226\u0152\u0240\364\364\364\364\u01C8\226\226\226\226\226\226\226\226";
    "\226\u0152\u0242\u01DC\364\364\364\364\226\226\226\226\226\226\226\226\226";
    "\u0152\364\364\364\364\364\364\226\226\226\226\226\226\u01CA\226\u01CA\u0152";
    "\364\364\364\364\364\364\226\226\226\226\226\226\226\226\226\226\360\u01BC";
    "\u0152\u0152\u0152\u01BA\u01BA\u01BA\u01BA\u01B6\u01BE\360\360\360\360\360";
    "\u0140\u01C4\u0140\u01DE\u01C0\364\u020E\u020E\u020E\u020E\u020E\364\364\364";
    "\u0244\u0244\u0244\u0244\u0244\364\364\364\020\020\020\u0246\020\u0248\360";
    "\u024A\u0206\u0206\u0206\u0206\u0206\364\364\364\226\u024C\226\226\226\226";
    "\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226";
    "\226\226\226\u01CA\364\364\364\226\226\u024E\u0250\226\226\226\226\226\226";
    "\226\226\226\226\226\226\226\226\226\226\u01C6\u01CA\364\364\226\226\226\226";
    "\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\364\364\364\364";
    "\364\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\u01CA\u0152";
    "\u01B6\u01BA\u01BC\u01B6\u01BA\364\364\u01BA\u01B6\u01BA\u01BA\u01BE\360\364";
    "\364\u01E8\364\020\u01C2\u01C2\u01C2\u01C2\u01C2\226\226\226\226\226\226\226";
    "\226\226\226\226\226\226\226\226\364\226\226\u01CA\364\364\364\364\364\226";
    "\226\226\226\226\226\364\364\226\226\226\226\226\226\226\226\226\226\226\226";
    "\226\364\364\364\u0206\u0206\u0206\u0206\u0206\u0252\364\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E";
    "\u016E\226\226\226\226\226\226\226\226\226\226\226\u01C6\u01B6\u01BC\364\u0140";
    "\226\226\226\226\226\226\226\226\226\226\u01F8\u01B6\u0152\u0152\u0152\u01CC";
    "\u0218\u01B6\u01BC\u0152\u0152\u0152\u01B6\u01BA\u01BA\u01BC\u01AA\360\360";
    "\360\u019A\u0150\u020E\u020E\u020E\u020E\u020E\364\364\364\u0206\u0206\u0206";
    "\u0206\u0206\364\364\364\u0140\u0140\u0140\u01C4\u0140\u0140\u0140\364\360";
    "\360\360\360\360\360\360\u0254\u01AA\360\360\360\360\360\u0152\u01CC\364\364";
    "\364\364\364\364\364\364\u0152\u0152\u021A\226\226\226\226\226\226\226\226";
    "\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\u0218\u0152\u0152";
    "\u01B6\u01B6\u01BA\u01BA\u01B6\u0256\226\226\226\u01CA\364\u0206\u0206\u0206";
    "\u0206\u0206\u0140\u0140\u0140\u020C\u020A\u020A\u020A\u020A\u0130\360\360";
    "\360\360\u020A\u020A\u020A\u020A\u0216\u01DC\u0152\u021A\226\226\226\226\226";
    "\226\226\226\226\226\226\226\226\226\u01F8\u0152\u0152\u01BA\u0152\u0258\u0152";
    "\226\u0206\u0206\u0206\u0206\u0206\226\226\226\226\226\226\u0218\u0152\u01BA";
    "\u01BC\u01BC\u0152\u0210\364\364\364\364\u0140\u0140\226\226\u01BA\u01BA\u01BA";
    "\u01BA\u0152\u0152\u0152\u0152\u01BA\u01AA\364\u01EA\u0140\u0140\u020E\u020E";
    "\u020E\u020E\u020E\364\u01C8\226\u0206\u0206\u0206\u0206\u0206\226\226\226";
    "\226\226\226\226\226\226\226\226\226\226\226\226\344\344\344\u0140\264\264";
    "\264\264\u025A\364\364\364\u021C\u021C\u021C\u021C\u021C\u021C\u021C\u021C";
    "\u021C\u021C\u021C\u021C\u021C\u021C\u021C\u021C\u021C\u021C\u021C\u021C\u021C";
    "\u025C\u021E\u021C\u0140\u0140\u0140\u0140\364\364\364\364\360\u0204\360\360";
    "\360\360\360\360\u0240\360\360\360\u01B8\226\u01C0\226\226\226\u01B8\u025E";
    "\360\u01CA\364\364\212\212\212\212\212\212\212\212\212\212\212\212\212\212";
    "\212\212\212\212\212\212\212\212\336\336\336\336\336\336\336\336\336\336\336";
    "\336\336\336\336\336\336\336\336\336\336\336\336\336\336\336\336\336\336\336";
    "\336\u0260\212\212\212\212\212\212\u0262\212\306\212\212\212\212\212\212\212";
    "\212\300\212\212\212\212\212\u0264\336\336\360\360\360\u017C\u0152\u0152\u0152";
    "\u0152\u0152\u0152\u01AA\360\360\360\360\360\142\142\142\142\142\142\142\142";
    "\142\142\142\264\264\u0266\212\u0268\u026A\u026A\u026A\u026A\u026C\u026C\u026C";
    "\u026C\u026A\u026A\u026A\364\u026C\u026C\u026C\364\u026A\u026A\u026A\u026A";
    "\u026C\u026C\u026C\u026C\u026A\u026A\u026A\u026A\u026C\u026C\u026C\u026C\u026A";
    "\u026A\u026A\364\u026C\u026C\u026C\364\u026E\u026E\u026E\u026E\u0270\u0270";
    "\u0270\u0270\u026A\u026A\u026A\u026A\u026C\u026C\u026C\u026C\u0272\u0274\u0274";
    "\u0276\u0278\u027A\u027C\364\264\264\264\264\u027E\u027E\u027E\u027E\264\264";
    "\264\264\u027E\u027E\u027E\u027E\264\264\264\264\u027E\u027E\u027E\u027E\u026A";
    "\264\u025A\264\u026C\u0280\u0282\u0284\346\264\u025A\264\u0286\u0286\u0282";
    "\346\u026A\264\364\264\u026C\u0288\u028A\346\u026A\264\u028C\264\u026C\u028E";
    "\u0290\346\364\264\u025A\264\u0292\u0294\u0282\u0296\u0298\u0298\u0298\u029A";
    "\u0298\u029C\u029E\u02A0\u02A2\u02A2\u02A2\020\u02A4\u02A6\u02A4\u02A6\020";
    "\020\020\020\u02A8\u02AA\u02AA\u02AC\u02AE\u02AE\u02B0\020\u02B2\u02B4\u02B6";
    "\u02B8\u02BA\020\u02BC\u02BE\u02C0\020\020\020\020\u02C2\u02BA\020\020\020";
    "\020\u02C4\u02C6\u02C6\u02C8\u02AA\u02AA\u02C6\u02C6\u02C6\u02CA\364\110\110";
    "\110\u02CC\u02CE\u02D0\u02D2\u02D2\u02D2\u02D2\u02D2\u02CC\u02CE\u023A\336";
    "\336\336\336\336\336\u02D4\364\072\072\072\072\072\072\072\072\072\072\072";
    "\072\072\072\072\072\u02D6\364\364\364\364\364\364\364\360\360\360\360\360";
    "\360\u02D8\u0132\u02DA\u02DC\u02DA\360\360\360\360\360\u019A\364\364\364\364";
    "\364\364\364\u016E\u02DE\u016E\u02E0\u016E\u02E2\u0118\212\u0118\u02E4\u02E0";
    "\u016E\u02E6\u0118\u0118\u016E\u016E\u02E8\u02DE\u02EA\u02DE\u021C\u0118\u02EC";
    "\u0118\u02EE\222\226\u02F0\u016E\212\u0118\036\u0166\u02F2\212\212\u02F4\u016E";
    "\u02F6\122\122\122\122\122\122\122\122\u02F8\u02F8\u02F8\u02F8\u02F8\u02F8";
    "\u02FA\u02FA\u02FC\u02FC\u02FC\u02FC\u02FC\u02FC\u02FE\u02FE\u0300\u0302\u0304";
    "\u0300\u0306\u016E\364\364\u0166\u0166\u0308\u030A\u030A\u0166\u016E\u016E";
    "\u030C\u02F4\u016E\u030C\u030E\u02E8\u016E\u030C\u016E\u016E\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u0166\u016E\u030C";
    "\u030C\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u0166\u0166\u0166\u0166\u0166\u0166\u0310\u0312\036\u0166";
    "\u0312\u0312\u0312\u0166\u0310\u0314\u0310\036\u0166\u0312\u0312\u0310\u0312";
    "\036\036\036\u0166\u0310\u0312\u0312\u0312\u0312\u0166\u0166\u0310\u0310\u0312";
    "\u0312\u0312\u0312\u0312\u0312\u0312\u0312\036\u0166\u0166\u0312\u0312\u0166";
    "\u0166\u0166\u0166\u0310\036\036\u0312\u0312\u0312\u0312\u0166\u0312\u0312";
    "\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312";
    "\036\u0310\u0312\036\u0166\u0166\036\u0166\u0166\u0166\u0166\u0312\u0166\u0312";
    "\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\036\u0166\u0166\u0312\u0166";
    "\u0166\u0166\u0166\u0310\u0312\u0312\u0166\u0312\u0166\u0166\u0312\u0312\u0312";
    "\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0166\u0312\u0312\u0312";
    "\u0312\u0312\u0312\u0312\u0312\u016E\u016E\u016E\u016E\022\022\u016E\u016E";
    "\u016E\u016E\u016E\u016E\u016E\u0316\u016E\u016E\u0312\u016E\u016E\u016E\u0318";
    "\u031A\u016E\u016E\u016E\u016E\u016E\u020A\u020A\u020A\u020A\u020A\u020A\u020A";
    "\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A";
    "\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A";
    "\u020A\u031C\u030C\u016E\u016E\u016E\u016E\u016E\u031E\u016E\u016E\u016E\u016E";
    "\u016E\u0320\u016E\u016E\u02F4\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166";
    "\u0166\u0166\u0166\u0166\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u016E\u030E\u016E\u016E\u016E\u016E\u016E\u016E\u0166\u0166";
    "\u0166\u016E\u016E\u016E\u0322\u0316\u0324\u030A\u0324\u0326\u016E\u016E\u030A";
    "\u02E8\u016E\u016E\u016E\u016E\u016E\u01E8\364\364\364\364\364\364\364\364";
    "\364\364\364\364\u016E\u016E\u016E\u016E\u016E\u01E8\364\364\364\364\364\364";
    "\364\364\364\364\u0328\u0328\u0328\u0328\u0328\u0328\u0328\u0328\u0328\u0328";
    "\u032A\u032A\u032A\u032A\u032A\u032A\u032A\u032A\u032A\u032A\u032C\u032C\u032C";
    "\u032C\u032C\u032C\u032C\u032C\u032C\u032C\u020A\u020A\u020A\u020A\u020A\u020A";
    "\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u032E\u032E\u032E\u032E\u032E\u032E";
    "\u0330\u032E\u032E\u032E\u032E\u032E\u032E\u0332\u0332\u0332\u0332\u0332\u0332";
    "\u0332\u0332\u0332\u0332\u0332\u0332\u0332\u0334\u0336\u0336\u0336\u0336\u0338";
    "\u033A\u033A\u033A\u033A\u033C\u016E\u016E\u016E\u016E\u016E\u030A\u016E\u016E";
    "\u016E\u016E\u016E\u033E\u016E\u016E\u016E\u016E\u033E\u016E\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u0166\u0340\u0342";
    "\u0344\u030A\u030A\u0346\u0348\u034A\u034A\u034A\u0346\u034C\u031E\u0316\u034A";
    "\u0346\u034A\u034E\u034A\u0346\u030A\u034A\u0346\u034A\u0346\u034A\u030A\u034A";
    "\u034A\u034A\u034A\u030A\u0346\u034A\u034A\u0346\u0346\u034A\u034A\u0316\u0316";
    "\u0316\u0316\u0316\u0316\u034A\u034A\u034A\u034A\u034A\u034C\u0346\u034C\u034C";
    "\u0346\u0346\u034A\u034A\u0350\u034A\u034A\u034A\u034A\u034A\u034C\u034A\u0326";
    "\u034A\u034A\u034A\u016E\u016E\u016E\u016E\u016E\u034A\u0326\u030A\u030A\u034C";
    "\u034C\u0346\u034A\u0326\u034A\u034A\u034C\u034A\u0316\u0352\u034A\u030A\u034A";
    "\u034A\u034A\u034A\u034A\u0354\u0356\u034A\u034A\u0316\u034A\u0346\u034A\u034A";
    "\u0324\u034C\u034C\u0356\u034A\u034A\u034A\u034A\u034A\u034A\u034A\u034A\u034A";
    "\u034C\u0356\u034A\u034A\u030A\u0316\u0326\u034C\u0358\u0356\u0354\u034A\u034A";
    "\u0346\u0354\u016E\u030A\u035A\u035C\u034C\u034A\u02E8\u02E8\u02E8\u016E\u016E";
    "\u030E\u016E\u030E\u016E\u016E\u016E\u035E\u016E\u016E\u016E\u016E\u030E\u02E8";
    "\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u02E8\u030E\u016E\u016E\u035E\u035E";
    "\u016E\u0322\u0316\u0322\u016E\u016E\u016E\u016E\u016E\u030E\u0346\u034A\022";
    "\022\022\022\022\022\022\u0360\u0360\u0360\u0360\u0360\u0328\u0328\u0328\u0328";
    "\u0328\u0362\u0362\u0362\u0362\u0362\u0322\u0316\u016E\u016E\u016E\u016E\u030E";
    "\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u035E\u016E\u016E\u016E\u016E\u016E";
    "\u016E\u0322\036\u0310\u0364\u0366\u0312\u0310\u0312\u0166\u0166\u0310\u0312";
    "\036\u0166\u0166\u0312\036\u0166\u0312\u0312\022\022\022\022\022\u0166\u0166";
    "\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166";
    "\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166";
    "\u0166\u0166\u0166\u0166\u0166\u0166\u0368\u0166\u0166\u0166\u0166\u0166\u0166";
    "\u02CE\u036A\u036A\u036A\u036A\u036A\u036A\u036A\u036A\u036A\u036A\u0366\u0310";
    "\u0312\u0312\036\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0166\u0166\u0166";
    "\u0166\036\u0166\u0166\u0166\u0312\u0312\u0312\u0166\u0310\u0166\u0166\u0312";
    "\u0312\036\u0312\u0166\022\022\036\u0166\u0310\u0310\u0312\u0166\u0312\u0166";
    "\u0166\u0166\u0166\u0166\u0312\u0312\u0312\u0166\022\u0166\u0166\u0166\u0166";
    "\u0166\u0166\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\036\u0312";
    "\u0312\u0166\036\036\u0310\u0310\u0312\036\u0166\u0166\u0312\u0166\u0166\u0166";
    "\u0312\036\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166";
    "\u0310\036\u0166\u0166\u0166\u0166\u0166\u0312\u0166\u0166\u0312\u0312\u0310";
    "\036\u0310\036\u0166\u0310\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312";
    "\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312";
    "\u0166\u0312\u0312\u0312\u0312\u0310\u0312\u0312\u0312\u0312\u0312\u0312\u0312";
    "\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\u0312\036";
    "\u0166\u0166\036\036\u0166\u0312\u0312\036\u0166\u0166\u0312\036\u0166\u0310";
    "\u0166\u0310\u0312\u0312\u0310\u0166\u016E\u016E\u030E\u030A\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u016E\u016E\u016E\u0322\u035E\u016E\u016E\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u016E\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166\u0166";
    "\u0166\u030C\u02F4\u0166\u0166\u030C\u016E\u035E\u016E\u0322\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\364";
    "\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u014C\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u036C\u013A\u013A";
    "\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u013A";
    "\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u013A\u0144\u0144\u0144\u0144";
    "\u0144\u0144\u0144\u0144\u0144\u0144\u0144\u0144\u0144\u0144\u0144\u0144\u0144";
    "\u0144\u0144\u0144\u0144\u0144\u0144\u0144\142\u021C\254\256\150\150\u036E";
    "\u021C\u0268\142\146\166\212\212\336\u021C\142\142\u0370\u016E\u016E\u0372";
    "\150\u0374\360\142\364\364\u0376\020\u0378\020\264\264\264\264\264\264\264";
    "\264\264\264\264\264\264\264\264\264\264\264\264\u037A\364\364\u037A\364\226";
    "\226\226\226\226\226\226\226\226\226\226\226\364\364\364\u013E\u01DC\364\364";
    "\364\364\364\364\u0150\226\226\226\226\226\226\226\226\226\226\226\u01CA\364";
    "\364\364\364\226\226\226\u01CA\226\226\226\u01CA\226\226\226\u01CA\226\226";
    "\226\u01CA\u0152\u0152\u0152\u0152\u0152\u0152\u0152\u0152\u0152\u0152\u0152";
    "\u0152\u0152\u0152\u0152\u0152\020\u037C\u037C\020\u02B2\u02B4\u037C\020\020";
    "\020\020\u037E\020\u0246\u037C\020\u037C\022\022\022\022\020\020\u0380\020";
    "\020\020\020\020\u02A2\020\020\u0246\u0382\020\020\020\020\020\020\u016E\020";
    "\u0384\u036A\u036A\u036A\u0386\364\u016E\u016E\u016E\u016E\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u016E\u016E\u016E\u014C\u016E\u016E\u016E\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u016E\u016E\u016E\364\364\364\364\364\364\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E\364\364\364\364\364\364\364";
    "\364\364\364\364\364\364\u016E\u016E\u016E\u016E\u016E\u016E\364\364\012\020";
    "\u0388\u038A\022\022\022\022\022\u016E\022\022\022\022\u038C\u038E\u0390\u0392";
    "\u0392\u0392\u0392\360\360\u0210\u0394\344\344\u016E\u0396\u0398\u039A\u016E";
    "\226\226\226\226\226\226\226\226\226\226\226\u01CA\u0150\u039C\u039E\u03A0";
    "\226\226\226\226\226\226\226\226\226\226\226\226\226\u03A2\344\u03A0\364\364";
    "\u01C8\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226";
    "\226\226\226\226\u01C8\226\226\226\226\226\226\226\226\226\226\226\226\226";
    "\226\u01CA\u020A\u03A4\u03A4\u020A\u020A\u020A\u020A\u020A\u016E\u016E\364";
    "\364\364\364\364\364\226\226\226\226\226\226\226\226\u020A\u020A\u020A\u020A";
    "\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u031C\u01E8\u03A6";
    "\u03A6\u03A6\u03A6\u03A6\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A";
    "\u020A\u020A\u020A\u020A\u020A\u020A\u03A8\u03AA\u01D2\u01D2\u03AC\u03AE\u03AE";
    "\u03AE\u03AE\u03AE\122\122\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A";
    "\u020A\u020A\u020A\u020A\u020A\u020A\u016E\u0320\u03A6\u03A6\u03A6\u03A6\u03A6";
    "\u020A\u020A\u020A\u020A\u020A\u020A\u03B0\u03B0\u020A\u020A\u020A\u020A\u020A";
    "\u020A\u020A\u020A\u020A\u020A\u020A\u03B2\122\122\122\122\122\122\122\u020A";
    "\u020A\u020A\u020A\u020A\u020A\u016E\u016E\u020A\u020A\u020A\u020A\u020A\u020A";
    "\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A";
    "\u031C\u016E\u0320\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A";
    "\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u016E\u020A\u020A\u020A\u020A\u020A";
    "\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u020A\u031C\u03B4\u03B4";
    "\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4";
    "\u03B4\226\226\226\226\226\226\226\226\226\226\u024C\226\226\226\226\226\226";
    "\226\226\226\226\226\u01CA\364\u016E\u016E\u016E\u016E\u016E\u016E\u016E\u016E";
    "\u016E\u016E\u016E\u01E8\364\364\364\364\226\226\226\226\226\226\226\226\226";
    "\226\226\226\226\226\u03B6\020\226\226\226\226\226\226\226\226\u020E\u020E";
    "\u020E\u020E\u020E\226\364\364\364\364\364\364\364\364\364\364\142\142\142";
    "\142\142\142\142\u01C0\u0132\u03B8\u0152\u0152\u0152\u0152\360\u03BA\142\142";
    "\142\142\142\142\142\142\142\142\142\142\142\142\336\u0152\226\226\226\u03BC";
    "\u03BC\u03BC\u03BC\u03BE\360\u0140\u0140\u0140\364\364\364\364\346\346\346";
    "\346\346\346\346\346\346\346\346\u03C0\350\350\350\350\346\142\142\142\142";
    "\142\142\142\212\142\142\142\142\142\142\142\142\142\142\142\142\142\142\142";
    "\u0260\212\212\212\146\150\u036E\142\142\142\142\142\u03C2\u03C4\u036E\222";
    "\142\142\u03C6\142\142\142\142\142\142\142\142\142\142\u021C\u021C\u0268\u021C";
    "\u021C\142\142\142\142\142\142\142\142\u03C8\250\150\u03CA\364\364\142\u03CC";
    "\u03CC\142\142\364\364\364\364\364\364\364\364\364\364\364\364\336\u03CE\u03D0";
    "\336\222\226\226\226\u01E2\226\u01B8\226\u01C6\226\226\226\226\226\226\226";
    "\226\226\226\226\u01F8\u01BC\u01B6\u016E\u016E\u019A\364\u01D2\u01D2\u01D2";
    "\u020A\u03D2\364\364\364\226\226\226\226\226\226\226\226\226\226\020\020\364";
    "\364\364\364\u01BA\226\226\226\226\226\226\226\226\226\226\226\226\226\226";
    "\226\226\226\226\226\226\226\226\226\226\226\u01BA\u01BA\u01BA\u01BA\u01BA";
    "\u01BA\u01BA\u01BA\u017C\364\364\364\364\u0140\u0206\u0206\u0206\u0206\u0206";
    "\364\364\364\360\360\360\360\360\360\360\360\360\226\226\226\u0140\u01F2\u01F2";
    "\u01C6\u020E\u020E\u020E\u020E\u020E\226\226\226\226\226\226\226\226\226\226";
    "\226\226\226\226\u0152\u0152\u01AA\360\u0140\226\226\226\226\226\226\226\226";
    "\226\226\226\u01C6\u0152\u0152\u0152\u0152\u0152\u03D4\364\364\364\364\364";
    "\u01EA\226\226\226\226\226\226\226\226\226\226\226\226\226\226\u01CA\364\226";
    "\226\226\226\226\226\226\226\226\u01C0\u01BA\u0152\u0152\u01BA\u0152\u01BA";
    "\u0242\u0140\u0140\u0140\u0140\u0140\u0140\u013E\u0206\u0206\u0206\u0206\u0206";
    "\364\364\u0140\226\226\u01C6\u03A0\226\226\226\226\u0206\u0206\u0206\u0206";
    "\u0206\226\226\u01CA\226\226\226\226\u01C6\u0152\u0152\u01B6\u01BC\u01B6\u01BC";
    "\u01CC\364\364\364\364\226\u01C6\226\226\226\226\u01B6\364\u0206\u0206\u0206";
    "\u0206\u0206\364\u0140\u0140\226\226\226\226\226\226\226\226\u03A0\226\226";
    "\u01FA\u020A\u01F8\u01B6\226\226\226\226\226\226\226\226\226\u01E2\u0152\u01E2";
    "\u01C6\u01E2\226\226\u01AA\u01C0\u01CA\364\364\364\364\364\364\364\364\364";
    "\364\364\u01C8\u024C\u0140\226\226\226\226\226\u01F8\u0152\u01BA\u0140\u024C";
    "\u03D6\u019A\364\364\364\364\u01C8\226\226\u01CA\u01C8\226\226\u01CA\u01C8";
    "\226\226\u01CA\364\364\364\364\226\226\226\u01CA\226\226\226\u01CA\212\212";
    "\212\212\212\212\212\212\212\212\212\212\212\212\212\212\212\306\212\212\212";
    "\u03D8\336\336\212\212\212\212\u0264\346\364\364\264\264\264\264\264\264\264";
    "\264\226\u01F8\u01BC\u01BA\u01B6\u03DA\u0258\364\u0206\u0206\u0206\u0206\u0206";
    "\364\364\364\226\226\364\364\364\364\364\364\226\226\226\226\226\226\226\226";
    "\226\226\226\u01CA\364\u01C8\226\226\226\226\226\226\226\226\226\226\226\226";
    "\226\226\226\226\226\226\226\226\226\226\226\226\364\364\u03DC\u03DC\u03DC";
    "\u03DC\u03DC\u03DC\u03DC\u03DC\u03DC\u03DC\u03DC\u03DC\u03DC\u03DC\u03DC\u03DC";
    "\u03DE\u03DE\u03DE\u03DE\u03DE\u03DE\u03DE\u03DE\u03DE\u03DE\u03DE\u03DE\u03DE";
    "\u03DE\u03DE\u03DE\u03B4\u03B4\u03B4\u03B4\u03B4\u03E0\u03B4\u03B4\u03B4\u03E2";
    "\u03B4\u03B4\u03E4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4";
    "\u03B4\u03B4\u03E6\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4";
    "\u03B4\u03B4\u03B4\u03B4\u03E8\u03EA\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4";
    "\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4";
    "\u03EC\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\364\u03B4\u03B4\u03B4";
    "\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4\u03B4";
    "\u03B4\u03B4\u03B4\u03B4\u03B4\364\364\364\264\264\264\u025A\364\364\364\364";
    "\364\u037A\264\264\364\364\u015E\u03EE\u015A\u015A\u015A\u015A\u03F0\u015A";
    "\u015A\u015A\u015A\u015A\u015A\u015C\u015A\u015A\u015C\u015C\u015A\u015E\u015C";
    "\u015A\u015A\u015A\u015A\u015A\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176";
    "\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u03F2\u03F2\u03F2\u03F2";
    "\u03F2\u03F2\u03F2\u03F2\u03F4\364\364\364\364\364\364\364\u019C\u0176\u0176";
    "\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176";
    "\u0176\u0176\u0176\u0176\u0176\u0176\u03F6\u016E\u016E\u016E\u016E\u016E\u016E";
    "\u016E\u016E\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176";
    "\u0176\u0176\u0176\u0176\u0176\364\u0176\u0176\u0176\u0176\u0176\u0176\u0176";
    "\u0176\u0176\u0176\u0176\364\364\364\u014C\364\364\364\364\364\364\364\364";
    "\364\364\364\364\364\364\364\364\u0176\u0176\u0176\u0176\u0176\u0176\u03F8";
    "\u016E\360\360\360\360\360\360\360\u03FA\020\020\020\u03FC\u03FE\364\364\364";
    "\360\360\360\360\360\360\360\360\u037E\u0400\u0402\u03F6\u03F6\u03F6\u03F6";
    "\u03F6\u03F6\u03F6\u03FE\u03FC\u03FE\020\u02B8\u0404\034\u0406\u0408\020\u040A";
    "\u036A\u036A\u040C\020\u040E\u0312\u0410\u0412\u02B0\364\364\u0176\u0176\u01AE";
    "\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176\u0176";
    "\u0176\u0176\u0176\u0176\u0176\u0176\u01AE\u0414\u0376\u0416\016\020\022\u0418";
    "\026\030\u0192\u0192\u0192\u0192\u0192\034\036\040\054\056\056\056\056\056";
    "\056\056\056\056\056\056\056\060\062\u02CE\u02BE\022\020\226\226\226\226\226";
    "\u03A0\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226\226";
    "\226\226\226\226\226\344\364\226\226\226\364\226\226\226\364\226\226\226\364";
    "\226\u01CA\364\072\u041A\u014E\u02D6\u02F4\u0166\u030C\u01E8\364\364\364\364";
    "\u041C\u041E\u016E\364"
  ].

(* ov_cd00_A_DATA_text: CharacterData00.java lines 1683-1830,
   one Coq line per Java line, the text between
   the double quotes copied unchanged. *)
Definition ov_cd00_A_DATA_text : list string := [
    "\u4800\u100F\u4800\u100F\u4800\u100F\u5800\u400F\u5000\u400F\u5800\u400F\u6000";
    "\u400F\u5000\u400F\u5000\u400F\u5000\u400F\u6000\u400C\u6800\030\u6800\030";
    "\u2800\030\u2800\u601A\u2800\030\u6800\030\u6800\030\uE800\025\uE800\026\u6800";
    "\030\u2000\031\u3800\030\u2000\024\u3800\030\u3800\030\u1800\u3609\u1800\u3609";
    "\u3800\030\u6800\030\uE800\031\u6800\031\uE800\031\u6800\030\u6800\030\202";
    "\u7FE1\202\u7FE1\202\u7FE1\202\u7FE1\uE800\025\u6800\030\uE800\026\u6800\033";
    "\u6800\u5017\u6800\033\201\u7FE2\201\u7FE2\201\u7FE2\201\u7FE2\uE800\025\u6800";
    "\031\uE800\026\u6800\031\u4800\u100F\u4800\u100F\u5000\u100F\u3800\014\u6800";
    "\030\u2800\u601A\u2800\u601A\u6800\034\u6800\030\u6800\033\u6800\034\000\u7005";
    "\uE800\035\u6800\031\u4800\u1010\u6800\034\u6800\033\u2800\034\u2800\031\u1800";
    "\u060B\u1800\u060B\u6800\033\u07FD\u7002\u6800\030\u6800\030\u6800\033\u1800";
    "\u050B\000\u7005\uE800\036\u6800\u080B\u6800\u080B\u6800\u080B\u6800\030\202";
    "\u7001\202\u7001\202\u7001\u6800\031\202\u7001\u07FD\u7002\201\u7002\201\u7002";
    "\201\u7002\u6800\031\201\u7002\u061D\u7002\006\u7001\005\u7002\u07FF\uF001";
    "\u03A1\u7002\000\u7002\006\u7001\005\u7002\006\u7001\005\u7002\u07FD\u7002";
    "\u061E\u7001\006\u7001\u04F5\u7002\u034A\u7001\u033A\u7001\006\u7001\005\u7002";
    "\u0336\u7001\u0336\u7001\006\u7001\005\u7002\000\u7002\u013E\u7001\u032A\u7001";
    "\u032E\u7001\006\u7001\u033E\u7001\u067D\u7002\u034E\u7001\u0346\u7001\u0575";
    "\u7002\000\u7002\u034E\u7001\u0356\u7001\u05F9\u7002\u035A\u7001\u036A\u7001";
    "\006\u7001\005\u7002\u036A\u7001\000\u7002\000\u7002\005\u7002\u0366\u7001";
    "\u0366\u7001\006\u7001\005\u7002\u036E\u7001\000\u7002\000\u7005\000\u7002";
    "\u0721\u7002\000\u7005\000\u7005\012\uF001\007\uF003\011\uF002\012\uF001\007";
    "\uF003\011\uF002\011\uF002\006\u7001\005\u7002\u013D\u7002\u07FD\u7002\012";
    "\uF001\u067E\u7001\u0722\u7001\u05FA\u7001\000\u7002\u07FE\u7001\006\u7001";
    "\005\u7002\u0576\u7001\u07FE\u7001\u07FD\u7002\u07FD\u7002\006\u7001\005\u7002";
    "\u04F6\u7001\u0116\u7001\u011E\u7001\u07FD\u7002\u07FD\u7002\u07FD\u7002\u0349";
    "\u7002\u0339\u7002\000\u7002\u0335\u7002\u0335\u7002\000\u7002\u0329\u7002";
    "\000\u7002\u032D\u7002\u07FD\u7002\000\u7002\u0335\u7002\u07FD\u7002\000\u7002";
    "\u033D\u7002\000\u7002\u07FD\u7002\u0345\u7002\u034D\u7002\000\u7002\u034D";
    "\u7002\u0355\u7002\000\u7002\000\u7002\u0359\u7002\u0369\u7002\000\u7002\u07FD";
    "\u7002\u0369\u7002\u0369\u7002\u0115\u7002\u0365\u7002\u0365\u7002\u011D\u7002";
    "\000\u7002\u036D\u7002\000\u7002\000\u7005\000\u7002\000\u7004\000\u7004\000";
    "\u7004\u6800\u7004\u6800\u7004\000\u7004\000\u7004\000\u7004\u6800\033\u6800";
    "\033\u6800\u7004\u6800\u7004\000\u7004\u6800\033\u6800\u7004\u6800\033\000";
    "\u7004\u6800\033\u4000\u3006\u4000\u3006\u4000\u3006\u46B1\u3006\u7800\000";
    "\u7800\000\000\u7004\u05F9\u7002\u05F9\u7002\u05F9\u7002\u6800\030\u01D2\u7001";
    "\232\u7001\u6800\030\226\u7001\226\u7001\226\u7001\u7800\000\u0102\u7001\u7800";
    "\000\376\u7001\376\u7001\u07FD\u7002\202\u7001\u7800\000\202\u7001\231\u7002";
    "\225\u7002\225\u7002\225\u7002\u07FD\u7002\201\u7002\175\u7002\201\u7002\u0101";
    "\u7002\375\u7002\375\u7002\042\u7001\371\u7002\345\u7002\000\u7001\000\u7001";
    "\000\u7001\275\u7002\331\u7002\041\u7002\u0159\u7002\u0141\u7002\u07E5\u7002";
    "\u01D1\u7002\u0712\u7001\u0181\u7002\u6800\031\006\u7001\005\u7002\u07E6\u7001";
    "\000\u7002\u05FA\u7001\u05FA\u7001\u05FA\u7001\u0142\u7001\u0142\u7001\u0141";
    "\u7002\u0141\u7002\000\034\u4000\u3006\u4000\007\u4000\007\076\u7001\006\u7001";
    "\005\u7002\075\u7002\u7800\000\302\u7001\302\u7001\302\u7001\302\u7001\u7800";
    "\000\u7800\000\000\u7004\000\030\000\030\000\u7002\301\u7002\301\u7002\301";
    "\u7002\301\u7002\u07FD\u7002\000\u7002\000\030\u6800\024\u7800\000\u7800\000";
    "\u6800\034\u6800\034\u2800\u601A\u7800\000\u4000\u3006\u4000\u3006\u4000\u3006";
    "\u0800\024\u4000\u3006\u0800\030\u4000\u3006\u4000\u3006\u0800\030\u0800\u7005";
    "\u0800\u7005\u0800\u7005\u7800\000\u7800\000\u0800\u7005\u0800\u7005\u0800";
    "\030\u0800\030\u7800\000\u3000\u1010\u3000\u1010\u6800\031\u6800\031\u1000";
    "\031\u2800\030\u2800\030\u1000\u601A\u3800\030\u1000\030\u6800\034\u6800\034";
    "\u4000\u3006\u1000\030\u1000\u1010\u1000\030\u1000\030\u1000\030\u1000\u7005";
    "\u1000\u7005\u1000\u7004\u1000\u7005\u1000\u7005\u4000\u3006\u4000\u3006\u4000";
    "\u3006\u3000\u3409\u3000\u3409\u2800\030\u3000\030\u3000\030\u1000\030\u4000";
    "\u3006\u1000\u7005\u1000\030\u1000\u7005\u4000\u3006\u3000\u1010\u6800\034";
    "\u4000\u3006\u4000\u3006\u1000\u7004\u1000\u7004\u4000\u3006\u4000\u3006\u6800";
    "\034\u1800\u3609\u1800\u3609\u1000\u7005\u1000\034\u1000\034\u1000\u7005\u7800";
    "\000\u1000\u1010\u4000\u3006\u7800\000\u7800\000\u1000\u7005\u0800\u3409\u0800";
    "\u3409\u0800\u7005\u4000\u3006\u0800\u7004\u0800\u7004\u0800\u7004\u7800\000";
    "\u0800\u601A\u0800\u601A\u0800\u7004\u4000\u3006\u4000\u3006\u4000\u3006\u0800";
    "\030\u0800\030\u1000\u7005\u7800\000\u1000\033\u1000\u7005\u1000\u7005\u1000";
    "\u7004\u3000\u1010\u4000\u3006\u4000\u3006\000\u3008\u4000\u3006\000\u7005";
    "\000\u3008\000\u3008\000\u3008\u4000\u3006\000\u3008\u4000\u3006\000\u7005";
    "\u4000\u3006\000\u3749\000\u3749\000\030\000\u7004\000\u7005\u4000\u3006\u7800";
    "\000\000\u7005\000\u7005\u7800\000\u4000\u3006\u7800\000\u7800\000\000\u3008";
    "\000\u3008\u7800\000\000\u080B\000\u080B\000\u080B\000\u06EB\000\034\u2800";
    "\u601A\000\u7005\000\030\u7800\000\u4000\u3006\000\030\u7800\000\000\030\u2800";
    "\u601A\000\034\000\u7005\u4000\u3006\000\u7005\000\u074B\000\u080B\000\u080B";
    "\u6800\034\u6800\034\u7800\000\u7800\000\000\030\u6800\u050B\u6800\u050B\u6800";
    "\u04AB\u6800\u04AB\u6800\u04AB\000\034\000\030\000\u7005\000\u3008\000\u3006";
    "\000\u3006\000\u3008\000\u7005\000\u3008\000\u7005\000\034\000\u080B\000\u7005";
    "\000\u080B\000\034\u7800\000\u2800\u601A\000\u7004\u4000\u3006\u4000\u3006";
    "\000\030\000\u3609\000\u3609\000\u7004\u7800\000\000\034\000\034\000\030\000";
    "\034\000\u3409\000\u3409\000\u3008\000\u3008\u4000\u3006\000\034\000\034\u7800";
    "\000\000\034\000\030\u4000\u3006\000\u3008\000\u3008\000\u7005\u07FE\u7001";
    "\u07FE\u7001\u7800\000\u07FE\u7001\u07FD\uF002\u07FD\uF002\u07FD\uF002\000";
    "\030\000\u7004\u07FD\uF002\000\030\000\u070B\000\u070B\000\u070B\000\u070B";
    "\000\u042B\000\u054B\000\u080B\000\u080B\u7800\000\042\u7001\042\u7001\041";
    "\u7002\041\u7002\u6800\024\000\u7005\u6000\u400C\000\u7005\000\u7005\uE800";
    "\025\uE800\026\u7800\000\000\u746A\000\u746A\000\u746A\000\u7005\u4000\u3006";
    "\000\u3008\000\u3008\000\030\u6800\u060B\u6800\u060B\u6800\024\u6800\030\u6800";
    "\030\u4000\u3006\u4800\u1010\u4000\u3006\000\u7005\000\u7004\000\u7005\u4000";
    "\u3006\u4000\u3006\000\u7005\000\u04EB\u7800\000\u4000\007\u4000\u3006\000";
    "\u3008\000\u7005\000\u3008\u4000\u3006\u07FD\u7002\u7800\000\u07FE\u7001\u7800";
    "\000\000\u7005\000\u3008\000\u7004\000\u7002\000\u7004\u07FD\u7002\000\u7002";
    "\000\u7004\u07FD\u7002\355\u7002\u07FE\u7001\000\u7002\u07E1\u7002\u07E1\u7002";
    "\u07E2\u7001\u07E2\u7001\u07FD\u7002\u07E1\u7002\u7800\000\u07E2\u7001\u06D9";
    "\u7002\u06D9\u7002\u06A9\u7002\u06A9\u7002\u0671\u7002\u0671\u7002\u0601\u7002";
    "\u0601\u7002\u0641\u7002\u0641\u7002\u0609\u7002\u0609\u7002\u07FF\uF003\u07FF";
    "\uF003\u06DA\u7001\u06DA\u7001\u07FF\uF003\u6800\033\u07FD\u7002\u6800\033";
    "\u06AA\u7001\u06AA\u7001\u0672\u7001\u0672\u7001\u7800\000\u6800\033\u07FD";
    "\u7002\u07E5\u7002\u0642\u7001\u0642\u7001\u07E6\u7001\u6800\033\u0602\u7001";
    "\u0602\u7001\u060A\u7001\u060A\u7001\u6800\033\u7800\000\u6000\u400C\u6000";
    "\u400C\u6000\u400C\u6000\014\u6000\u400C\u4800\u1010\u4800\u1010\u4800\u1010";
    "\000\u1010\u0800\u1010\u6800\024\u6800\024\u6800\035\u6800\036\u6800\025\u6800";
    "\035\u6000\u400D\u5000\u400E\u7800\u1010\u7800\u1010\u7800\u1010\u3800\014";
    "\u2800\030\u2800\030\u2800\030\u6800\030\u6800\030\uE800\035\uE800\036\u6800";
    "\030\u6800\030\u6800\030\u6800\030\u6800\u5017\u6800\u5017\u6800\030\u3800";
    "\031\uE800\025\uE800\026\u6800\030\u6800\030\u6800\030\u6800\031\u6800\030";
    "\u6800\030\u6000\u400C\u4800\u1010\u4800\u1010\u4800\u1010\u7800\000\u1800";
    "\u060B\000\u7004\u2000\031\u2000\031\u6800\031\uE800\025\uE800\026\000\u7004";
    "\u1800\u040B\u1800\u040B\000\u7004\u7800\000\u2800\u601A\u7800\000\u4000\u3006";
    "\u4000\007\u4000\007\u4000\u3006\u4000\007\u4000\007\000\u7001\u6800\034\u6800";
    "\034\000\u7001\000\u7002\000\u7001\000\u7001\000\u7002\u6800\031\000\u7001";
    "\u6800\034\u6800\034\u07FE\u7001\u6800\034\u2800\034\000\u7002\162\u7001\000";
    "\u7001\000\u7005\000\u7002\u6800\031\000\u7001\u6800\034\u6800\031\161\u7002";
    "\000\034\102\u742A\102\u742A\102\u780A\102\u780A\101\u762A\101\u762A\101\u780A";
    "\101\u780A\000\u780A\000\u780A\000\u780A\006\u7001\005\u7002\000\u742A\000";
    "\u780A\u6800\u06EB\u6800\031\u6800\034\u6800\034\u6800\034\u6800\031\u6800";
    "\034\u6800\034\u6800\034\u6800\031\uE800\031\uE800\031\uE800\031\u2000\031";
    "\u2800\031\u6800\034\u6800\034\u6800\034\uE800\025\uE800\026\u6800\034\000";
    "\034\u6800\034\u6800\034\u6800\034\u6800\034\000\034\u6800\034\u6800\034\u6800";
    "\034\u6800\034\u6800\034\u6800\034\u6800\u042B\u6800\u042B\u6800\u05AB\u6800";
    "\u05AB\u1800\u072B\u1800\u072B\152\034\152\034\152\034\152\034\151\034\151";
    "\034\u6800\u06CB\u6800\u040B\u6800\u040B\u6800\u040B\u6800\u040B\u6800\u058B";
    "\u6800\u058B\u6800\u058B\u6800\u058B\u6800\u042B\u6800\034\u6800\031\u6800";
    "\031\u6800\031\u6800\031\u6800\031\u6800\031\u6800\031\u6800\034\u6800\034";
    "\u6800\034\u6800\034\u6800\034\u6800\034\u6800\034\u6800\034\u6800\034\u6800";
    "\034\u6800\034\u6800\031\000\034\u6800\034\u6800\034\u6800\034\u6800\034\u6800";
    "\034\u6800\034\u6800\034\u6800\034\u6800\034\u6800\034\u6800\034\u6800\034";
    "\u6800\034\u6800\u056B\u6800\u056B\u6800\u06EB\u6800\u06EB\uE800\031\uE800";
    "\025\uE800\026\u6800\031\u6800\031\u6800\031\uE800\026\uE800\025\uE800\034";
    "\u6800\034\005\u7002\u07FE\u7001\000\u7002\u6800\034\u6800\034\006\u7001\005";
    "\u7002\u4000\u3006\u7800\000\u6800\030\u6800\030\u6800\u080B\u7800\000\u07FD";
    "\u7002\uE800\035\uE800\036\u6800\030\u6800\024\u6800\030\u6800\u7004\u6800";
    "\025\u6800\030\u6800\030\uE800\025\uE800\026\u6800\024\u6800\034\000\u7004";
    "\000\u7005\000\u772A\u6800\024\u6800\025\u6800\026\u6800\026\u6800\034\000";
    "\u740A\000\u740A\000\u740A\u6800\024\000\u7004\000\u764A\000\u776A\000\u748A";
    "\000\u7004\000\u7005\u6800\030\u4000\u3006\u6800\033\u6800\033\000\u7004\000";
    "\u7004\000\u7005\000\u7005\u6800\030\000\u05EB\000\u05EB\000\u042B\000\u042B";
    "\000\u044B\000\u056B\000\u068B\000\u080B\u6800\034\u6800\u048B\u6800\u048B";
    "\u6800\u048B\000\034\000\034\000\034\u6800\u080B\000\u7005\000\u7005\000\u7004";
    "\u6800\030\u4000\007\u6800\030\u6800\030\u6800\u7004\000\u776A\000\u776A\000";
    "\u776A\000\u762A\u6800\033\u6800\u7004\u6800\u7004\000\033\000\033\006\u7001";
    "\u0741\u7002\000\u7002\u0742\u7001\u07FE\u7001\005\u7002\u7800\000\u7800\000";
    "\000\u7002\000\u7004\006\u7001\005\u7002\000\u7005\u2800\u601A\u2800\034\000";
    "\u3008\000\u3008\000\u7004\000\u3008\000\u7002\000\033\000\u3008\000\030\000";
    "\023\000\023\000\022\000\022\000\u7005\000\u7705\000\u7005\000\u76E5\000\u7545";
    "\000\u7005\000\u75C5\000\u7005\000\u7005\000\u76A5\000\u7005\000\u7665\000";
    "\u7005\000\u75A5\u4000\u3006\u0800\u7005\u0800\u7005\u2000\031\u1000\033\u1000";
    "\033\u1000\033\u7800\000\u6800\026\u6800\025\u1000\u601A\u6800\034\u4000\u3006";
    "\u4000\u3006\u6800\030\u6800\025\u6800\026\u6800\030\u6800\024\u6800\u5017";
    "\u6800\u5017\u6800\025\u6800\u5017\u6800\u5017\u3800\030\u7800\000\u6800\030";
    "\u3800\030\u6800\024\uE800\025\uE800\026\u2800\030\u2000\031\u2000\024\u6800";
    "\031\u7800\000\u6800\030\u2800\u601A\u7800\000\u4800\u1010\u6800\030\u2800";
    "\030\u6800\030\u2000\031\u6800\031\u6800\033\u7800\000\u6800\u1010\u6800\u1010";
    "\u6800\u1010"
  ].

Close Scope string_scope.

(* --- CharacterData00's tables, as its class initializer builds them. *)

Record ov_cd00_tables : Type := {
  cd00_X : list Z;   (* char X[] *)
  cd00_Y : list Z;   (* char Y[] *)
  cd00_A : list Z    (* int A[1056] *)
}.

(* An int as Java holds it: the value modulo 2^32, read as signed. *)
Definition ov_int32 (z : Z) : Z :=
  let m := z mod 4294967296 in if m <? 2147483648 then m else m - 4294967296.

(* The static initializer's loop: `while (i < (1056 * 2)) { int entry =
   data[i++] << 16; A[j++] = entry | data[i++]; }`, for n pairs.  None if
   data runs out (Java: ArrayIndexOutOfBoundsException). *)
Fixpoint ov_cd00_fill (n : nat) (data : list Z) : option (list Z) :=
  match n with
  | O => Some []
  | S n' =>
      match data with
      | hi :: lo :: rest =>
          ov_cons_opt (Z.lor (ov_int32 (Z.shiftl hi 16)) lo)
                      (ov_cd00_fill n' rest)
      | _ => None
      end
  end.

(* X, Y (the literals' chars, `.toCharArray()`) and A (filled from
   A_DATA.toCharArray()).  None if a literal does not decode or the fill
   runs out. *)
Definition ov_cd00_load : option ov_cd00_tables :=
  match ov_java_literals ov_cd00_X_text, ov_java_literals ov_cd00_Y_text,
        ov_java_literals ov_cd00_A_DATA_text with
  | Some x, Some y, Some data =>
      match ov_cd00_fill 1056 data with
      | Some a => Some {| cd00_X := x; cd00_Y := y; cd00_A := a |}
      | None => None
      end
  | _, _, _ => None
  end.

(* CharacterData00.getProperties(ch): `char offset = (char)ch;
   int props = A[Y[X[offset>>5]|((offset>>1)&0xF)]|(offset&0x1)];` *)
Definition ov_cd00_get_properties (t : ov_cd00_tables) (ch : Z) : option Z :=
  let offset := ov_to_char ch in
  match ov_at (cd00_X t) (Z.shiftr offset 5) with
  | None => None
  | Some x =>
      match ov_at (cd00_Y t) (Z.lor x (Z.land (Z.shiftr offset 1) 15)) with
      | None => None
      | Some y => ov_at (cd00_A t) (Z.lor y (Z.land offset 1))
      end
  end.

(* CharacterData00.digit(ch, radix):
   `int value = -1;
    if (radix >= MIN_RADIX && radix <= MAX_RADIX) {
      int val = getProperties(ch); int kind = val & 0x1F;
      if (kind == DECIMAL_DIGIT_NUMBER) value = ch + ((val & 0x3E0) >> 5) & 0x1F;
      else if ((val & 0xC00) == 0x00000C00) value = (ch + ((val & 0x3E0) >> 5) & 0x1F) + 10;
    }
    return (value < radix) ? value: -1;`
   (Java's + binds tighter than &: `ch + k & 0x1F` is `(ch + k) & 0x1F`.) *)
Definition ov_cd00_digit (t : ov_cd00_tables) (ch radix : Z) : option Z :=
  let ret (value : Z) := Some (if value <? radix then value else -1) in
  if (ov_min_radix <=? radix) && (radix <=? ov_max_radix) then
    match ov_cd00_get_properties t ch with
    | None => None
    | Some val =>
        let kind := Z.land val 31 in
        let off := Z.shiftr (Z.land val 992) 5 in
        if kind =? ov_decimal_digit_number then
          ret (Z.land (ch + off) 31)
        else if Z.land val 3072 =? 3072 then
          ret (Z.land (ch + off) 31 + 10)
        else ret (-1)
    end
  else ret (-1).

(* CharacterData00.isDigit(ch): (getProperties(ch) & 0x1F) ==
   DECIMAL_DIGIT_NUMBER. *)
Definition ov_cd00_is_digit (t : ov_cd00_tables) (ch : Z) : option bool :=
  match ov_cd00_get_properties t ch with
  | None => None
  | Some p => Some (Z.land p 31 =? ov_decimal_digit_number)
  end.

(* Character.digit(char ch, int radix) = digit((int)ch, radix) =
   CharacterData.of(ch).digit(ch, radix), for a UTF-16 unit ch in
   0..65535.  CharacterData.of: `ch >>> 8 == 0` gives
   CharacterDataLatin1; otherwise `ch >>> 16` is 0 for a char, which
   gives CharacterData00 (the surrogates D800..DFFF included).  cd00 is
   CharacterData00's tables, used only on that branch.  None: ch is no
   char, or a table cannot be read (not decided here). *)
Definition ov_java_digit (cd00 : option ov_cd00_tables) (ch radix : Z)
  : option Z :=
  if (ch <? 0) || (65535 <? ch) then None
  else if Z.shiftr ch 8 =? 0 then ov_latin1_digit ch radix
  else match cd00 with
       | Some t => ov_cd00_digit t ch radix
       | None => None
       end.

(* Character.isDigit(char ch), the same dispatch. *)
Definition ov_java_is_digit (cd00 : option ov_cd00_tables) (ch : Z)
  : option bool :=
  if (ch <? 0) || (65535 <? ch) then None
  else if Z.shiftr ch 8 =? 0 then Some (ov_latin1_is_digit ch)
  else match cd00 with
       | Some t => ov_cd00_is_digit t ch
       | None => None
       end.

(* Character.digit(u, 10) on one UTF-16 unit, with CharacterData00's
   tables as its class initializer builds them. *)
Definition ov_java_digit10 (u : Z) : option Z :=
  ov_java_digit ov_cd00_load u 10.

(* ------------------------------------------------------------------ *)
(* Integer readers: Integer.parseInt and Long.parseLong.               *)
(* ------------------------------------------------------------------ *)

(* What a number reader says.  nr_unmodelled is not CQL's answer: a
   Character.digit table could not be read (ov_java_digit gave None);
   ov_java_digit10_total states that this never happens for a char. *)
Inductive ov_num_read : Type :=
| nr_ok (z : Z)
| nr_bad
| nr_unmodelled.

(* The digit loop of parseInt / parseLong, radix 10, accumulating
   negatively: `int digit = Character.digit(s.charAt(i++), radix);
   if (digit < 0 || result < multmin) throw; result *= radix;
   if (result < limit + digit) throw; result -= digit;`.  dig is
   Character.digit(., 10).  Java's int / long arithmetic never overflows
   in this loop (that is what multmin and limit guard), so Z gives the
   same numbers. *)
Fixpoint ov_int_loop (dig : Z -> option Z) (limit multmin : Z) (us : list Z)
    (result : Z) : ov_num_read :=
  match us with
  | [] => nr_ok result
  | u :: r =>
      match dig u with
      | None => nr_unmodelled
      | Some d =>
          if (d <? 0) || (result <? multmin) then nr_bad
          else if result * 10 <? limit + d then nr_bad
          else ov_int_loop dig limit multmin r (result * 10 - d)
      end
  end.

(* Java's parseInt(s, 10) / parseLong(s, 10) on the UTF-16 units of the
   text, for the range [lo, hi] (lo = MIN_VALUE, hi = MAX_VALUE): an
   empty text is refused; a first unit below '0' must be '-' or '+' and
   not alone; then the loop above with limit -hi, or lo after '-', and
   multmin = limit / 10 (Java's division, rounding toward zero).
   CharacterData00's tables are built once (as Java's class initializer
   does) and used for every unit. *)
Definition ov_read_java_integer (lo hi : Z) (us : list Z) : ov_num_read :=
  let cd00 := ov_cd00_load in
  let dig (u : Z) := ov_java_digit cd00 u 10 in
  let run (negative : bool) (limit : Z) (ds : list Z) :=
    match ov_int_loop dig limit (Z.quot limit 10) ds 0 with
    | nr_ok result => nr_ok (if negative then result else - result)
    | x => x
    end in
  match us with
  | [] => nr_bad
  | first :: rest =>
      if first <? 48 then
        if first =? 45 then
          match rest with [] => nr_bad | _ => run true lo rest end
        else if first =? 43 then
          match rest with [] => nr_bad | _ => run false (- hi) rest end
        else nr_bad
      else run false (- hi) us
  end.

Definition ov_int_min : Z := - 2147483648.
Definition ov_int_max : Z := 2147483647.
Definition ov_long_min : Z := - 9223372036854775808.
Definition ov_long_max : Z := 9223372036854775807.

(* ------------------------------------------------------------------ *)
(* Float reader: Float.parseFloat, accept or refuse.                   *)
(* ------------------------------------------------------------------ *)

(* String.trim: bytes 0..32 removed at both ends. *)
Fixpoint ov_drop_ws (l : list ascii) : list ascii :=
  match l with
  | c :: r => if Nat.leb (ov_byte c) 32 then ov_drop_ws r else l
  | [] => []
  end.

Definition ov_trim (l : list ascii) : list ascii :=
  rev (ov_drop_ws (rev (ov_drop_ws l))).

Definition ov_drop_sign (l : list ascii) : list ascii :=
  match l with
  | c :: r => if ov_in c "+-" then r else l
  | [] => []
  end.

(* At most one of f F d D, then the end. *)
Definition ov_float_suffix (l : list ascii) : bool :=
  match l with
  | [] => true
  | [c] => ov_in c "fFdD"
  | _ => false
  end.

(* After the e/E or p/P: an optional sign, one or more decimal digits,
   then the optional suffix. *)
Definition ov_float_exponent (l : list ascii) : bool :=
  let (ds, rest) := ov_span ov_is_digit (ov_drop_sign l) in
  andb (ov_nonempty ds) (ov_float_suffix rest).

(* Decimal form: digits, an optional "." and digits, at least one digit
   in all; then an optional exponent e/E; then the optional suffix. *)
Definition ov_float_decimal (l : list ascii) : bool :=
  let (d1, r1) := ov_span ov_is_digit l in
  let '(d2, r2) :=
    match r1 with
    | c :: r => if Ascii.eqb c "."%char then ov_span ov_is_digit r
                else ([], r1)
    | [] => ([], [])
    end in
  andb (orb (ov_nonempty d1) (ov_nonempty d2))
    (match r2 with
     | c :: r => if ov_in c "eE" then ov_float_exponent r
                 else ov_float_suffix r2
     | [] => true
     end).

(* Hexadecimal form after "0x" / "0X": hex digits, an optional "." and
   hex digits, at least one hex digit in all; then p/P and an exponent
   (required); then the optional suffix. *)
Definition ov_float_hex (l : list ascii) : bool :=
  let (h1, r1) := ov_span ov_is_hex l in
  let '(h2, r2) :=
    match r1 with
    | c :: r => if Ascii.eqb c "."%char then ov_span ov_is_hex r
                else ([], r1)
    | [] => ([], [])
    end in
  andb (orb (ov_nonempty h1) (ov_nonempty h2))
    (match r2 with
     | c :: r => andb (ov_in c "pP") (ov_float_exponent r)
     | [] => false
     end).

(* The text, trimmed, is: an optional sign, then "NaN", "Infinity", a
   hexadecimal form or a decimal form, and nothing more. *)
Definition ov_float_ok (s : string) : bool :=
  let l := ov_drop_sign (ov_trim (list_ascii_of_string s)) in
  if list_eq_dec ascii_dec l (list_ascii_of_string "NaN") then true
  else if list_eq_dec ascii_dec l (list_ascii_of_string "Infinity") then true
  else
    match l with
    | z :: x :: r =>
        if andb (Ascii.eqb z "0"%char) (ov_in x "xX") then ov_float_hex r
        else ov_float_decimal l
    | _ => ov_float_decimal l
    end.

(* ------------------------------------------------------------------ *)
(* Values, errors, and reading one option.                             *)
(* ------------------------------------------------------------------ *)

Inductive ov_value : Type :=
| ov_bool (b : bool)
| ov_int (z : Z)          (* a Java int *)
| ov_long (z : Z)         (* a Java long *)
| ov_float (text : string)(* the accepted text, as written; see statement.md *)
| ov_char (u : Z)         (* one UTF-16 unit, 0..65535 (a Java char) *)
| ov_string (s : string)  (* the text's bytes (well-formed UTF-8) *)
| ov_prover_name (p : ov_prover).

(* The value has the type the option is read as. *)
Definition ov_has_type (x : ov_value) (t : ov_type) : Prop :=
  match x, t with
  | ov_bool _, ot_bool => True
  | ov_int z, ot_int => ov_int_min <= z <= ov_int_max
  | ov_long z, ot_long => ov_long_min <= z <= ov_long_max
  | ov_float _, ot_float => True
  | ov_char u, ot_char => 0 <= u <= 65535
  | ov_string _, ot_string => True
  | ov_string _, ot_as_written => True
  | ov_prover_name _, ot_prover => True
  | _, _ => False
  end.

(* Which block a complaint is about. *)
Inductive ov_where : Type :=
| ovw_program     (* the program's top-level options block *)
| ovw_expression. (* an expression's own options block *)

Inductive ov_error : Type :=
| ove_two_bindings (w : ov_where) (key v old : string)
    (* key given v after old, v <> old (CQL: Util.toMapSafely, "Two
       distinct bindings for key: v and old") *)
| ove_unknown_option (w : ov_where) (key : string)
    (* key names no option (CQL: CqlOption.valueOf, "No enum constant") *)
| ove_not_bool (w : ov_where) (key value : string)
    (* getBoolean: "neither true nor false" *)
| ove_bad_number (w : ov_where) (key value : string)
    (* getInteger / getLong / getFloat: Java's NumberFormatException *)
| ove_bad_char (w : ov_where) (key value : string)
    (* getChar: "Expected a character, instead received..." *)
| ove_bad_prover (w : ov_where) (key value : string)
    (* getDPName: "No enum constant...ProverName..." *)
| ove_unmodelled (w : ov_where) (key value : string).
    (* not a CQL answer: the value's bytes are not
       well-formed UTF-8.  (Also the int / long readers' answer if a
       Character.digit table could not be read, which
       ov_java_digit10_total rules out.) *)

Inductive ov_read (A : Type) : Type :=
| ovr_ok (a : A)
| ovr_err (e : ov_error).

Arguments ovr_ok {A} a.
Arguments ovr_err {A} e.

(* Read the text v given for the option key, of type t.  v is first
   decoded to Java text (UTF-16 units); bytes that are not well-formed
   UTF-8 are not decided here (ove_unmodelled).  The int, long and char
   readers work on the units; the others on the bytes, which for
   well-formed UTF-8 give the same answers. *)
Definition ov_read_value (w : ov_where) (key : string) (t : ov_type)
    (v : string) : ov_read ov_value :=
  match ov_utf8_decode v with
  | None => ovr_err (ove_unmodelled w key v)
  | Some us =>
  let num (lo hi : Z) (mk : Z -> ov_value) :=
    match ov_read_java_integer lo hi us with
    | nr_ok z => ovr_ok (mk z)
    | nr_bad => ovr_err (ove_bad_number w key v)
    | nr_unmodelled => ovr_err (ove_unmodelled w key v)
    end in
  match t with
  | ot_bool =>
      match Spec.base_mapping_eqs.opt_bool v with
      | Some b => ovr_ok (ov_bool b)
      | None => ovr_err (ove_not_bool w key v)
      end
  | ot_int => num ov_int_min ov_int_max ov_int
  | ot_long => num ov_long_min ov_long_max ov_long
  | ot_float =>
      if ov_float_ok v then ovr_ok (ov_float v)
      else ovr_err (ove_bad_number w key v)
  | ot_char =>
      (* getChar: s.length() != 1 refused, else s.charAt(0) *)
      match us with
      | [u] => ovr_ok (ov_char u)
      | _ => ovr_err (ove_bad_char w key v)
      end
  | ot_string => ovr_ok (ov_string v)
  | ot_prover =>
      match ov_read_prover v with
      | Some p => ovr_ok (ov_prover_name p)
      | None => ovr_err (ove_bad_prover w key v)
      end
  | ot_as_written => ovr_ok (ov_string v)
  end
  end.

(* One entry key = v of a block: the name, then the value.  CQL: in the
   constructor CqlOptions(map, defaults), CqlOption.valueOf(key), then
   getFromMap. *)
Definition ov_read_option (w : ov_where) (key v : string)
  : ov_read ov_value :=
  match ov_type_of key with
  | None => ovr_err (ove_unknown_option w key)
  | Some t => ov_read_value w key t v
  end.

(* ------------------------------------------------------------------ *)
(* Reading a block.                                                    *)
(* ------------------------------------------------------------------ *)

(* A block's values: each key once, in the order of its first entry. *)
Definition ov_values : Type := list (string * ov_value).

Fixpoint ov_lookup (k : string) (vs : ov_values) : option ov_value :=
  match vs with
  | [] => None
  | (k', x) :: vs' => if String.eqb k k' then Some x else ov_lookup k vs'
  end.

(* The entries of b in written order, skipping a key already read
   (seen); the first entry that cannot be read is the answer. *)
Fixpoint ov_read_entries (w : ov_where) (seen : list string)
    (b : Spec.base_mapping_eqs.opt_block) : ov_read ov_values :=
  match b with
  | [] => ovr_ok []
  | (k, v) :: b' =>
      if existsb (String.eqb k) seen then ov_read_entries w seen b'
      else
        match ov_read_option w k v with
        | ovr_err e => ovr_err e
        | ovr_ok x =>
            match ov_read_entries w (k :: seen) b' with
            | ovr_err e => ovr_err e
            | ovr_ok r => ovr_ok ((k, x) :: r)
            end
        end
  end.

(* A whole block: first made a map (Util.toMapSafely: a key given two
   distinct values is refused), then each key read in the map's order
   (a LinkedHashMap: order of first entry).  For the program's block
   both happen in the Program constructor. *)
Definition ov_read_block (w : ov_where) (b : Spec.base_mapping_eqs.opt_block)
  : ov_read ov_values :=
  match Spec.base_mapping_eqs.two_bindings b with
  | Some (k, v, old) => ovr_err (ove_two_bindings w k v old)
  | None => ov_read_entries w [] b
  end.

(* The program's top-level block. *)
Definition ov_read_program (prog_opts : Spec.base_mapping_eqs.opt_block)
  : ov_read ov_values :=
  ov_read_block ovw_program prog_opts.

(* An expression's own block when the expression is parsed: only made a
   map (the parser's Util.toMapSafely); None: no complaint. *)
Definition ov_own_parse (own_opts : Spec.base_mapping_eqs.opt_block)
  : option ov_error :=
  match Spec.base_mapping_eqs.two_bindings own_opts with
  | Some (k, v, old) => Some (ove_two_bindings ovw_expression k v old)
  | None => None
  end.

(* An expression's own block when its values are read (CQL: new
   CqlOptions(options, env.defaults)): every key of the block is read,
   whether or not the expression uses it. *)
Definition ov_read_own (own_opts : Spec.base_mapping_eqs.opt_block)
  : ov_read ov_values :=
  ov_read_block ovw_expression own_opts.

(* The value in force for one expression: its own if its block names the
   option, else the program's, else None (the caller then uses the
   option's default, CQL's getDefault).  CQL: new CqlOptions(map,
   env.defaults) copies env.defaults = the program's options (laid over
   initialOptions, which hold no entries) and puts the own values over
   them; getOrDefault returns the entry, else the default. *)
Definition ov_get (prog own : ov_values) (k : string) : option ov_value :=
  match ov_lookup k own with
  | Some x => Some x
  | None => ov_lookup k prog
  end.

(* One option of an expression's own block read on its own, before the
   whole block is read.  CQL: Exp.getOrDefault(env, op) =
   env.defaults.getOrDefault(options(), op), which reads the own map's
   text with getFromMap only if the map has the key op, else takes the
   program's value (already read) or the default.  None: no complaint
   (the key is absent, or its text is read). *)
Definition ov_read_own_key (own_opts : Spec.base_mapping_eqs.opt_block)
    (k : string) : option ov_error :=
  match Spec.base_mapping_eqs.opt_lookup k own_opts with
  | Some v =>
      match ov_read_option ovw_expression k v with
      | ovr_err e => Some e
      | ovr_ok _ => None
      end
  | None => None
  end.

(* Where an expression is evaluated from; this decides which single
   options of its own block are read before its evaluation proper.
   - ovp_declaration: a top-level declaration of the program (an entry of
     env.prog.exps), evaluated by the driver's call: Util.timeout(() ->
     exp.eval(env, false), (Long) exp.getOrDefault(env,
     CqlOption.timeout) * 1000, ""), so its own timeout is read, then
     Exp.eval reads its own always_reload, then eval0 runs.
   - ovp_nested: a sub-expression written inside another expression,
     evaluated by its parent's eval0 through Exp.eval (for example
     F.eval(env, false), I.eval(env, false) in unit and counit,
     schema.eval(env, isC) and k.eval(env, isC) in an instance literal):
     Exp.eval reads its own always_reload, then eval0 runs.  The driver
     never reads a sub-expression's timeout. *)
Inductive ov_place : Type :=
| ovp_declaration
| ovp_nested.

(* The options of an expression's own block read one at a time before
   its evaluation proper, in this order. *)
Definition ov_early_keys (p : ov_place) : list string :=
  match p with
  | ovp_declaration => ["timeout"; "always_reload"]%string
  | ovp_nested => ["always_reload"]%string
  end.

(* The first complaint of those early reads, if any. *)
Definition ov_read_early (p : ov_place)
    (own_opts : Spec.base_mapping_eqs.opt_block) : option ov_error :=
  fold_left
    (fun acc k => match acc with
                  | Some e => Some e
                  | None => ov_read_own_key own_opts k
                  end)
    (ov_early_keys p) None.

(* The same for a top-level declaration (the names used so far). *)
Definition ov_own_early_keys : list string := ov_early_keys ovp_declaration.

Definition ov_read_own_early (own_opts : Spec.base_mapping_eqs.opt_block)
  : option ov_error :=
  ov_read_early ovp_declaration own_opts.

(* The steps of this piece for one expression whose own block is read
   when it is evaluated (CQL: eval0 builds new CqlOptions(options,
   env.defaults); unit, counit, mapping literal, Sigma, instance
   literal), in CQL's order, on a first run of the program, for an
   evaluation that reaches eval0:
     1. its own block made a map when the program text is parsed;
     2. the program's block read when the Program is built;
     3. the early reads of ov_early_keys p, one key at a time:
        for a declaration its own timeout (the driver's call), then its
        own always_reload (Exp.eval); for a sub-expression only its own
        always_reload (Exp.eval);
     4. its own block's values read, every key in written order (eval0).
   Not here, and placed by a caller that models them: CQL's typing
   checks a declaration's option names ("Option not allowed") between
   steps 2 and 3; eval0's own work before it builds the CqlOptions (for
   an instance literal: evaluating its schema and imports, checking its
   generators and equations; for unit and counit: evaluating F and I)
   falls between steps 3 and 4; for a sub-expression, its parent's
   steps and work before the parent evaluates it fall between steps 2
   and 3.  A caller that models any of these must compose ov_own_parse,
   ov_read_program, ov_read_early and ov_read_own itself. *)
Definition ov_expr_options_at (p : ov_place)
    (prog_opts own_opts : Spec.base_mapping_eqs.opt_block)
  : ov_read (ov_values * ov_values) :=
  match ov_own_parse own_opts with
  | Some e => ovr_err e
  | None =>
      match ov_read_program prog_opts with
      | ovr_err e => ovr_err e
      | ovr_ok pv =>
          match ov_read_early p own_opts with
          | Some e => ovr_err e
          | None =>
              match ov_read_own own_opts with
              | ovr_err e => ovr_err e
              | ovr_ok ov => ovr_ok (pv, ov)
              end
          end
      end
  end.

(* A top-level declaration (its own timeout, then its own always_reload,
   then its whole own block). *)
Definition ov_expr_options (prog_opts own_opts : Spec.base_mapping_eqs.opt_block)
  : ov_read (ov_values * ov_values) :=
  ov_expr_options_at ovp_declaration prog_opts own_opts.

(* A sub-expression evaluated by its parent (its own always_reload, then
   its whole own block; its own timeout only in written order, inside
   the whole block). *)
Definition ov_expr_options_nested
    (prog_opts own_opts : Spec.base_mapping_eqs.opt_block)
  : ov_read (ov_values * ov_values) :=
  ov_expr_options_at ovp_nested prog_opts own_opts.

(* The same for an expression whose own block is read whole during
   typing (CQL: InstExpColim, new CqlOptions(options, G.prog.options)
   in its typing): steps 1, 2 and 4 above.  The early reads of step 3
   (for a declaration or a sub-expression alike) come later, at
   evaluation, and cannot fail once step 4 has succeeded, since they read
   the same texts with the same readers. *)
Definition ov_expr_options_typing
    (prog_opts own_opts : Spec.base_mapping_eqs.opt_block)
  : ov_read (ov_values * ov_values) :=
  match ov_own_parse own_opts with
  | Some e => ovr_err e
  | None =>
      match ov_read_program prog_opts with
      | ovr_err e => ovr_err e
      | ovr_ok pv =>
          match ov_read_own own_opts with
          | ovr_err e => ovr_err e
          | ovr_ok ov => ovr_ok (pv, ov)
          end
      end
  end.

(* ------------------------------------------------------------------ *)
(* What the readers guarantee.                                         *)
(* ------------------------------------------------------------------ *)

(* "us is a Java decimal integer text for z": an optional sign + or -
   (units 43, 45), then one or more units each of which is a decimal
   digit (Character.digit(u, 10) is a value d >= 0), nothing else; z is
   the number the digit values write, negated after "-". *)
Definition ov_java_int_units (us : list Z) (z : Z) : Prop :=
  exists sign ds vs,
    us = sign ++ ds
    /\ ds <> []
    /\ Forall2 (fun u d => ov_java_digit10 u = Some d /\ 0 <= d) ds vs
    /\ ((sign = [] /\ z = ov_digits_value vs)
        \/ (sign = [43] /\ z = ov_digits_value vs)
        \/ (sign = [45] /\ z = - ov_digits_value vs)).

(* The same for a value's bytes: they are well-formed UTF-8 and their
   UTF-16 units are such a text. *)
Definition ov_java_int_text (s : string) (z : Z) : Prop :=
  exists us, ov_utf8_decode s = Some us /\ ov_java_int_units us z.

(* Boolean: accepted exactly when the text, lower-cased, is "true" or
   "false" (Spec.base_mapping_eqs.opt_bool); refused otherwise. *)
Definition ov_bool_spec : Prop :=
  forall w key v,
    ov_utf8_decode v <> None ->
    (forall b, Spec.base_mapping_eqs.opt_bool v = Some b ->
       ov_read_value w key ot_bool v = ovr_ok (ov_bool b))
    /\ (Spec.base_mapping_eqs.opt_bool v = None ->
       ov_read_value w key ot_bool v = ovr_err (ove_not_bool w key v)).

(* Lower-casing as getBoolean does: "true" and "false" in any mix of
   letter case. *)
Definition ov_bool_any_case : Prop :=
  forall v b,
    Spec.base_mapping_eqs.opt_bool v = Some b <->
    Spec.base_mapping_eqs.string_lower v
      = (if b then "true" else "false")%string.

(* Int: accepted with value z exactly when the text is a Java integer
   text for z and z fits in 32 bits. *)
Definition ov_int_ok_iff : Prop :=
  forall w key s z,
    ov_read_value w key ot_int s = ovr_ok (ov_int z) <->
    (ov_java_int_text s z /\ ov_int_min <= z <= ov_int_max).

(* Long: the same with 64 bits. *)
Definition ov_long_ok_iff : Prop :=
  forall w key s z,
    ov_read_value w key ot_long s = ovr_ok (ov_long z) <->
    (ov_java_int_text s z /\ ov_long_min <= z <= ov_long_max).

(* Int and long: a text of well-formed UTF-8 that is no such integer,
   or is out of range, is refused as a bad number. *)
Definition ov_int_refused : Prop :=
  forall w key s,
    ov_utf8_decode s <> None ->
    (forall z, ~ (ov_java_int_text s z /\ ov_int_min <= z <= ov_int_max)) ->
    ov_read_value w key ot_int s = ovr_err (ove_bad_number w key s).

Definition ov_long_refused : Prop :=
  forall w key s,
    ov_utf8_decode s <> None ->
    (forall z, ~ (ov_java_int_text s z /\ ov_long_min <= z <= ov_long_max)) ->
    ov_read_value w key ot_long s = ovr_err (ove_bad_number w key s).

(* CharacterData00's tables have the sizes their declarations state:
   "The X table has 2048 entries", "The Y table has 6048 entries", and
   A_DATA has 1056 * 2 chars (`assert (data.length == (1056 * 2))`). *)
Definition ov_cd00_table_sizes : Prop :=
  exists x y data,
    ov_java_literals ov_cd00_X_text = Some x /\ Z.of_nat (List.length x) = 2048
    /\ ov_java_literals ov_cd00_Y_text = Some y /\ Z.of_nat (List.length y) = 6048
    /\ ov_java_literals ov_cd00_A_DATA_text = Some data
    /\ Z.of_nat (List.length data) = 2112.

(* Character.digit(ch, 10) answers for every char, with -1 or a value
   below the radix (digit's Javadoc: "the numeric value represented by
   the character in the specified radix", or -1).  So the tables are
   always read within bounds. *)
Definition ov_java_digit10_total : Prop :=
  forall u, 0 <= u <= 65535 ->
    exists d, ov_java_digit10 u = Some d /\ (d = -1 \/ 0 <= d < 10).

(* digit's Javadoc: in radix 10 a char is a valid digit only if isDigit
   is true of it (the Latin and fullwidth Latin letters have values 10
   and above, not below the radix). *)
Definition ov_digit10_is_digit : Prop :=
  forall u d,
    ov_java_digit10 u = Some d -> 0 <= d ->
    ov_java_is_digit ov_cd00_load u = Some true.

(* isDigit's Javadoc, "Some Unicode character ranges that contain
   digits": 0030-0039, 0660-0669, 06F0-06F9, 0966-096F, FF10-FF19. *)
Definition ov_is_digit_ranges : Prop :=
  forall u,
    (48 <= u <= 57 \/ 1632 <= u <= 1641 \/ 1776 <= u <= 1785
     \/ 2406 <= u <= 2415 \/ 65296 <= u <= 65305) ->
    ov_java_is_digit ov_cd00_load u = Some true.

(* CQL's prover name: accepted exactly when the text is one of the names, as
   written; refused otherwise. *)
Definition ov_prover_spec : Prop :=
  forall w key s,
    ov_utf8_decode s <> None ->
    (forall p, ov_read_value w key ot_prover s = ovr_ok (ov_prover_name p)
               <-> s = ov_prover_text p)
    /\ ((forall p, s <> ov_prover_text p) ->
        ov_read_value w key ot_prover s = ovr_err (ove_bad_prover w key s)).

(* Character: a text of one UTF-16 unit is accepted as that unit; a
   text of any other length in UTF-16 units is refused (getChar:
   s.length() != 1; String.length counts UTF-16 code units). *)
Definition ov_char_spec : Prop :=
  forall w key s us,
    ov_utf8_decode s = Some us ->
    (forall u, us = [u] -> ov_read_value w key ot_char s = ovr_ok (ov_char u))
    /\ (List.length us <> 1%nat ->
       ov_read_value w key ot_char s = ovr_err (ove_bad_char w key s)).

(* String and as-written: a text of well-formed UTF-8 is accepted, the
   text unchanged. *)
Definition ov_string_spec : Prop :=
  forall w key s,
    ov_utf8_decode s <> None ->
    ov_read_value w key ot_string s = ovr_ok (ov_string s)
    /\ ov_read_value w key ot_as_written s = ovr_ok (ov_string s).

(* The text a Java float reader accepts, written as a grammar (JDK 21:
   Float.valueOf's FloatValue, and FloatingDecimal.readJavaFormatString
   and HexFloatPattern, which decide it).  Pieces: *)

(* A byte String.trim removes: code 32 or less. *)
Definition ov_ws (c : ascii) : Prop := (ov_byte c <= 32)%nat.

(* An optional sign. *)
Definition ov_sign_text (sg : list ascii) : Prop :=
  sg = [] \/ sg = ["+"%char] \/ sg = ["-"%char].

Definition ov_digits_text (ds : list ascii) : Prop :=
  Forall (fun c => ov_is_digit c = true) ds.

Definition ov_hex_text (hs : list ascii) : Prop :=
  Forall (fun c => ov_is_hex c = true) hs.

(* An optional "." *)
Definition ov_point_text (pt : list ascii) : Prop :=
  pt = [] \/ pt = ["."%char].

(* An optional suffix: one of f F d D. *)
Definition ov_suffix_text (sfx : list ascii) : Prop :=
  sfx = [] \/ exists c, sfx = [c] /\ In c ["f"; "F"; "d"; "D"]%char.

(* SignedInteger: an optional sign, then one or more decimal digits. *)
Definition ov_signed_integer_text (l : list ascii) : Prop :=
  exists sg ds, l = sg ++ ds /\ ov_sign_text sg /\ ds <> []
                /\ ov_digits_text ds.

(* A decimal number: digits, an optional "." followed by digits, at
   least one digit in all; an optional exponent (e or E, then a
   SignedInteger); an optional suffix. *)
Definition ov_float_decimal_text (l : list ascii) : Prop :=
  exists d1 pt d2 ex sfx,
    l = d1 ++ pt ++ d2 ++ ex ++ sfx
    /\ ov_digits_text d1 /\ ov_point_text pt /\ ov_digits_text d2
    /\ (pt = [] -> d2 = []) /\ d1 ++ d2 <> []
    /\ (ex = [] \/ exists e r, ex = e :: r /\ In e ["e"; "E"]%char
                               /\ ov_signed_integer_text r)
    /\ ov_suffix_text sfx.

(* A hexadecimal number: 0x or 0X; hex digits, an optional "." followed
   by hex digits, at least one hex digit in all; p or P and a
   SignedInteger (required); an optional suffix. *)
Definition ov_float_hex_text (l : list ascii) : Prop :=
  exists x h1 pt h2 pe r sfx,
    l = "0"%char :: x :: h1 ++ pt ++ h2 ++ pe :: r ++ sfx
    /\ In x ["x"; "X"]%char
    /\ ov_hex_text h1 /\ ov_point_text pt /\ ov_hex_text h2
    /\ (pt = [] -> h2 = []) /\ h1 ++ h2 <> []
    /\ In pe ["p"; "P"]%char /\ ov_signed_integer_text r
    /\ ov_suffix_text sfx.

(* The whole text: bytes of code 32 or less, an optional sign, then NaN,
   Infinity, a decimal or a hexadecimal number, then bytes of code 32 or
   less. *)
Definition ov_java_float_text (s : string) : Prop :=
  exists ws1 sg core ws2,
    list_ascii_of_string s = ws1 ++ sg ++ core ++ ws2
    /\ Forall ov_ws ws1 /\ Forall ov_ws ws2 /\ ov_sign_text sg
    /\ (core = list_ascii_of_string "NaN"
        \/ core = list_ascii_of_string "Infinity"
        \/ ov_float_decimal_text core
        \/ ov_float_hex_text core).

(* Float: accepted (keeping the text) exactly when the text is a Java
   float text; refused as a bad number otherwise. *)
Definition ov_float_spec : Prop :=
  forall w key s,
    ov_utf8_decode s <> None ->
    (ov_read_value w key ot_float s = ovr_ok (ov_float s)
       <-> ov_java_float_text s)
    /\ (~ ov_java_float_text s ->
        ov_read_value w key ot_float s = ovr_err (ove_bad_number w key s)).

(* A value that is read has the option's type. *)
Definition ov_read_typed : Prop :=
  forall w key t v x,
    ov_read_value w key t v = ovr_ok x -> ov_has_type x t.

(* The answer that is not CQL's comes only from bytes that are not
   well-formed UTF-8. *)
Definition ov_unmodelled_only : Prop :=
  forall w key t v w' key' v',
    ov_read_value w key t v = ovr_err (ove_unmodelled w' key' v') ->
    ov_utf8_decode v = None.

(* Bytes that are not well-formed UTF-8 are not decided, whatever the
   type. *)
Definition ov_bad_utf8_unmodelled : Prop :=
  forall w key t v,
    ov_utf8_decode v = None ->
    ov_read_value w key t v = ovr_err (ove_unmodelled w key v).

(* The "Legal UTF-8 Byte Sequences" table of sun.nio.cs.UTF_8 (bytes as
   numbers 0..255): bs encodes the code point cp.  The decoder also
   refuses the 3-byte encodings of the surrogates D800..DFFF
   (Character.isSurrogate in decodeUTF8_UTF16). *)
Definition ov_cont (b : Z) : Prop := 128 <= b <= 191.

Definition ov_utf8_seq (bs : list Z) (cp : Z) : Prop :=
  (exists b1, bs = [b1] /\ 0 <= b1 <= 127 /\ cp = b1)
  \/ (exists b1 b2, bs = [b1; b2] /\ 194 <= b1 <= 223 /\ ov_cont b2
       /\ cp = (b1 - 192) * 64 + (b2 - 128))
  \/ (exists b1 b2 b3, bs = [b1; b2; b3]
       /\ ((b1 = 224 /\ 160 <= b2 <= 191) \/ (225 <= b1 <= 239 /\ ov_cont b2))
       /\ ov_cont b3
       /\ cp = (b1 - 224) * 4096 + (b2 - 128) * 64 + (b3 - 128)
       /\ ~ (55296 <= cp <= 57343))
  \/ (exists b1 b2 b3 b4, bs = [b1; b2; b3; b4]
       /\ ((b1 = 240 /\ 144 <= b2 <= 191) \/ (241 <= b1 <= 243 /\ ov_cont b2)
           \/ (b1 = 244 /\ 128 <= b2 <= 143))
       /\ ov_cont b3 /\ ov_cont b4
       /\ cp = (b1 - 240) * 262144 + (b2 - 128) * 4096 + (b3 - 128) * 64
              + (b4 - 128)).

(* A code point in UTF-16: itself below U+10000, else a surrogate pair
   (Character.highSurrogate, lowSurrogate). *)
Definition ov_utf16_of (cp : Z) : list Z :=
  if cp <? 65536 then [cp]
  else [cp / 1024 + (55296 - 64); cp mod 1024 + 56320].

(* bs is a sequence of legal UTF-8 sequences, and us their code points
   in UTF-16. *)
Definition ov_utf8_text (bs us : list Z) : Prop :=
  exists parts : list (list Z * Z),
    bs = List.concat (map fst parts)
    /\ Forall (fun p => ov_utf8_seq (fst p) (snd p)) parts
    /\ us = List.concat (map (fun p => ov_utf16_of (snd p)) parts).

(* The decoder accepts exactly the legal sequences, and gives their
   UTF-16 units. *)
Definition ov_utf8_decode_spec : Prop :=
  forall s us, ov_utf8_decode s = Some us <-> ov_utf8_text (ov_bytes s) us.

(* An ASCII text decodes to its own bytes, one unit each. *)
Definition ov_ascii_decodes : Prop :=
  forall s, ov_ascii_only s = true -> ov_utf8_decode s = Some (ov_bytes s).

(* A name that is no option is refused. *)
Definition ov_unknown_refused : Prop :=
  forall w key v,
    ov_type_of key = None ->
    ov_read_option w key v = ovr_err (ove_unknown_option w key).

(* A block is read exactly when no key has two distinct values and every
   entry can be read. *)
Definition ov_block_ok_iff : Prop :=
  forall w b,
    (exists vs, ov_read_block w b = ovr_ok vs) <->
    (Spec.base_mapping_eqs.two_bindings b = None
     /\ forall k v, In (k, v) b -> exists x, ov_read_option w k v = ovr_ok x).

(* A block read without complaint gives, for each key it names, the
   value read from that key's text, and nothing for a key it does not
   name. *)
Definition ov_block_values : Prop :=
  forall w b vs,
    ov_read_block w b = ovr_ok vs ->
    forall k,
      (forall v, Spec.base_mapping_eqs.opt_lookup k b = Some v ->
         exists x, ov_read_option w k v = ovr_ok x /\ ov_lookup k vs = Some x)
      /\ (Spec.base_mapping_eqs.opt_lookup k b = None -> ov_lookup k vs = None).

(* Two distinct values of one key: refused with that complaint, before
   any value is read. *)
Definition ov_block_two_bindings_first : Prop :=
  forall w b k v old,
    Spec.base_mapping_eqs.two_bindings b = Some (k, v, old) ->
    ov_read_block w b = ovr_err (ove_two_bindings w k v old).

(* Once both blocks are read: the value in force for k is the one read
   from the own block's text for k if it names k, else the one read from
   the program block's text for k if it names k, else none. *)
Definition ov_get_spec : Prop :=
  forall prog_opts own_opts pv ov k,
    ov_read_program prog_opts = ovr_ok pv ->
    ov_read_own own_opts = ovr_ok ov ->
    (forall v, Spec.base_mapping_eqs.opt_lookup k own_opts = Some v ->
       exists x, ov_read_option ovw_expression k v = ovr_ok x
                 /\ ov_get pv ov k = Some x)
    /\ (Spec.base_mapping_eqs.opt_lookup k own_opts = None ->
        forall v, Spec.base_mapping_eqs.opt_lookup k prog_opts = Some v ->
          exists x, ov_read_option ovw_program k v = ovr_ok x
                    /\ ov_get pv ov k = Some x)
    /\ (Spec.base_mapping_eqs.opt_lookup k own_opts = None ->
        Spec.base_mapping_eqs.opt_lookup k prog_opts = None ->
        ov_get pv ov k = None).

(* Order propositions for a top-level declaration (ov_expr_options,
   place ovp_declaration), then the same for a sub-expression evaluated
   by its parent (ov_expr_options_nested, place ovp_nested).  Each speaks
   of this piece's steps only (see ov_expr_options_at for the checks
   left to callers).

   A declaration is accepted exactly when both blocks are read, and a
   two-value key of the own block is reported before anything in the
   program's block. *)
Definition ov_expr_options_ok_iff : Prop :=
  forall prog_opts own_opts pv ov,
    ov_expr_options prog_opts own_opts = ovr_ok (pv, ov) <->
    (ov_read_program prog_opts = ovr_ok pv /\ ov_read_own own_opts = ovr_ok ov).

Definition ov_expr_options_own_two_first : Prop :=
  forall prog_opts own_opts k v old,
    Spec.base_mapping_eqs.two_bindings own_opts = Some (k, v, old) ->
    ov_expr_options prog_opts own_opts
    = ovr_err (ove_two_bindings ovw_expression k v old).

(* A bad value in the program's block is refused whatever the
   expression's block says. *)
Definition ov_expr_options_prog_bad : Prop :=
  forall prog_opts own_opts e,
    ov_own_parse own_opts = None ->
    ov_read_program prog_opts = ovr_err e ->
    ov_expr_options prog_opts own_opts = ovr_err e.

(* A declaration, inside its own block, once the block has passed the
   parser's check and the program block is read: a timeout text that
   cannot be read is the answer of this piece's steps, whatever values
   the own block's other keys hold.  This is the driver's read, made for
   a top-level declaration only (ov_expr_options_nested_own_rest says
   what a sub-expression does).  Not covered: a declaration's block
   naming an option the expression does not allow is refused before
   this, at typing ("Option not allowed", piece base-options-allowed), a
   check ov_expr_options leaves to callers. *)
Definition ov_expr_options_timeout_first : Prop :=
  forall prog_opts own_opts pv v e,
    Spec.base_mapping_eqs.two_bindings own_opts = None ->
    ov_read_program prog_opts = ovr_ok pv ->
    Spec.base_mapping_eqs.opt_lookup "timeout"%string own_opts = Some v ->
    ov_read_option ovw_expression "timeout"%string v = ovr_err e ->
    ov_expr_options prog_opts own_opts = ovr_err e.

(* A declaration: next, an always_reload text that cannot be read, when
   timeout is absent or read. *)
Definition ov_expr_options_always_reload_next : Prop :=
  forall prog_opts own_opts pv v e,
    Spec.base_mapping_eqs.two_bindings own_opts = None ->
    ov_read_program prog_opts = ovr_ok pv ->
    ov_read_own_key own_opts "timeout"%string = None ->
    Spec.base_mapping_eqs.opt_lookup "always_reload"%string own_opts = Some v ->
    ov_read_option ovw_expression "always_reload"%string v = ovr_err e ->
    ov_expr_options prog_opts own_opts = ovr_err e.

(* A declaration: then the whole own block in written order: when
   timeout and always_reload are each absent or read, the answer is the
   whole block's reading. *)
Definition ov_expr_options_own_rest : Prop :=
  forall prog_opts own_opts pv,
    Spec.base_mapping_eqs.two_bindings own_opts = None ->
    ov_read_program prog_opts = ovr_ok pv ->
    ov_read_own_key own_opts "timeout"%string = None ->
    ov_read_own_key own_opts "always_reload"%string = None ->
    ov_expr_options prog_opts own_opts
    = match ov_read_own own_opts with
      | ovr_err e => ovr_err e
      | ovr_ok ov => ovr_ok (pv, ov)
      end.

(* A sub-expression: accepted exactly when both blocks are read (the
   same blocks as a declaration would need). *)
Definition ov_expr_options_nested_ok_iff : Prop :=
  forall prog_opts own_opts pv ov,
    ov_expr_options_nested prog_opts own_opts = ovr_ok (pv, ov) <->
    (ov_read_program prog_opts = ovr_ok pv /\ ov_read_own own_opts = ovr_ok ov).

(* A sub-expression: a two-value key of its own block first. *)
Definition ov_expr_options_nested_own_two_first : Prop :=
  forall prog_opts own_opts k v old,
    Spec.base_mapping_eqs.two_bindings own_opts = Some (k, v, old) ->
    ov_expr_options_nested prog_opts own_opts
    = ovr_err (ove_two_bindings ovw_expression k v old).

(* A sub-expression: then a bad value in the program's block. *)
Definition ov_expr_options_nested_prog_bad : Prop :=
  forall prog_opts own_opts e,
    ov_own_parse own_opts = None ->
    ov_read_program prog_opts = ovr_err e ->
    ov_expr_options_nested prog_opts own_opts = ovr_err e.

(* A sub-expression, inside its own block, once the block has passed the
   parser's check and the program block is read: an always_reload text
   that cannot be read is the answer (Exp.eval reads it before eval0),
   whatever the own block's other keys hold, timeout included. *)
Definition ov_expr_options_nested_always_reload_first : Prop :=
  forall prog_opts own_opts pv v e,
    Spec.base_mapping_eqs.two_bindings own_opts = None ->
    ov_read_program prog_opts = ovr_ok pv ->
    Spec.base_mapping_eqs.opt_lookup "always_reload"%string own_opts = Some v ->
    ov_read_option ovw_expression "always_reload"%string v = ovr_err e ->
    ov_expr_options_nested prog_opts own_opts = ovr_err e.

(* A sub-expression: when always_reload is absent or read, the answer is
   the whole own block's reading, in written order; a timeout that
   cannot be read is reported at its place in that order, like any
   other key. *)
Definition ov_expr_options_nested_own_rest : Prop :=
  forall prog_opts own_opts pv,
    Spec.base_mapping_eqs.two_bindings own_opts = None ->
    ov_read_program prog_opts = ovr_ok pv ->
    ov_read_own_key own_opts "always_reload"%string = None ->
    ov_expr_options_nested prog_opts own_opts
    = match ov_read_own own_opts with
      | ovr_err e => ovr_err e
      | ovr_ok ov => ovr_ok (pv, ov)
      end.
