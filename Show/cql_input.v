(* The input printer for comparison examples (tooling, not a piece).
   A comparison example is a.cql file run by Java CQL and a Coq file
   whose `result` is our answer. This file prints the Coq side's INPUT
   values (typeside, schema, instance, mapping, as defined in Spec) as
   lines of text, so that an input check can compare them with what
   the.cql file says.

   Output: one line per declaration item, each an s-expression whose
   atoms are quoted strings ("\" and "\\" escaped by a backslash):
     (typeside "Ty")                          header; a block runs to the next header
     (type "nat")                             one per sort
     (sym "plus" ("nat" "nat") "nat")         one per symbol entry
     (eq (("x" "nat")) <term> <term>)         typeside equation, with its context
     (schema "S" "Ty")  (entity "E")  (fk "f" "A" "B")  (att "a" "E" "nat")
     (eq "v" "E" <term> <term>)               schema equation: variable, entity, sides
     (instance "I" "S")  (gen "a" "E")  (sk "n" "nat")  (eq <term> <term>)
     (mapping "F" "S" "T")  (en "A" "B")  (fk "f" "B" ("g" "h"))  (att "a" "x" "B" <term>)
       a line of the.cql that no Spec
                                              type holds, declared by the example
   A header may end with (within "schema" "S"): the block was printed
   from the value held inside S (sch_ts), not given on its own.
   Terms: (var "x") (sym "f" t1... tn) (fk "f" t) (att "a" t) (gen "g")
          (sk "n") (obj "value" "type").
   Imports only the standard library and Spec files. *)

From Stdlib Require Import List String Ascii.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_mapping.
Import ListNotations.
Open Scope string_scope.

(* ------------------------------------------------------------------ *)
(* Atoms and s-expressions.                                            *)
(* ------------------------------------------------------------------ *)

Definition ci_dq : ascii := ascii_of_nat 34.   (* the double quote *)
Definition ci_bs : ascii := ascii_of_nat 92.   (* the backslash *)

Fixpoint ci_esc (s : string) : string :=
  match s with
  | EmptyString => EmptyString
  | String c r =>
      if Ascii.eqb c ci_dq then String ci_bs (String ci_dq (ci_esc r))
      else if Ascii.eqb c ci_bs then String ci_bs (String ci_bs (ci_esc r))
      else String c (ci_esc r)
  end.

(* A name as a quoted atom. *)
Definition ci_q (s : string) : string := String ci_dq (ci_esc s ++ String ci_dq EmptyString).

(* (x1 x2... xn) *)
Definition ci_sx (xs : list string) : string := "(" ++ String.concat " " xs ++ ")".

(* All the input lines of one example: the blocks, in any order. *)
Definition input_of (blocks : list (list string)) : list string := List.concat blocks.

(* ------------------------------------------------------------------ *)
(* How to print each carrier. One record for the nine carrier types of *)
(* base_term.v. An example whose   carriers are all strings uses      *)
(* str_shows; a kit with other carriers (a symbol that holds its type,  *)
(* a foreign key keyed by its entity,...) builds its own with          *)
(* mk_shows, printing what the.cql file writes for that name.          *)
(* ------------------------------------------------------------------ *)

Record shows (V Ty En Sym Fk Att Gen Sk Obj : Type) := mk_shows {
  sh_v   : V -> string;
  sh_ty  : Ty -> string;
  sh_en  : En -> string;
  sh_sym : Sym -> string;
  sh_fk  : Fk -> string;
  sh_att : Att -> string;
  sh_gen : Gen -> string;
  sh_sk  : Sk -> string;
  sh_obj : Obj -> string
}.
Arguments mk_shows {V Ty En Sym Fk Att Gen Sk Obj} _ _ _ _ _ _ _ _ _.
Arguments sh_v   {V Ty En Sym Fk Att Gen Sk Obj} _ _.
Arguments sh_ty  {V Ty En Sym Fk Att Gen Sk Obj} _ _.
Arguments sh_en  {V Ty En Sym Fk Att Gen Sk Obj} _ _.
Arguments sh_sym {V Ty En Sym Fk Att Gen Sk Obj} _ _.
Arguments sh_fk  {V Ty En Sym Fk Att Gen Sk Obj} _ _.
Arguments sh_att {V Ty En Sym Fk Att Gen Sk Obj} _ _.
Arguments sh_gen {V Ty En Sym Fk Att Gen Sk Obj} _ _.
Arguments sh_sk  {V Ty En Sym Fk Att Gen Sk Obj} _ _.
Arguments sh_obj {V Ty En Sym Fk Att Gen Sk Obj} _ _.

Definition str_id (s : string) : string := s.

(* All nine carriers are strings. *)
Definition str_shows : shows string string string string string string string string string :=
  mk_shows str_id str_id str_id str_id str_id str_id str_id str_id str_id.

(* The carriers that Spec types fill with Empty_set have no values. *)
Definition no_show (e : Empty_set) : string := match e with end.

(* ------------------------------------------------------------------ *)
(* Terms.                                                              *)
(* ------------------------------------------------------------------ *)

Definition show_term {V Ty Sym Fk Att Gen Sk Obj : Type}
    (sV : V -> string) (sTy : Ty -> string) (sSym : Sym -> string)
    (sFk : Fk -> string) (sAtt : Att -> string) (sGen : Gen -> string)
    (sSk : Sk -> string) (sObj : Obj -> string)
    (t : term V Ty Sym Fk Att Gen Sk Obj) : string :=
  term_fold
    (fun x => ci_sx ["var"; ci_q (sV x)])
    (fun o ty => ci_sx ["obj"; ci_q (sObj o); ci_q (sTy ty)])
    (fun f xs => ci_sx ("sym" :: ci_q (sSym f) :: xs))
    (fun k x => ci_sx ["fk"; ci_q (sFk k); x])
    (fun a x => ci_sx ["att"; ci_q (sAtt a); x])
    (fun g => ci_sx ["gen"; ci_q (sGen g)])
    (fun s => ci_sx ["sk"; ci_q (sSk s)])
    t.

(* ------------------------------------------------------------------ *)
(* Lines that no Spec type holds: options, external types and parsers.   *)
(* Each is (section, key, value), written as the.cql file writes it:   *)
(*   options  prover = completion        ("options", "completion")
     external_types nat -> "java.lang.Integer"
                       ("external_types", "nat", "java.lang.Integer")
     external_parsers nat -> "parseInt"  ("external_parsers", "nat", "parseInt")
   Build them with cql_options, cql_external_types, cql_external_parsers. *)
(* ------------------------------------------------------------------ *)

Definition cql_extra := (string * string * string)%type.

Definition show_cql_extra (e : cql_extra) : string :=
  match e with (s, k, v) => ci_sx ["extra"; ci_q s; ci_q k; ci_q v] end.

(* Options given as (key, value). *)
Definition cql_options (kvs : list (string * string)) : list cql_extra :=
  map (fun kv => ("options", fst kv, snd kv)) kvs.

(* External types given as (type, Java class), the shape the kits'
   `java` argument has. *)
Definition cql_external_types (jts : list (string * string)) : list cql_extra :=
  map (fun kv => ("external_types", fst kv, snd kv)) jts.

Definition cql_external_parsers (jps : list (string * string)) : list cql_extra :=
  map (fun kv => ("external_parsers", fst kv, snd kv)) jps.

(* "(within "kind" "name")" or nothing. *)
Definition ci_within (w : option (string * string)) : list string :=
  match w with
  | None => []
  | Some (k, n) => [ci_sx ["within"; ci_q k; ci_q n]]
  end.

(* ------------------------------------------------------------------ *)
(* Typesides.                                                          *)
(* ------------------------------------------------------------------ *)

Definition typeside_lines {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (sh : shows V Ty En Sym Fk Att Gen Sk Obj) (name : string)
    (w : option (string * string)) (xs : list cql_extra)
    (T : typeside V Ty Sym Obj) : list string :=
  let st := show_term (sh_v sh) (sh_ty sh) (sh_sym sh) no_show no_show no_show no_show (sh_obj sh) in
  List.concat [
    [ci_sx (app ["typeside"; ci_q name] (ci_within w))];
    map (fun s => ci_sx ["type"; ci_q (sh_ty sh s)]) (sig_sorts (ts_sig T));
    map (fun e => match e with (f, (args, r)) =>
           ci_sx ["sym"; ci_q (sh_sym sh f); ci_sx (map (fun a => ci_q (sh_ty sh a)) args); ci_q (sh_ty sh r)] end)
        (sig_syms (ts_sig T));
    map (fun e => ci_sx ["eq";
           ci_sx (map (fun p => ci_sx [ci_q (sh_v sh (fst p)); ci_q (sh_ty sh (snd p))]) (ts_eq_ctx e));
           st (ts_eq_lhs e); st (ts_eq_rhs e)])
        (ts_eqs T);
    map show_cql_extra xs ].

(* typeside NAME = <T>, with the lines xs that T does not hold. *)
Definition typeside_block {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (sh : shows V Ty En Sym Fk Att Gen Sk Obj) (name : string) (xs : list cql_extra)
    (T : typeside V Ty Sym Obj) : list string :=
  typeside_lines sh name None xs T.

(* ------------------------------------------------------------------ *)
(* Schemas. The block also prints the typeside the schema holds, marked *)
(* (within "schema" NAME); the check requires it to equal the typeside  *)
(* of that name given anywhere else.                                    *)
(* ------------------------------------------------------------------ *)

Definition schema_lines {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (sh : shows V Ty En Sym Fk Att Gen Sk Obj) (name tsname : string)
    (w : option (string * string)) (xs : list cql_extra)
    (S : schema V Ty En Sym Fk Att Obj) : list string :=
  let st := show_term (sh_v sh) (sh_ty sh) (sh_sym sh) (sh_fk sh) (sh_att sh) no_show no_show (sh_obj sh) in
  List.concat [
    typeside_lines sh tsname (Some ("schema", name)) [] (sch_ts S);
    [ci_sx (app ["schema"; ci_q name; ci_q tsname] (ci_within w))];
    map (fun e => ci_sx ["entity"; ci_q (sh_en sh e)]) (sch_ens S);
    map (fun e => match e with (k, (a, b)) =>
           ci_sx ["fk"; ci_q (sh_fk sh k); ci_q (sh_en sh a); ci_q (sh_en sh b)] end) (sch_fks S);
    map (fun e => match e with (k, (a, t)) =>
           ci_sx ["att"; ci_q (sh_att sh k); ci_q (sh_en sh a); ci_q (sh_ty sh t)] end) (sch_atts S);
    map (fun e => ci_sx ["eq"; ci_q (sh_v sh (sch_eq_var e)); ci_q (sh_en sh (sch_eq_en e));
                      st (sch_eq_lhs e); st (sch_eq_rhs e)]) (sch_eqs S);
    map show_cql_extra xs ].

(* schema NAME = literal: TSNAME { <S> }, with the lines xs S does not hold. *)
Definition schema_block {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (sh : shows V Ty En Sym Fk Att Gen Sk Obj) (name tsname : string) (xs : list cql_extra)
    (S : schema V Ty En Sym Fk Att Obj) : list string :=
  schema_lines sh name tsname None xs S.

(* ------------------------------------------------------------------ *)
(* Instances (presentations). Also prints the schema and typeside held. *)
(* ------------------------------------------------------------------ *)

Definition instance_block {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (sh : shows V Ty En Sym Fk Att Gen Sk Obj) (name schname tsname : string)
    (xs : list cql_extra) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) : list string :=
  let st := show_term (sh_v sh) (sh_ty sh) (sh_sym sh) (sh_fk sh) (sh_att sh) (sh_gen sh) (sh_sk sh) (sh_obj sh) in
  List.concat [
    schema_lines sh schname tsname (Some ("instance", name)) [] (inst_sch I);
    [ci_sx ["instance"; ci_q name; ci_q schname]];
    map (fun e => ci_sx ["gen"; ci_q (sh_gen sh (fst e)); ci_q (sh_en sh (snd e))]) (inst_gens I);
    map (fun e => ci_sx ["sk"; ci_q (sh_sk sh (fst e)); ci_q (sh_ty sh (snd e))]) (inst_sks I);
    map (fun e => ci_sx ["eq"; st (ieq_lhs e); st (ieq_rhs e)]) (inst_eqs I);
    map show_cql_extra xs ].

(* ------------------------------------------------------------------ *)
(* Mappings. Also prints both schemas and their typesides. sh1 prints   *)
(* the source side, sh2 the target side.                                *)
(* ------------------------------------------------------------------ *)

Definition mapping_block {V Ty Sym Obj En1 Fk1 Att1 En2 Fk2 Att2 G1 K1 G2 K2 : Type}
    (sh1 : shows V Ty En1 Sym Fk1 Att1 G1 K1 Obj) (sh2 : shows V Ty En2 Sym Fk2 Att2 G2 K2 Obj)
    (name srcname dstname tsname : string) (xs : list cql_extra)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) : list string :=
  let st := show_term (sh_v sh2) (sh_ty sh2) (sh_sym sh2) (sh_fk sh2) (sh_att sh2) no_show no_show (sh_obj sh2) in
  List.concat [
    schema_lines sh1 srcname tsname (Some ("mapping", name)) [] (map_src M);
    schema_lines sh2 dstname tsname (Some ("mapping", name)) [] (map_dst M);
    [ci_sx ["mapping"; ci_q name; ci_q srcname; ci_q dstname]];
    map (fun e => ci_sx ["en"; ci_q (sh_en sh1 (fst e)); ci_q (sh_en sh2 (snd e))]) (map_ens M);
    map (fun e => match e with (k, (b, p)) =>
           ci_sx ["fk"; ci_q (sh_fk sh1 k); ci_q (sh_en sh2 b); ci_sx (map (fun x => ci_q (sh_fk sh2 x)) p)] end)
        (map_fks M);
    map (fun e => match e with (a, im) =>
           ci_sx ["att"; ci_q (sh_att sh1 a); ci_q (sh_v sh2 (ai_var im)); ci_q (sh_en sh2 (ai_en im));
               st (ai_term im)] end)
        (map_atts M);
    map show_cql_extra xs ].

(* To add a Spec type (a transform, a query,...): write <kind>_block in
   the same style (header line, one line per item, then the extras),
   printing what it holds inside with the blocks above marked
   (within "<kind>" NAME); then teach the input check the.cql syntax
   of that kind. *)
