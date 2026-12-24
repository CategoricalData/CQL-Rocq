(* Shared helpers for the examples of piece eval-query-comp. Not an example by itself.
   Nothing here is used by the spec. All carriers are
   strings; Obj = Cls = string; no external types (mid_java_tys = [])
   and an object test that accepts everything (eval_query_check_kit's
   sjt, otest).

   Contents
   1. The entry comparisons: a copy of CQL's AlphanumComparator on
      strings, applied to the text "name=sort" (Map.Entry.toString of
      the JDK maps). Also the comparison of the names alone, used only
      by a wrong program in section 4.
   2. hs_trove, a copy of the iteration order of a Trove THashSet (the
      hs_order CQL uses); qcomp: the piece with nm i = "vv" ++ i,
      y = "_y_", the three entry comparisons of section 1, hs_trove and
      string_dec everywhere; a printer for its answer.
   3. The eight propositions of the statement as booleans on one input,
      for any program of the piece's shape.
   4. Other programs, for the "trivial program" question.
   5. Comparison helpers: the literal checks of Q1 and Q2 and of the
      composite (eval-query-check's eqc, as CQL's makeQuery2 hands each
      to the Query constructor), then frozen instances and lambda
      transforms of the composite; input lines for `[Q1; Q2]`. *)

From Stdlib Require Import List String Bool Ascii NArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_transform Spec.base_term_type
  Spec.rel_query Spec.eval_query_check Spec.eval_query_comp
  Examples.base_saturate_kit Examples.base_talg_kit
  Examples.base_talg_simplify_kit Examples.rel_query_kit
  Examples.eval_query_id_kit Examples.eval_query_check_kit
  Examples.rel_delta_query_kit Show.cql_input.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".
Set Asymmetric Patterns.

(* ------------------------------------------------------------------ *)
(* 1. AlphanumComparator                                               *)
(* ------------------------------------------------------------------ *)

(* CQL's AlphanumComparator: isDigit is '0'..'9'; a chunk is a maximal
   run of digits or of non-digits; two digit chunks compare by length,
   then by the first differing character; any other pair by
   String.compareTo; when one string runs out, the difference of the
   lengths. All names in the examples are ASCII, so compareTo on UTF-16
   units is the order of the character codes. *)
Definition is_dig (c : ascii) : bool :=
  let n := nat_of_ascii c in andb (Nat.leb 48 n) (Nat.leb n 57).

Fixpoint span_same (d : bool) (s : string) : string * string :=
  match s with
  | EmptyString => (EmptyString, EmptyString)
  | String c r =>
      if Bool.eqb (is_dig c) d
      then let (a, b) := span_same d r in (String c a, b)
      else (EmptyString, s)
  end.

(* The chunk at the start of a non-empty string and the rest. *)
Definition chunk (s : string) : string * string :=
  match s with
  | EmptyString => (EmptyString, EmptyString)
  | String c r => let (a, b) := span_same (is_dig c) r in (String c a, b)
  end.

Definition ncmp (a b : nat) : comparison :=
  if Nat.ltb a b then Lt else if Nat.eqb a b then Eq else Gt.

(* String.compareTo: the first differing character, else the length. *)
Fixpoint scmp (s t : string) : comparison :=
  match s, t with
  | EmptyString, EmptyString => Eq
  | EmptyString, _ => Lt
  | _, EmptyString => Gt
  | String c s', String d t' =>
      match ncmp (nat_of_ascii c) (nat_of_ascii d) with
      | Eq => scmp s' t'
      | r => r
      end
  end.

Definition first_dig (s : string) : bool :=
  match s with String c _ => is_dig c | EmptyString => false end.

Fixpoint alnum_go (fuel : nat) (s t : string) : comparison :=
  match fuel with
  | O => Eq
  | S f =>
      match s, t with
      | EmptyString, _ => ncmp (String.length s) (String.length t)
      | _, EmptyString => ncmp (String.length s) (String.length t)
      | _, _ =>
          let (a, s') := chunk s in
          let (b, t') := chunk t in
          let r := if first_dig a && first_dig b
                   then match ncmp (String.length a) (String.length b) with
                        | Eq => scmp a b
                        | r0 => r0
                        end
                   else scmp a b in
          match r with
          | Eq => alnum_go f s' t'
          | _ => r
          end
      end
  end.

(* When every chunk is equal, the rests have equal lengths, so the
   difference of the rests' lengths is the difference of the whole
   lengths, as CQL returns. *)
Definition alnum (s t : string) : comparison :=
  alnum_go (S (String.length s + String.length t)) s t.

(* The entry comparisons passed to the piece: AlphanumComparator on
   "name=sort", the toString of a java.util.Map.Entry (AbstractMap /
   HashMap.Node / LinkedHashMap; THashMap's entries print the same). *)
Definition ent_cmp (p q : string * string) : comparison :=
  alnum (fst p ++ "=" ++ snd p) (fst q ++ "=" ++ snd q).

(* Wrong on purpose: the names alone (used by t_keyorder only). *)
Definition key_cmp (p q : string * string) : comparison := alnum (fst p) (fst q).

(* ------------------------------------------------------------------ *)
(* 2. The order of a Trove THashSet; the piece with strings            *)
(* ------------------------------------------------------------------ *)

(* hs_order. The statement leaves the order CQL visits Term.gens() /
   Term.sks() (a gnu.trove THashSet) as an argument. For the comparisons
   it must be the order CQL really uses, so this is a copy of what Trove
   3 (gnu.trove in CQL's core-3.1.0.jar) does, learned by running
   THashSet itself on the desktop (JDK 21, the jar of the CQL build) and
   checked against those runs in eval_query_comp_hs.v:
   - a new set has 23 slots and grows when it holds more than
     slots/2 names, to 47, then 97 (each old name re-added, highest slot
     first);
   - a name's slot is (String.hashCode & 0x7fffffff) mod slots, where
     hashCode is h = 31 * h + c over the characters;
   - when that slot is taken, it steps down by 1 + (hash mod (slots - 2))
     (wrapping round) until a free slot;
   - the iteration runs from the highest slot down.
   Only sets of fewer than 49 names were run; the growth past 97 slots
   is not checked (next_cap). *)
Definition jmod : N := 2147483648.

Fixpoint jhash_go (h : N) (s : string) : N :=
  match s with
  | EmptyString => h
  | String c r => jhash_go (N.modulo (N.add (N.mul 31 h) (N_of_ascii c)) jmod) r
  end.

Definition jhash (s : string) : N := jhash_go 0 s.

Abbreviation TB := (list (N * string)).

Definition tb_used (i : N) (tb : TB) : bool := existsb (fun p => N.eqb (fst p) i) tb.

Fixpoint tr_probe (fuel : nat) (cap step i : N) (tb : TB) : N :=
  match fuel with
  | O => i
  | S f =>
      let i' := if N.ltb i step then N.sub (N.add i cap) step else N.sub i step in
      if tb_used i' tb then tr_probe f cap step i' tb else i'
  end.

Definition tr_insert (cap : N) (tb : TB) (x : string) : TB :=
  if existsb (fun p => String.eqb (snd p) x) tb then tb else
  let h := jhash x in
  let i := N.modulo h cap in
  if tb_used i tb
  then (tr_probe (N.to_nat cap) cap (N.add 1 (N.modulo h (N.sub cap 2))) i tb, x) :: tb
  else (i, x) :: tb.

Fixpoint ins_desc (p : N * string) (l : TB) : TB :=
  match l with
  | [] => [p]
  | q :: l' => if N.ltb (fst q) (fst p) then p :: l else q :: ins_desc p l'
  end.

(* The names from the highest slot down. *)
Definition tr_iter (tb : TB) : list string := map snd (fold_right ins_desc [] tb).

Definition next_cap (c : N) : N :=
  if N.eqb c 23 then 47%N else if N.eqb c 47 then 97%N else if N.eqb c 97 then 197%N
  else N.add (N.mul 2 c) 1.

Definition tr_add (st : N * TB) (x : string) : N * TB :=
  let (cap, tb) := st in
  let tb' := tr_insert cap tb x in
  if N.ltb (N.div cap 2) (N.of_nat (List.length tb')) then
    let c' := next_cap cap in (c', fold_left (tr_insert c') (tr_iter tb') [])
  else (cap, tb').

Definition tr_table (l : list string) : N * TB := fold_left tr_add l (23%N, []).

(* The order CQL visits the set made by adding the names of l in turn. *)
Definition hs_trove (l : list string) : list string := tr_iter (snd (tr_table l)).

Abbreviation HS := (list string -> list string).

(* Other orders, for the wrong programs and the hs_order questions. *)
Definition hs_id : HS := fun l => l.
Definition hs_rev : HS := fun l => rev l.
(* Trove's order with the first head dropped (not replaced). *)
Definition hs_drop : HS := fun l => match hs_trove l with _ :: r => r | [] => [] end.
(* Trove's order, twice over (every head visited twice). *)
Definition hs_twice : HS := fun l => List.app (hs_trove l) (hs_trove l).

Abbreviation CMP := (string * string -> string * string -> comparison).
Abbreviation QCE := (qc_error string string string string string string string string
                        string string string).
Abbreviation QCR := (QRY + QCE)%type.

(* CQL: "vv" + i. *)
Definition vv (i : nat) : string := "vv" ++ nat_str i.

Definition qcomp_with (hs : HS) (c1 c2 cT : CMP) (Q1 Q2 : QRY) : QCR :=
  query_comp sjt otest vv "_y_" c1 c2 cT hs sd sd sd sd sd sd sd sd sd Q1 Q2.

(* The piece as CQL runs it: Alphanum on "name=sort", Trove's order. *)
Definition qcomp (Q1 Q2 : QRY) : QCR := qcomp_with hs_trove ent_cmp ent_cmp ent_cmp Q1 Q2.

Definition tfm_str (m : tf_missing string string) : string :=
  match m with tfm_gen g => "generator " ++ g | tfm_sk s => "labelled null " ++ s end.

Definition qcerr_str (e : QCE) : string :=
  match e with
  | qc_no_q2_block en => "qc_no_q2_block " ++ en
  | qc_no_q1_block en => "qc_no_q1_block " ++ en
  | qc_no_ty_block ty => "qc_no_ty_block " ++ ty
  | qc_type en w _ => "qc_type " ++ en ++ " at " ++ qst w
  | qc_not_entity en t ty => "qc_not_entity " ++ en ++ " " ++ qst t ++ " : " ++ ty
  | qc_anomaly => "qc_anomaly"
  | qc_no_transform k m => "qc_no_transform " ++ k ++ " (" ++ qmiss_str m ++ ")"
  | qc_image k m => "qc_image " ++ k ++ " (" ++ tfm_str m ++ ")"
  | qc_not_one_gen t => "qc_not_one_gen " ++ qst t
  | qc_no_iso en v u => "qc_no_iso " ++ en ++ " (" ++ v ++ ", " ++ u ++ ")"
  | qc_no_preimage en w => "qc_no_preimage " ++ en ++ " " ++ w
  | qc_no_q1_return a => "qc_no_q1_return " ++ a
  | qc_no_q2_return a => "qc_no_q2_return " ++ a
  | qc_no_q2_fk k => "qc_no_q2_fk " ++ k
  | qc_no_q2_image k x => "qc_no_q2_image " ++ k ++ " " ++ x
  | qc_no_new_block en => "qc_no_new_block " ++ en
  end.

Definition qc_from_str (p : string * (string + string)) : string :=
  match p with
  | (x, inl en) => x ++ ":" ++ en
  | (x, inr ty) => x ++ ":" ++ ty ++ "(type)"
  end.

(* A query, one line per block, WHERE equation, return term and clause
   entry, in the order held (as eval_query_redundancy_kit.qshow). *)
(* CQL-style term printing (copy of base_transform_check_kit.cqls):
   x.a for an attribute or foreign key applied to x, f(u, v) for a
   function symbol, a constant bare. *)
Fixpoint qcs (t : inst_term string string string string string string string string) : string :=
  match t with
  | @t_var _ _ _ _ _ _ _ _ x => x
  | @t_sym _ _ _ _ _ _ _ _ f [] => f
  | @t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat ", " (map qcs xs) ++ ")"
  | @t_att _ _ _ _ _ _ _ _ a u => qcs u ++ "." ++ a
  | @t_fk _ _ _ _ _ _ _ _ k u => qcs u ++ "." ++ k
  | @t_gen _ _ _ _ _ _ _ _ g => g
  | @t_sk _ _ _ _ _ _ _ _ s => s
  | @t_obj _ _ _ _ _ _ _ _ o _ => o
  end.

Definition qc_show (Q : QRY) : list string :=
  List.concat [
    flat_map (fun eb =>
      ("block " ++ fst eb ++ ": from " ++ String.concat " " (map qc_from_str (qb_from (snd eb))))
      :: map (fun w => "  where " ++ qcs (ieq_lhs w) ++ " = " ++ qcs (ieq_rhs w))
             (qb_where (snd eb)))
      (q_ens Q);
    map (fun p => "return " ++ fst p ++ " -> " ++ qcs (snd p)) (q_atts Q);
    flat_map (fun kc =>
      List.app
        (map (fun p => "fk " ++ fst kc ++ " gen " ++ fst p ++ " -> " ++ qcs (snd p))
             (qk_gens (snd kc)))
        (map (fun p => "fk " ++ fst kc ++ " sk " ++ fst p ++ " -> " ++ qcs (snd p))
             (qk_sks (snd kc))))
      (q_fks Q)].

Definition qcr_show (r : QCR) : list string :=
  match r with inl Q => qc_show Q | inr e => ["error " ++ qcerr_str e] end.

Fixpoint ls_eqb (a b : list string) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => String.eqb x y && ls_eqb a' b'
  | _, _ => false
  end.

(* ------------------------------------------------------------------ *)
(* 3. The eight propositions as booleans                               *)
(* ------------------------------------------------------------------ *)

Definition PROG : Type := HS -> CMP -> CMP -> CMP -> QRY -> QRY -> QCR.
Definition piece : PROG := qcomp_with.

(* Schemas compared through their input lines (every part printed). *)
Definition sch_eqb (S T : SCH) : bool :=
  ls_eqb (schema_lines str_shows "s" "t" None [] S) (schema_lines str_shows "s" "t" None [] T).

Definition srt_sum_eqb (a b : string + string) : bool :=
  match a, b with
  | inl x, inl z => String.eqb x z
  | inr x, inr z => String.eqb x z
  | _, _ => false
  end.

(* query_comp_src_dst *)
Definition b_src_dst (Q1 Q2 Q : QRY) : bool :=
  sch_eqb (q_src Q) (q_src Q1) && sch_eqb (q_dst Q) (q_dst Q2).

(* query_comp_keys *)
Definition b_keys (Q2 Q : QRY) : bool :=
  ls_eqb (map fst (q_ens Q)) (sch_ens (q_dst Q2))
  && ls_eqb (map fst (q_atts Q)) (map fst (sch_atts (q_dst Q2)))
  && ls_eqb (map fst (q_fks Q)) (map fst (sch_fks (q_dst Q2))).

(* query_comp_from, for one entity e (the statement quantifies over
   every e with both blocks present; e not a key gives true). *)
Fixpoint q1_sorts (c1 cT : CMP) (Q1 : QRY) (l : list (string * string))
    : option (list (string + string)) :=
  match l with
  | [] => Some []
  | p :: l' =>
      match q_block_of sd Q1 (snd p), q1_sorts c1 cT Q1 l' with
      | Some b1, Some r => Some (List.app (map snd (qc_q1_vars c1 cT sd b1)) r)
      | _, _ => None
      end
  end.

Definition b_from_at (c1 c2 cT : CMP) (Q1 Q2 Q : QRY) (e : string) : bool :=
  match q_block_of sd Q e, q_block_of sd Q2 e with
  | Some b, Some b2 =>
      let fr2 := qc_dedup sd [] (qb_from b2) in
      match q1_sorts c1 cT Q1 (qc_sort c2 (qb_gens_of fr2)) with
      | None => false
      | Some s1 =>
          list_eqb srt_sum_eqb (map snd (qb_from b))
            (List.app s1 (map (fun p => @inr string string (snd p)) (qc_sort cT (qb_sks_of fr2))))
          && ls_eqb (map fst (qb_from b)) (map vv (List.seq 0 (List.length (qb_from b))))
      end
  | _, _ => true
  end.

Definition b_from (c1 c2 cT : CMP) (Q1 Q2 Q : QRY) : bool :=
  forallb (b_from_at c1 c2 cT Q1 Q2 Q)
    (List.app (map fst (q_ens Q)) (List.app (map fst (q_ens Q2)) (sch_ens (q_dst Q2)))).

(* query_comp_fk_vars, for each foreign key of U (first entry). *)
Definition b_fk_vars_at (Q2 Q : QRY) (k : string) : bool :=
  match assoc_lookup sd k (sch_fks (q_dst Q2)) with
  | None => true
  | Some (e1, e2) =>
      match q_fk_of sd Q k, q_block_of sd Q e2 with
      | Some c, Some b =>
          ls_eqb (map fst (qk_gens c)) (map fst (qb_gens_of (qb_from b)))
          && ls_eqb (map fst (qk_sks c)) (map fst (qb_sks_of (qb_from b)))
      | _, _ => true
      end
  end.

Definition b_fk_vars (Q2 Q : QRY) : bool :=
  forallb (b_fk_vars_at Q2 Q) (List.app (map fst (sch_fks (q_dst Q2))) (map fst (q_fks Q))).

(* The part-by-part descriptions of the statement, with strings. *)
Definition blk_decl (hs : HS) (c1 c2 cT : CMP) (Q1 Q2 : QRY) (e : string) :=
  qc_block_decl _ _ _ _ _ _ _ _ _ _ _ _ _ _ sjt otest vv "_y_" c1 c2 cT hs
    sd sd sd sd sd sd sd Q1 Q2 e.

Definition att_decl (hs : HS) (c1 c2 cT : CMP) (Q1 Q2 : QRY) (a e : string) :=
  qc_att_decl _ _ _ _ _ _ _ _ _ _ _ _ _ _ sjt otest vv "_y_" c1 c2 cT hs
    sd sd sd sd sd sd sd sd Q1 Q2 a e.

Definition fk_decl (hs : HS) (c1 c2 cT : CMP) (Q1 Q2 : QRY) (k e1 e2 : string) :=
  qc_fk_decl _ _ _ _ _ _ _ _ _ _ _ _ _ _ sjt otest vv "_y_" c1 c2 cT hs
    sd sd sd sd sd sd sd sd Q1 Q2 k e1 e2.

Definition is_inl {A B : Type} (r : A + B) : bool :=
  match r with inl _ => true | inr _ => false end.

(* query_comp_blocks: each block of Q (first entry of its key) is
   qc_block_decl of its entity. *)
Definition b_blocks (hs : HS) (c1 c2 cT : CMP) (Q1 Q2 Q : QRY) : bool :=
  forallb (fun e =>
    match q_block_of sd Q e with
    | None => true
    | Some b => match blk_decl hs c1 c2 cT Q1 Q2 e with
                | inl b' => blk_eqb b b'
                | inr _ => false
                end
    end) (map fst (q_ens Q)).

(* query_comp_atts: for each attribute a: e -> ty of U (first entry). *)
Definition b_atts (hs : HS) (c1 c2 cT : CMP) (Q1 Q2 Q : QRY) : bool :=
  forallb (fun a =>
    match assoc_lookup sd a (sch_atts (q_dst Q2)) with
    | None => true
    | Some (e, _) => match att_decl hs c1 c2 cT Q1 Q2 a e, q_att_of sd Q a with
                     | inl t, Some t' => tm_eqb t t'
                     | _, _ => false
                     end
    end) (map fst (sch_atts (q_dst Q2))).

(* query_comp_fks: for each foreign key k: e1 -> e2 of U (first entry). *)
Definition b_fks (hs : HS) (c1 c2 cT : CMP) (Q1 Q2 Q : QRY) : bool :=
  forallb (fun k =>
    match assoc_lookup sd k (sch_fks (q_dst Q2)) with
    | None => true
    | Some (e1, e2) => match fk_decl hs c1 c2 cT Q1 Q2 k e1 e2, q_fk_of sd Q k with
                       | inl c, Some c' => qk_eqb c c'
                       | _, _ => false
                       end
    end) (map fst (sch_fks (q_dst Q2))).

(* The three hypotheses of query_comp_ok. *)
Definition ok_hyps (hs : HS) (c1 c2 cT : CMP) (Q1 Q2 : QRY) : bool :=
  let U := q_dst Q2 in
  forallb (fun e => is_inl (blk_decl hs c1 c2 cT Q1 Q2 e)) (sch_ens U)
  && forallb (fun p => match p with
                       | (k, (e1, e2)) => smem e1 (sch_ens U) && smem e2 (sch_ens U)
                                          && is_inl (fk_decl hs c1 c2 cT Q1 Q2 k e1 e2)
                       end) (sch_fks U)
  && forallb (fun p => match p with
                       | (a, (e, _)) => smem e (sch_ens U)
                                        && is_inl (att_decl hs c1 c2 cT Q1 Q2 a e)
                       end) (sch_atts U).

Definition bstr (b : bool) : string := if b then "true" else "false".

(* The eight propositions of a program P on one input, with the
   arguments hs c1 c2 cT passed both to P and to the descriptions (the
   statement quantifies over them once). A refusal (inr) makes the
   first seven hold; query_comp_ok then holds only if its hypotheses
   fail. *)
Definition props8 (P : PROG) (hs : HS) (c1 c2 cT : CMP) (Q1 Q2 : QRY) : list bool :=
  let r := P hs c1 c2 cT Q1 Q2 in
  let ok := implb (ok_hyps hs c1 c2 cT Q1 Q2) (is_inl r) in
  match r with
  | inr _ => [true; true; true; true; true; true; true; ok]
  | inl Q => [b_src_dst Q1 Q2 Q; b_keys Q2 Q; b_from c1 c2 cT Q1 Q2 Q; b_fk_vars Q2 Q;
              b_blocks hs c1 c2 cT Q1 Q2 Q; b_atts hs c1 c2 cT Q1 Q2 Q;
              b_fks hs c1 c2 cT Q1 Q2 Q; ok]
  end.

Definition prop_names : list string :=
  ["src_dst"; "keys"; "from"; "fk_vars"; "blocks"; "atts"; "fks"; "ok"].

Definition props_str (l : list bool) : string :=
  String.concat " " (map (fun p => fst p ++ "=" ++ bstr (snd p)) (combine prop_names l)).

(* The names of the propositions that fail. *)
Definition props_failed (l : list bool) : list string :=
  map fst (filter (fun p => negb (snd p)) (combine prop_names l)).

Definition all_true (l : list bool) : bool := forallb (fun b => b) l.

(* Everything about one example: the answer, then the eight props. *)
Definition report (Q1 Q2 : QRY) : list string :=
  List.app (qcr_show (qcomp Q1 Q2))
    ["props: " ++ props_str (props8 piece hs_trove ent_cmp ent_cmp ent_cmp Q1 Q2)].

Definition props_ok (Q1 Q2 : QRY) : bool :=
  all_true (props8 piece hs_trove ent_cmp ent_cmp ent_cmp Q1 Q2).

(* ------------------------------------------------------------------ *)
(* 4. Other programs                                                   *)
(* ------------------------------------------------------------------ *)

Definition map_ok (f : QRY -> QRY) (r : QCR) : QCR :=
  match r with inl Q => inl (f Q) | inr e => inr e end.

(* Rewrite the WHERE of each block (given its entity). *)
Definition rewhere (f : string -> list (q_eq string string string string string string)
                         -> list (q_eq string string string string string string))
    (Q : QRY) : QRY :=
  Build_query (q_src Q) (q_dst Q)
    (map (fun eb => (fst eb, Build_q_block (qb_from (snd eb)) (f (fst eb) (qb_where (snd eb)))))
         (q_ens Q))
    (q_atts Q) (q_fks Q).

Definition clear_where (Q : QRY) : QRY := rewhere (fun _ _ => []) Q.

(* The number of WHERE equations the Q1 blocks of the entity-sorted
   FROM variables of Q2(e) bring (all of them, or the first one's
   only, in sorted order). *)
Definition n_q1_eqs (c2 : CMP) (Q1 Q2 : QRY) (e : string) (first : bool) : nat :=
  match q_block_of sd Q2 e with
  | None => 0
  | Some b2 =>
      let gs := qc_sort c2 (qb_gens_of (qc_dedup sd [] (qb_from b2))) in
      let gs' := if first then firstn 1 gs else gs in
      fold_right (fun p n => match q_block_of sd Q1 (snd p) with
                             | Some b1 => List.length (qb_where b1) + n
                             | None => n
                             end) 0 gs'
  end.

(* Always refuses. *)
Definition t_refuse : PROG := fun _ _ _ _ _ _ => inr qc_anomaly.
(* The piece, then every WHERE dropped. *)
Definition t_no_where : PROG := fun hs c1 c2 cT Q1 Q2 => map_ok clear_where (piece hs c1 c2 cT Q1 Q2).
(* Ignores Q2's WHERE (the piece on Q2 without it). *)
Definition t_ignore_q2_where : PROG := fun hs c1 c2 cT Q1 Q2 => piece hs c1 c2 cT Q1 (clear_where Q2).
(* Ignores Q1's WHERE. *)
Definition t_ignore_q1_where : PROG := fun hs c1 c2 cT Q1 Q2 => piece hs c1 c2 cT (clear_where Q1) Q2.
(* Sorts FROM variables by their names alone (ignores the passed-in
   comparisons). *)
Definition t_keyorder : PROG := fun hs _ _ _ Q1 Q2 => piece hs key_cmp key_cmp key_cmp Q1 Q2.
(* Keeps FROM variables in written order (no sort). *)
Definition no_cmp : CMP := fun _ _ => Gt.
Definition t_unsorted : PROG := fun hs _ _ _ Q1 Q2 => piece hs no_cmp no_cmp no_cmp Q1 Q2.
(* The piece, then every foreign-key clause emptied. *)
Definition t_drop_fk_vars : PROG := fun hs c1 c2 cT Q1 Q2 =>
  map_ok (fun Q => Build_query (q_src Q) (q_dst Q) (q_ens Q) (q_atts Q)
                     (map (fun kc => (fst kc, Build_q_fk [] [])) (q_fks Q)))
         (piece hs c1 c2 cT Q1 Q2).
(* The piece, then each foreign-key clause's type part dropped. *)
Definition t_drop_fk_sks : PROG := fun hs c1 c2 cT Q1 Q2 =>
  map_ok (fun Q => Build_query (q_src Q) (q_dst Q) (q_ens Q) (q_atts Q)
                     (map (fun kc => (fst kc, Build_q_fk (qk_gens (snd kc)) [])) (q_fks Q)))
         (piece hs c1 c2 cT Q1 Q2).
(* The piece, then every return term replaced by the first type-sorted
   FROM variable of the first block (or left as it is). *)
Definition t_wrong_atts : PROG := fun hs c1 c2 cT Q1 Q2 =>
  map_ok (fun Q =>
    let junk := match q_ens Q with
                | eb :: _ => match qb_sks_of (qb_from (snd eb)) with
                             | p :: _ => Some (sk (fst p)) | [] => None end
                | [] => None end in
    Build_query (q_src Q) (q_dst Q) (q_ens Q)
      (map (fun p => (fst p, match junk with Some t => t | None => snd p end)) (q_atts Q))
      (q_fks Q)) (piece hs c1 c2 cT Q1 Q2).
(* Ignores Q1: Q2 itself, with Q1's source (Q2 typed as a query from S). *)
Definition t_ignore_q1 : PROG := fun _ _ _ _ Q1 Q2 =>
  inl (Build_query (q_src Q1) (q_dst Q2) (q_ens Q2) (q_atts Q2) (q_fks Q2)).
(* The piece with the composite's source and target swapped to Q1's
   target and Q2's source. *)
Definition t_wrong_sides : PROG := fun hs c1 c2 cT Q1 Q2 =>
  map_ok (fun Q => Build_query (q_dst Q1) (q_src Q2) (q_ens Q) (q_atts Q) (q_fks Q))
         (piece hs c1 c2 cT Q1 Q2).

(* --- added in the second pass, against the four new propositions --- *)

(* Each block's Q1 equations once, not twice: w1 ++ w2. As a set the
   same WHERE, so CQL's output cannot tell it apart. *)
Definition t_where_once : PROG := fun hs c1 c2 cT Q1 Q2 =>
  map_ok (rewhere (fun e w => let n := n_q1_eqs c2 Q1 Q2 e false in
                              List.app (firstn n w) (skipn (n + n) w)))
         (piece hs c1 c2 cT Q1 Q2).
(* Only the first pair's Q1 equations (and Q2's): a different WHERE when
   a later entity-sorted FROM variable of Q2(e) has a Q1 block with a
   WHERE. *)
Definition t_where_first : PROG := fun hs c1 c2 cT Q1 Q2 =>
  map_ok (rewhere (fun e w => let n := n_q1_eqs c2 Q1 Q2 e false in
                              let n1 := n_q1_eqs c2 Q1 Q2 e true in
                              List.app (firstn n1 w) (skipn (n + n) w)))
         (piece hs c1 c2 cT Q1 Q2).
(* Ignores the passed-in hs_order: the heads in the order first met. *)
Definition t_hs_id : PROG := fun _ c1 c2 cT Q1 Q2 => piece hs_id c1 c2 cT Q1 Q2.
(* Ignores hs_order: the heads in reverse order first met. *)
Definition t_hs_rev : PROG := fun _ c1 c2 cT Q1 Q2 => piece hs_rev c1 c2 cT Q1 Q2.
(* Ignores hs_order: Trove's order always. *)
Definition t_hs_trove : PROG := fun _ c1 c2 cT Q1 Q2 => piece hs_trove c1 c2 cT Q1 Q2.
(* The piece, but every refusal is qc_anomaly. *)
Definition t_err_kind : PROG := fun hs c1 c2 cT Q1 Q2 =>
  match piece hs c1 c2 cT Q1 Q2 with inl Q => inl Q | inr _ => inr qc_anomaly end.

Fixpoint all_inl {A B : Type} (l : list (string * (A + B))) : option (list (string * A)) :=
  match l with
  | [] => Some []
  | (k, inl x) :: l' => match all_inl l' with Some r => Some ((k, x) :: r) | None => None end
  | (_, inr _) :: _ => None
  end.

(* Builds the composite from the descriptions alone: U's entities,
   foreign keys and attributes in U's order, each from qc_block_decl /
   qc_fk_decl / qc_att_decl; when one of them refuses, the piece. *)
Definition t_assemble : PROG := fun hs c1 c2 cT Q1 Q2 =>
  let U := q_dst Q2 in
  match all_inl (map (fun e => (e, blk_decl hs c1 c2 cT Q1 Q2 e)) (sch_ens U)),
        all_inl (map (fun p => (fst p, fk_decl hs c1 c2 cT Q1 Q2 (fst p) (fst (snd p)) (snd (snd p))))
                     (sch_fks U)),
        all_inl (map (fun p => (fst p, att_decl hs c1 c2 cT Q1 Q2 (fst p) (fst (snd p))))
                     (sch_atts U)) with
  | Some ens, Some fks, Some atts => inl (Build_query (q_src Q1) U ens atts fks)
  | _, _, _ => piece hs c1 c2 cT Q1 Q2
  end.

(* The piece, then every later entry of an entity already keyed gets an
   empty block (only differs when U lists an entity twice). *)
Fixpoint dup_junk {B : Type} (empty : B) (seen : list string) (l : list (string * B))
    : list (string * B) :=
  match l with
  | [] => []
  | (k, b) :: l' => (k, if smem k seen then empty else b) :: dup_junk empty (k :: seen) l'
  end.

Definition t_dup_junk : PROG := fun hs c1 c2 cT Q1 Q2 =>
  map_ok (fun Q => Build_query (q_src Q) (q_dst Q) (dup_junk (Build_q_block [] []) [] (q_ens Q))
                     (q_atts Q) (q_fks Q))
         (piece hs c1 c2 cT Q1 Q2).

Definition programs : list (string * PROG) :=
  [("piece", piece); ("always_refuse", t_refuse); ("no_where", t_no_where);
   ("ignore_q2_where", t_ignore_q2_where); ("ignore_q1_where", t_ignore_q1_where);
   ("keyorder", t_keyorder); ("unsorted", t_unsorted); ("drop_fk_vars", t_drop_fk_vars);
   ("drop_fk_sks", t_drop_fk_sks); ("wrong_atts", t_wrong_atts); ("ignore_q1", t_ignore_q1);
   ("wrong_sides", t_wrong_sides); ("where_once", t_where_once); ("where_first", t_where_first);
   ("hs_id", t_hs_id); ("hs_rev", t_hs_rev); ("hs_trove", t_hs_trove); ("err_kind", t_err_kind);
   ("assemble", t_assemble); ("dup_junk", t_dup_junk)].

(* For each program, run with hs_trove and the entry comparisons of
   section 1: the props it breaks, and whether its answer prints the
   same as the piece's. *)
Definition trivials_with (hs : HS) (Q1 Q2 : QRY) : list string :=
  map (fun np =>
         let ps := props8 (snd np) hs ent_cmp ent_cmp ent_cmp Q1 Q2 in
         fst np ++ ": breaks [" ++ String.concat " " (props_failed ps) ++ "]"
         ++ "; same answer as piece: "
         ++ bstr (ls_eqb (qcr_show (snd np hs ent_cmp ent_cmp ent_cmp Q1 Q2))
                         (qcr_show (piece hs ent_cmp ent_cmp ent_cmp Q1 Q2))))
    programs.

Definition trivials (Q1 Q2 : QRY) : list string := trivials_with hs_trove Q1 Q2.

(* The names of the programs that break at least one prop. *)
Definition caught_on (hs : HS) (Q1 Q2 : QRY) : list string :=
  map fst (filter (fun np => negb (all_true (props8 (snd np) hs ent_cmp ent_cmp ent_cmp Q1 Q2)))
                  programs).

(* ------------------------------------------------------------------ *)
(* 5. Comparison helpers                                               *)
(* ------------------------------------------------------------------ *)

(* What CQL does with `query Q1 = literal...`, `query Q2 = literal
...`, `query Q = [Q1; Q2]`: each literal goes through makeQuery2
   and the Query constructor (eval-query-check), with its own options
   over the file's options; then doCompose (this piece) and makeQuery2
   with the file's options (no options on [; ] in the examples): with
   query_remove_redundancy = false the composite goes straight to the
   Query constructor. `views` prints what the file declares about Q
   once it is accepted. Every block uses the congruence decider. hs is
   the hs_order passed to the piece (hs_trove in every comparison). *)
Definition comp_cmp (hs : HS) (g o1 o2 : list (string * string)) (Q1 Q2 : QRY)
    (views : QRY -> list string) : list string :=
  match eqc (all_d dcong) no_dv (q_dv_of (List.app o1 g)) Q1 with
  | eqc_bad e => ["error Q1: " ++ err_str e]
  | _ =>
  match eqc (all_d dcong) no_dv (q_dv_of (List.app o2 g)) Q2 with
  | eqc_bad e => ["error Q2: " ++ err_str e]
  | _ =>
  match qcomp_with hs ent_cmp ent_cmp ent_cmp Q1 Q2 with
  | inr e => ["error " ++ qcerr_str e]
  | inl Q =>
      match eqc (all_d dcong) no_dv (q_dv_of g) Q with
      | eqc_bad e => ["error " ++ err_str e]
      | _ => views Q
      end
  end end end.

(* query NAME = [ Q1; Q2 ] *)
Definition compose_line (name q1 q2 : string) : list string :=
  [ci_sx ["query"; ci_q name; ci_q "compose"; ci_q q1; ci_q q2]].

(* The input lines of a file `options g; typeside; schemas S T U;
   query Q1 = literal: S -> T {.. options o1}; query Q2 = literal:
   T -> U {.. options o2}; query Q = [ Q1; Q2 ]`, then `rest` (the
   frozen / lambda lines). S, T, U are read from the queries (T from
   Q1's target; Q2's source is printed within Q2's lines). *)
Definition comp_input (g : list (string * string)) (ts : TS) (o1 o2 : list (string * string))
    (Q1 Q2 : QRY) (rest : list (list string)) : list string :=
  input_of (List.app
    [global_options_block g;
     typeside_block str_shows "Ty" [] ts;
     schema_block str_shows "S" "Ty" [] (q_src Q1);
     schema_block str_shows "T" "Ty" [] (q_dst Q1);
     schema_block str_shows "U" "Ty" [] (q_dst Q2);
     query_lines "Q1" "S" "T" "Ty" (cql_options o1) Q1;
     query_lines "Q2" "T" "U" "Ty" (cql_options o2) Q2;
     compose_line "Q" "Q1" "Q2"] rest).
