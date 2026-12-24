(* Shared helpers for the examples of piece eval-inst. Not an example by itself.
   Nothing here is used by the
   spec. All twelve carriers are strings.

   Contents
   1. ev / evq: the spec's eval_inst and eval_question with string_dec as
      every decider.
   2. eval_of: eval on the instance presented by I: I's tables
      (base_saturate, via Examples.base_saturate_kit.sat), I's type
      algebra (base_talg, via Examples.base_talg_kit.ta) and I's decider
      (the question function the same decider d builds on I's whole
      collage, iq below). A test decider can be
      given for the WHERE questions apart from the one that saturates
      (eval_of2).
   3. Printing: a readable listing (plan, rows with their cells, foreign
      keys, attributes) and the comparison format:
      I as base_talg_kit.cmp_ta prints it (I must have talg_reduction = 0
      in the.cql file), then the eval instance: for each entity of the
      target schema, in order, its foreign keys and attributes and one
      row line per result row. A result row is written <entity>.<n>, n its
      place in the spec's list; a foreign key cell is the place of the
      row eval_fk gives among the target entity's rows (eval_row_eqb); an
      attribute cell is the value printed as CQL prints a term, a
      generator x.a of I's type algebra as the null ?x.a.
      CQL's own row ids and cell order are not compared: CQL renumbers
      the rows and does not print the cells (tuples), so the comparison
      is of the bag of rows up to renaming, which is what is meant when
      join order and indices differ.
   4. Small boolean checks.
   5. Input line for `instance NAME = eval Q I { options... }`. *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_transform
  Spec.base_saturate Spec.base_talg Spec.rel_query Spec.eval_inst
  Examples.base_saturate_kit Examples.base_talg_kit Examples.rel_query_kit
  Show.cql_input.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. The spec on strings *)
Abbreviation EROW := (eval_row string string string string string string string string string).
Abbreviation ECELL := (eval_cell string string string string string string string string).
Abbreviation EOUT := (eval_out string string string string string string string string string
                        string string string).
Abbreviation ESTOP := (eval_stop string string string string string string string string string
                         string string string).
Abbreviation ERUN A := (eval_run string string string string string string string string string
                          string string string A).
Abbreviation RTM := (term string string string string string EROW (talg_gen string string) string).
Abbreviation RQF := (question_fn string string string string string string EROW (talg_gen string string) string).
Definition rrow (r : EROW) : RTM := t_gen _ _ _ _ _ _ _ _ r.
Definition rfk (k : string) (t : RTM) : RTM := t_fk _ _ _ _ _ _ _ _ k t.
Definition ratt (a : string) (t : RTM) : RTM := t_att _ _ _ _ _ _ _ _ a t.
Definition rcon (f : string) : RTM := t_sym _ _ _ _ _ _ _ _ f [].
Definition rval (y : TGEN) : RTM := t_sk _ _ _ _ _ _ _ _ y.

Definition ev (Q : QRY) (T : TB) (A : TA) (q : QF) : ERUN EOUT :=
  eval_inst string string string string string string string string string string string string
    sd sd sd sd sd sd sd sd sd Q T A q.

Definition evq (Q : QRY) (T : TB) (A : TA) (q : QF) : RQF :=
  eval_question string string string string string string string string string string string string
    sd sd sd sd sd sd sd sd sd sd sd Q T A q.

Definition rowb (r s : EROW) : bool :=
  eval_row_eqb string string string string string string string string string
    sd sd sd sd sd sd sd sd sd r s.

Definition efk (Q : QRY) (T : TB) (A : TA) (k : string) (r : EROW) : ERUN EROW :=
  eval_fk string string string string string string string string string string string string
    sd sd sd sd sd sd Q T A k r.

(* 2. Eval of a presented instance *)
Inductive erun_all : Type :=
| ea_sat (w : STOP)
| ea_talg (w : TSTOP)
| ea_nodec
| ea_eval (w : ESTOP)
| ea_ok (T : TB) (A : TA) (q : QF) (o : EOUT).

(* I's decider, CQL I.dp(): the decider qd built on I's whole collage
   (entity and type side; the WHERE questions are mostly type-side),
   asked through same_term_first as CQL's KBtoDP does. None when qd is
   refused when built (CQL would refuse I itself). *)
Definition iq (qd : DEC) (f : nat) (I : IP) : option QF :=
  match qd f (inst_collage I) with built_ok q => Some (stf q) | built_refused _ => None end.

(* Saturate and build the type algebra with d (fuel f); ask the WHERE
   questions with the question function qd builds (fuel f). *)
Definition eval_of2 (d qd : DEC) (f : nat) (Q : QRY) (I : IP) : erun_all :=
  match sat d f I with
  | run_stop w => ea_sat w
  | run_ok T =>
      match ta d f I with
      | ta_stop w => ea_talg w
      | ta_ok A =>
          match iq qd f I with
          | None => ea_nodec
          | Some q =>
              match ev Q T A q with
              | ev_stop w => ea_eval w
              | ev_ok o => ea_ok T A q o
              end
          end
      end
  end.

Definition eval_of (d : DEC) (f : nat) (Q : QRY) (I : IP) : erun_all := eval_of2 d d f Q I.

(* 3. Printing *)
Definition cstr (c : ECELL) : string :=
  match c with
  | inl n => "#" ++ nat_str n
  | inr t => tshow t
  end.

Definition cells_str (r : EROW) : string :=
  "(" ++ String.concat ", " (map (fun p => fst p ++ "=" ++ cstr (snd p)) (er_cells r)) ++ ")".

(* CQL's Term.toString for a value of the type algebra: a binary symbol
   infix "(a f b)", others "f(a, b)", an external value as its text, a
   generator x.a as the null ?x.a (base_talg_kit.gen_null). The same rule
   as Examples.delta_inst_kit.vshow. *)
Fixpoint vshow (t : TTM) : string :=
  match t with
  | t_var _ _ _ _ _ _ _ _ x => x
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f [a; b] => "(" ++ vshow a ++ " " ++ f ++ " " ++ vshow b ++ ")"
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat ", " (map vshow xs) ++ ")"
  | t_sk _ _ _ _ _ _ _ _ y => gen_null y
  | t_fk _ _ _ _ _ _ _ _ k _ => match k with end
  | t_att _ _ _ _ _ _ _ _ a _ => match a with end
  | t_gen _ _ _ _ _ _ _ _ g => match g with end
  end.

Definition miss_str (m : QMISS) : string :=
  match m with
  | qm_not_fk k => "not a foreign key " ++ k
  | qm_no_block e => "no block " ++ e
  | qm_no_fk k => "no clause " ++ k
  end.

Definition estop_str (w : ESTOP) : string :=
  match w with
  | es_no_block e => "es_no_block " ++ e
  | es_type_var x ty => "es_type_var " ++ x ++ " " ++ ty
  | es_no_cell x => "es_no_cell " ++ x
  | es_cell_not_row x => "es_cell_not_row " ++ x
  | es_cell_not_value x => "es_cell_not_value " ++ x
  | es_bad_query_term t => "es_bad_query_term " ++ tshow t
  | es_no_repr x => "es_no_repr " ++ nat_str x
  | es_no_fk_row k x => "es_no_fk_row " ++ k ++ " " ++ nat_str x
  | es_no_att_value x a => "es_no_att_value " ++ nat_str x ++ " " ++ a
  | es_no_sk_value s => "es_no_sk_value " ++ s
  | es_no_row_of t => "es_no_row_of " ++ tshow t
  | es_bad_term t => "es_bad_term " ++ tshow t
  | es_bad_value y => "es_bad_value " ++ ttshow gen_str y
  | es_undecided l r why => "es_undecided " ++ tshow l ++ " = " ++ tshow r ++ ": " ++ reason_str why
  | es_fk_missing m => "es_fk_missing " ++ miss_str m
  | es_no_image k x => "es_no_image " ++ k ++ " " ++ x
  | es_no_att a => "es_no_att " ++ a
  | es_att_not_in_dst a => "es_att_not_in_dst " ++ a
  | es_not_fk_of_dst k => "es_not_fk_of_dst " ++ k
  | es_bad_result_term => "es_bad_result_term"
  end.

Definition ea_str (r : erun_all) : string :=
  match r with
  | ea_sat w => "saturation: " ++ stop_str w
  | ea_talg w => "type algebra: " ++ tstop_str w
  | ea_nodec => "no decider"
  | ea_eval w => "eval: " ++ estop_str w
  | ea_ok _ _ _ _ => "ok"
  end.

(* The rows of entity e in the result, in the spec's order. *)
Definition rows_of (o : EOUT) (e : string) : list EROW :=
  match key_lookup sd e (map (fun p => (fst p, snd (snd p))) (evo_ens o)) with
  | Some rs => rs
  | None => []
  end.

Fixpoint index_of (r : EROW) (rs : list EROW) (n : nat) : option nat :=
  match rs with
  | [] => None
  | s :: rs' => if rowb r s then Some n else index_of r rs' (S n)
  end.

Definition rid (e : string) (n : nat) : string := e ++ "." ++ nat_str n.

Fixpoint lookup_row {B : Type} (r : EROW) (l : list (EROW * B)) : option B :=
  match l with
  | [] => None
  | (s, b) :: l' => if rowb r s then Some b else lookup_row r l'
  end.

Definition fk_cell (o : EOUT) (r : EROW) (k : string) : string :=
  match lookup_row r (evo_fks o) with
  | None => "none"
  | Some fs =>
      match key_lookup sd k fs with
      | None => "none"
      | Some y =>
          match index_of y (rows_of o (er_en y)) 0 with
          | Some n => rid (er_en y) n
          | None => "notarow:" ++ cells_str y
          end
      end
  end.

Definition att_cell (o : EOUT) (r : EROW) (a : string) : string :=
  match lookup_row r (evo_atts o) with
  | None => "none"
  | Some vs => match key_lookup sd a vs with Some v => vshow v | None => "none" end
  end.

Definition dfks_from (S : SCH) (e : string) : list (string * string) :=
  map (fun p => (fst p, snd (snd p))) (filter (fun p => String.eqb (fst (snd p)) e) (sch_fks S)).
Definition datts_from (S : SCH) (e : string) : list string :=
  map fst (filter (fun p => String.eqb (fst (snd p)) e) (sch_atts S)).

Fixpoint enum {B : Type} (n : nat) (l : list B) : list (nat * B) :=
  match l with [] => [] | x :: l' => (n, x) :: enum (S n) l' end.

Definition out_lines (name : string) (D : SCH) (o : EOUT) : list string :=
  ("instance " ++ name) ::
  flat_map (fun e =>
    let fs := dfks_from D e in
    let as_ := datts_from D e in
    ("entity " ++ e)
    :: map (fun p => "fk " ++ fst p ++ " -> " ++ snd p) fs
    ++ map (fun a => "att " ++ a) as_
    ++ map (fun nr => "row " ++ rid e (fst nr) ++
             String.concat "" (map (fun p => " | " ++ fk_cell o (snd nr) (fst p)) fs) ++
             String.concat "" (map (fun a => " | " ++ att_cell o (snd nr) a) as_))
           (enum 0 (rows_of o e)))
    (sch_ens D).

(* Comparison lines: I (cmp_ta, talg_reduction = 0), then eval Q I; or one
   error line. *)
Definition cmp_eval2 (iname jname : string) (d qd : DEC) (f : nat) (Q : QRY) (I : IP) : list string :=
  match eval_of2 d qd f Q I with
  | ea_ok _ _ _ o => cmp_ta iname d f I ++ out_lines jname (q_dst Q) o
  | r => ["error " ++ ea_str r]
  end.
Definition cmp_eval (iname jname : string) (d : DEC) (f : nat) (Q : QRY) (I : IP) : list string :=
  cmp_eval2 iname jname d d f Q I.

(* Readable: per entity its plan and rows (cells), then fks and atts. *)
Definition show_out (D : SCH) (o : EOUT) : list string :=
  flat_map (fun p =>
    ("entity " ++ fst p ++ " plan [" ++ String.concat " " (fst (snd p)) ++ "]")
    :: map (fun nr =>
         let r := snd nr in
         "  " ++ rid (fst p) (fst nr) ++ " " ++ cells_str r ++
         String.concat "" (map (fun q => " " ++ fst q ++ "->" ++ fk_cell o r (fst q)) (dfks_from D (fst p))) ++
         String.concat "" (map (fun a => " " ++ a ++ "=" ++ att_cell o r a) (datts_from D (fst p))))
       (enum 0 (snd (snd p))))
    (evo_ens o).

Definition show_eval2 (d qd : DEC) (f : nat) (Q : QRY) (I : IP) : list string :=
  match eval_of2 d qd f Q I with
  | ea_ok _ _ _ o => show_out (q_dst Q) o
  | r => ["STOP " ++ ea_str r]
  end.
Definition show_eval (d : DEC) (f : nat) (Q : QRY) (I : IP) : list string := show_eval2 d d f Q I.

(* 4. Checks *)
(* Number of rows of each target entity, in order; None when no answer. *)
Definition counts2 (d qd : DEC) (f : nat) (Q : QRY) (I : IP) : option (list (string * nat)) :=
  match eval_of2 d qd f Q I with
  | ea_ok _ _ _ o => Some (map (fun p => (fst p, List.length (snd (snd p)))) (evo_ens o))
  | _ => None
  end.
Definition counts (d : DEC) (f : nat) (Q : QRY) (I : IP) := counts2 d d f Q I.

Definition is_ok (r : erun_all) : bool := match r with ea_ok _ _ _ _ => true | _ => false end.

(* The stop reason's text, or "ok". *)
Definition outcome2 (d qd : DEC) (f : nat) (Q : QRY) (I : IP) : string := ea_str (eval_of2 d qd f Q I).
Definition outcome (d : DEC) (f : nat) (Q : QRY) (I : IP) : string := outcome2 d d f Q I.

(* Every foreign key of the result lands on a row of its target entity. *)
Definition chk_fks_land (r : erun_all) : bool :=
  match r with
  | ea_ok _ _ _ o =>
      forallb (fun p => forallb (fun kv =>
        match index_of (snd kv) (rows_of o (er_en (snd kv))) 0 with Some _ => true | None => false end)
        (snd p)) (evo_fks o)
  | _ => false
  end.

(* The result's type algebra is I's (eval-types): same generators and
   equations, as lists. *)
Definition chk_talg (r : erun_all) : bool :=
  match r with
  | ea_ok _ A _ o =>
      Nat.eqb (List.length (talg_sks (evo_talg o))) (List.length (talg_sks A))
      && forallb (fun p => existsb (gen_ty_eqb p) (talg_sks A)) (talg_sks (evo_talg o))
      && Nat.eqb (List.length (talg_eqs (evo_talg o))) (List.length (talg_eqs A))
  | _ => false
  end.

(* 5. Input line *)
Definition eval_line (name qname iname : string) (xs : list cql_extra) : list string :=
  ci_sx ["instance"; ci_q name; ci_q "eval"; ci_q qname; ci_q iname] :: map show_cql_extra xs.
