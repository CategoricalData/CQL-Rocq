(* Shared helpers for the examples of piece eval-id-law. Not an example by itself.
   Nothing here is used by the
   spec. All carriers are strings.

   Contents
   1. iso_b: a boolean reading of the spec's eil_iso on concrete views,
      with a row test for each side and a value test (vrel). It checks
      the three parts of eil_iso clause by clause:
        rows   for each entity of sch_ens S, both views give Some, the
               image of l1 under f e and l2 hold each row equally often
               (count, the same as Permutation for a decidable equality)
               and f e is injective on l1;
        fks    for each key of sch_fks that key_lookup reads (first
               entry), each row x of its source entity in v1: both
               images exist and correspond under f;
        atts   the same for attributes, values related by vrel.
      It is evidence on one input, not a proof.
   2. The eval half on a presented instance I: T (base_saturate), A
      (talg_of on inst_collage I, exactly as the statement writes it),
      eval_inst of query_id v (inst_sch I); the views of the statement;
      the named bijection f e x = mk_eval_row e [(v, inl x)] (statement
      notes, alternative 3).
   3. The co-eval half: JT, JA as in the statement, coeval_tables of
      query_id v S; a bijection found by search (each row x of J at e is
      sent to the row of CT whose representative is the generator
      (v, x, e)); the two null clauses; the value relation read with the
      congruence decider on P's collage (evidence; pres_provable itself
      is a Prop). *)

From Stdlib Require Import List String Bool PeanoNat ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_decide_cong Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard
  Spec.rel_query Spec.eval_inst Spec.eval_coeval_pres Spec.eval_coeval
  Spec.eval_id_law
  Examples.base_saturate_kit Examples.base_talg_kit Examples.rel_query_kit.
From CqlCoq Require Spec.eval_query_id.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. eil_iso as a boolean                                             *)
(* ------------------------------------------------------------------ *)

Definition cnt {R : Type} (eqb : R -> R -> bool) (x : R) (l : list R) : nat :=
  List.length (filter (eqb x) l).

Definition perm_b {R : Type} (eqb : R -> R -> bool) (l m : list R) : bool :=
  Nat.eqb (List.length l) (List.length m)
  && forallb (fun x => Nat.eqb (cnt eqb x l) (cnt eqb x m)) (l ++ m).

Definition inj_b {R1 R2 : Type} (eqb1 : R1 -> R1 -> bool) (eqb2 : R2 -> R2 -> bool)
    (g : R1 -> R2) (l : list R1) : bool :=
  forallb (fun x => forallb (fun y => implb (eqb2 (g x) (g y)) (eqb1 x y)) l) l.

Definition rows_part {R1 R2 W1 W2 : Type} (S : SCH)
    (v1 : eil_view string string string R1 W1) (v2 : eil_view string string string R2 W2)
    (eqb1 : R1 -> R1 -> bool) (eqb2 : R2 -> R2 -> bool) (f : string -> R1 -> R2) : bool :=
  forallb (fun e =>
    match eil_rows v1 e, eil_rows v2 e with
    | Some l1, Some l2 => perm_b eqb2 (map (f e) l1) l2 && inj_b eqb1 eqb2 (f e) l1
    | _, _ => false
    end) (sch_ens S).

Definition fks_part {R1 R2 W1 W2 : Type} (S : SCH)
    (v1 : eil_view string string string R1 W1) (v2 : eil_view string string string R2 W2)
    (eqb2 : R2 -> R2 -> bool) (f : string -> R1 -> R2) : bool :=
  forallb (fun k =>
    match key_lookup string_dec k (sch_fks S) with
    | None => true
    | Some (e, e') =>
        match eil_rows v1 e with
        | None => true
        | Some l1 =>
            forallb (fun x =>
              match eil_fk v1 x k with
              | None => false
              | Some y =>
                  match eil_fk v2 (f e x) k with
                  | Some z => eqb2 z (f e' y)
                  | None => false
                  end
              end) l1
        end
    end) (map fst (sch_fks S)).

Definition atts_part {R1 R2 W1 W2 : Type} (S : SCH)
    (v1 : eil_view string string string R1 W1) (v2 : eil_view string string string R2 W2)
    (vrelb : W1 -> W2 -> bool) (f : string -> R1 -> R2) : bool :=
  forallb (fun a =>
    match key_lookup string_dec a (sch_atts S) with
    | None => true
    | Some (e, _) =>
        match eil_rows v1 e with
        | None => true
        | Some l1 =>
            forallb (fun x =>
              match eil_att v1 x a, eil_att v2 (f e x) a with
              | Some w1, Some w2 => vrelb w1 w2
              | _, _ => false
              end) l1
        end
    end) (map fst (sch_atts S)).

Definition iso_b {R1 R2 W1 W2 : Type} (S : SCH)
    (v1 : eil_view string string string R1 W1) (v2 : eil_view string string string R2 W2)
    (eqb1 : R1 -> R1 -> bool) (eqb2 : R2 -> R2 -> bool)
    (vrelb : W1 -> W2 -> bool) (f : string -> R1 -> R2) : bool * bool * bool :=
  (rows_part S v1 v2 eqb1 eqb2 f, fks_part S v1 v2 eqb2 f, atts_part S v1 v2 vrelb f).

(* ------------------------------------------------------------------ *)
(* 2. Eval half                                                        *)
(* ------------------------------------------------------------------ *)

Abbreviation EROWk := (eval_row string string string string string string string string string).
Abbreviation EOUTk := (eval_out string string string string string string string string string
                        string string string).

Definition qidk (v : string) (S : SCH) : QRY := Spec.eval_query_id.query_id v S.

Definition evk (Q : QRY) (T : TB) (A : TA) (q : QF) :=
  eval_inst string string string string string string string string string string string string
    sd sd sd sd sd sd sd sd sd Q T A q.

Definition rowbk (r s : EROWk) : bool :=
  eval_row_eqb string string string string string string string string string
    sd sd sd sd sd sd sd sd sd r s.

Inductive erun : Type :=
| er_sat (w : STOP)
| er_talg (w : TSTOP)
| er_eval
| er_ok (T : TB) (A : TA) (o : EOUTk).

(* The statement's hypotheses, computed: T from saturate_inst d fuel I,
   A from talg_of S (inst_collage I) T, o from eval_inst of
   query_id v S on T, A and the question function q. *)
Definition eval_id_run (v : string) (d : DEC) (fuel : nat) (q : QF) (I : IP) : erun :=
  match sat d fuel I with
  | run_stop w => er_sat w
  | run_ok T =>
      match ta_of (inst_sch I) (inst_collage I) T with
      | ta_stop w => er_talg w
      | ta_ok A =>
          match evk (qidk v (inst_sch I)) T A q with
          | ev_ok o => er_ok T A o
          | ev_stop _ => er_eval
          end
      end
  end.

Definition erun_kind (r : erun) : string :=
  match r with
  | er_sat _ => "stop: saturation"
  | er_talg _ => "stop: type algebra"
  | er_eval => "stop: eval"
  | er_ok _ _ _ => "ok"
  end.

Definition tview (T : TB) (A : TA) :=
  eil_tables_view sd sd sd sd T A.

Definition eview (o : EOUTk) :=
  eil_eval_view sd sd sd sd sd sd sd sd sd o.

(* The bijection named in statement notes, alternative 3. *)
Definition f_named (v : string) (e : string) (x : nat) : EROWk :=
  mk_eval_row e [(v, inl x)].

Definition ttm_eqb (t u : TTM) : bool := tteqb t u.

(* evo_talg o = A: compared as lists (generators with types, equations). *)
Fixpoint list_eqb' {X : Type} (f : X -> X -> bool) (l m : list X) : bool :=
  match l, m with
  | [], [] => true
  | x :: l', y :: m' => f x y && list_eqb' f l' m'
  | _, _ => false
  end.
Definition tgen_eqb (p q : TGEN * string) : bool :=
  match fst p, fst q with
  | inl s, inl s' => String.eqb s s'
  | inr (x, a), inr (y, b) => Nat.eqb x y && String.eqb a b
  | _, _ => false
  end && String.eqb (snd p) (snd q).
Definition talg_eqb (A B : TA) : bool :=
  list_eqb' tgen_eqb (talg_sks A) (talg_sks B)
  && list_eqb' (fun p q => tteqb (fst p) (fst q) && tteqb (snd p) (snd q)) (talg_eqs A) (talg_eqs B).

(* The eval half on one input: (kind, talg kept, iso with f_named). *)
Definition eval_id_check (v : string) (d : DEC) (fuel : nat) (q : QF) (I : IP)
    : string * bool * (bool * bool * bool) :=
  match eval_id_run v d fuel q I with
  | er_ok T A o =>
      ("ok", talg_eqb (evo_talg o) A,
       iso_b (inst_sch I) (tview T A) (eview o) Nat.eqb rowbk ttm_eqb (f_named v))
  | r => (erun_kind r, false, (false, false, false))
  end.

(* Row counts of each entity on both sides. *)
Definition eval_id_sizes (v : string) (d : DEC) (fuel : nat) (q : QF) (I : IP)
    : list (string * nat * nat) :=
  match eval_id_run v d fuel q I with
  | er_ok T A o =>
      map (fun e => (e, List.length (sat_en sd T e),
                     match eil_rows (eview o) e with Some l => List.length l | None => 0 end))
          (sch_ens (inst_sch I))
  | _ => []
  end.
