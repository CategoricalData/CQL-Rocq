(* Piece base-decide-monoidal: the third equation decider, for theories
   whose equations use only symbols of at most one argument, each
   equation in at most one variable (for example schema path equations),
   in the common form of a decider (Spec.base_decide).
   Terms become words (CQL MonoidalProver's translation, with its typed
   end letters); the equations become rules between words; the rules
   are completed by Knuth-Bendix completion under the shortlex order,
   with one step limit. The answer is "equal" when the two words have
   the same normal form, "not equal" only when a checker accepts the
   completed rule set (every rule decreases, every overlap of two rules
   joins), and "did not decide" otherwise. Running out of steps is never
   "not equal".
   Not here: the automatic choice of a decider, the simplifier, and the
   KBtoDP wrapper beyond base_decide's same_term_first.
   Sources: CQL `MonoidalFreeDP.java`, `MonoidalProver.java`,
   `MonoidalFreeDPFixed.java`, `KBTheory`, `Collage.toKB`.*)

From Stdlib Require Import List PeanoNat Bool String.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.
From CqlCoq Require Import Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong.
From CqlCoq Require Import Spec.base_decide_sound.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Messages.                                                           *)
(* ------------------------------------------------------------------ *)

(* Building refuses a theory with an equation in more than one
   variable, or one that uses a symbol of two or more arguments. CQL's
   text is "Not monoidal: " followed by the printed theory; here the
   theory is replaced by the reason. *)
Definition monoidal_refusal_msg : string :=
  "Not monoidal: an equation has more than one variable or uses a symbol of two or more arguments"%string.

(* A question whose context has more than one variable, or whose terms
   use a symbol of two or more arguments. CQL's MonoidalProver.eq text
   begins "On eq, not monoidal: "; here the printed term is replaced by
   the reason. *)
Definition monoidal_question_msg : string :=
  "On eq, not monoidal: the context has more than one variable or a term uses a symbol of two or more arguments"%string.

(* Our message for a question whose context gives its variable a sort
   the theory does not have. *)
Definition monoidal_undeclared_msg : string :=
  "the context's sort is not a sort of the theory"%string.

(* Our message for a completed rule set that the checker rejects for a
   reason other than running out of steps. *)
Definition monoidal_unchecked_msg : string :=
  "the completed rules did not pass the check (a rule does not decrease or an overlap does not join)"%string.

(* ------------------------------------------------------------------ *)
(* Letters.                                                            *)
(* ------------------------------------------------------------------ *)

(* The letters of the words (CQL MonoidalProver's alphabet
   Chc<Chc<Unit, T>, C>, plus one letter per inhabited sort):
     ml_head h   a head of at most one argument: h: s -> r for one
                 argument of sort s, h: 1 -> r for none
                 (CQL: inRight(c))
     ml_end s    the end letter !_s: s -> 1 (CQL: inLeft(inRight(s)))
     ml_end1     the end letter !_1: 1 -> 1 (CQL: inLeft(inLeft(unit)))
     ml_inh s    a letter 1 -> s naming some term of sort s, for a sort
                 that has a term in the question's context
                 (MonoidalFreeDPFixed: a type that has a term only
                 through a free symbol gets a constant in CQL's prover
                 for unary symbols)
   Words are read in diagram order: the innermost symbol first. *)
Inductive mletter (Ty En Sym Fk Att Gen Sk Obj : Type) : Type :=
| ml_head (h : head Ty Sym Fk Att Gen Sk Obj)
| ml_end (s : Ty + En)
| ml_end1
| ml_inh (s : Ty + En).

Arguments ml_head {Ty En Sym Fk Att Gen Sk Obj} h.
Arguments ml_end {Ty En Sym Fk Att Gen Sk Obj} s.
Arguments ml_end1 {Ty En Sym Fk Att Gen Sk Obj}.
Arguments ml_inh {Ty En Sym Fk Att Gen Sk Obj} s.

(* What the checker says of a completed rule set. *)
Inductive mn_verdict : Type :=
| mv_accepted
| mv_out_of_steps
| mv_rejected.

Section MonoidalDecider.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation theory := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation sym_entry := (hd * (list srt * srt))%type.
  Local Abbreviation letter := (mletter Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation word := (list letter).
  Local Abbreviation rule := (word * word)%type.

  (* ---------------------------------------------------------------- *)
  (* Words of terms (CQL: MonoidalProver.trans). Needs no equality.    *)
  (* ---------------------------------------------------------------- *)

  (* The word of a term, innermost symbol first. A variable gives the
     empty word. A head without arguments c gives pre ++ [c], where pre
     is [] in an empty context and [!_s] in a context whose variable
     has sort s. A head with one argument is written after the word of
     its argument. A typeside symbol with two or more arguments has no
     word: None. *)
  Fixpoint mn_word_of (pre : word) (t : tm) {struct t} : option word :=
    match t with
    | t_var _ => Some []
    | t_sym f [] => Some (pre ++ [ml_head (h_sym f)])
    | t_sym f [u] =>
        match mn_word_of pre u with
        | Some w => Some (w ++ [ml_head (h_sym f)])
        | None => None
        end
    | t_sym _ _ => None
    | t_att a u =>
        match mn_word_of pre u with
        | Some w => Some (w ++ [ml_head (h_att a)])
        | None => None
        end
    | t_fk k u =>
        match mn_word_of pre u with
        | Some w => Some (w ++ [ml_head (h_fk k)])
        | None => None
        end
    | t_gen g => Some (pre ++ [ml_head (h_gen g)])
    | t_sk s => Some (pre ++ [ml_head (h_sk s)])
    | t_obj o ty => Some (pre ++ [ml_head (h_obj o ty)])
    end.

  (* The term uses no typeside symbol of two or more arguments (CQL:
     MonoidalFreeDP.ok on a KBExp). *)
  Definition mn_unary (t : tm) : bool :=
    match mn_word_of [] t with
    | Some _ => true
    | None => false
    end.

  (* The prefix for constants in a context of at most one variable. *)
  Definition mn_prefix (c : dp_ctx V Ty En) : word :=
    match c with
    | [] => []
    | (_, s) :: _ => [ml_end s]
    end.

  (* One equation is monoidal: at most one variable, both sides use
     only symbols of at most one argument (CQL: MonoidalFreeDP.ok). *)
  Definition mn_eq_monoidal (e : kb_eq V Ty En Sym Fk Att Gen Sk Obj)
      : bool :=
    let '(c, l, r) := e in
    Nat.leb (List.length c) 1 && mn_unary l && mn_unary r.

  Definition mn_theory_monoidal (th : theory) : bool :=
    forallb mn_eq_monoidal (kb_eqs th).

  (* ---------------------------------------------------------------- *)
  (* Equality tests and lookups.                                       *)
  (* ---------------------------------------------------------------- *)

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Definition mn_srt_eqb (a b : srt) : bool :=
    srt_eqb Ty_eq_dec En_eq_dec a b.

  Definition mn_srt_mem (a : srt) (l : list srt) : bool :=
    existsb (mn_srt_eqb a) l.

  (* KBTheory.syms.get(h): the first entry for h (base_decide_cong's
     sym_lookup, the one kb_sort reads). *)
  Definition mn_lookup (h : hd) (l : list sym_entry)
      : option (list srt * srt) :=
    sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec
               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h l.

  Definition mn_letter_eqb (a b : letter) : bool :=
    match a, b with
    | ml_head h, ml_head g =>
        head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec
                 Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h g
    | ml_end s, ml_end r => mn_srt_eqb s r
    | ml_end1, ml_end1 => true
    | ml_inh s, ml_inh r => mn_srt_eqb s r
    | _, _ => false
    end.

  Fixpoint mn_word_eqb (u w : word) : bool :=
    match u, w with
    | [], [] => true
    | a :: u', b :: w' => mn_letter_eqb a b && mn_word_eqb u' w'
    | _, _ => false
    end.

  Definition mn_rule_eqb (p q : rule) : bool :=
    mn_word_eqb (fst p) (fst q) && mn_word_eqb (snd p) (snd q).

  (* Add a rule at the end unless it is already there. *)
  Definition mn_add_rule (R : list rule) (p : rule) : list rule :=
    if existsb (mn_rule_eqb p) R then R else R ++ [p].

  (* ---------------------------------------------------------------- *)
  (* The rules for a question's context.                               *)
  (* ---------------------------------------------------------------- *)

  (* (h: s -> r).!_r = !_s, and (c: 1 -> r).!_r = !_1, for each head
     of at most one argument in the symbol table, typed by its first
     entry (CQL: MonoidalProver's constructor, after MonoidalFreeDP has
     removed the symbols of two or more arguments). *)
  Definition mn_head_rules (syms : list sym_entry) (e : sym_entry)
      : list rule :=
    match mn_lookup (fst e) syms with
    | Some ([], r) => [([ml_head (fst e); ml_end r], [ml_end1])]
    | Some ([s], r) => [([ml_head (fst e); ml_end r], [ml_end s])]
    | _ => []
    end.

  (* The sorts that have a term in a context of at most one variable:
     the variable's sort, and the result sort of every symbol of the
     table (any number of arguments, typed by its first entry) whose
     argument sorts all have a term. One pass adds at least one sort
     or changes nothing, and every sort it adds is a result sort of the
     table, so length syms + 1 passes reach the closure. *)
  Definition mn_inhabited_step (syms : list sym_entry) (acc : list srt)
      : list srt :=
    fold_left
      (fun acc e =>
         match mn_lookup (fst e) syms with
         | Some (ss, r) =>
             if forallb (fun s => mn_srt_mem s acc) ss
                && negb (mn_srt_mem r acc)
             then acc ++ [r] else acc
         | None => acc
         end)
      syms acc.

  Fixpoint mn_inhabited_iter (n : nat) (syms : list sym_entry)
      (acc : list srt) : list srt :=
    match n with
    | O => acc
    | Datatypes.S n' => mn_inhabited_iter n' syms (mn_inhabited_step syms acc)
    end.

  Definition mn_inhabited (syms : list sym_entry) (c : dp_ctx V Ty En)
      : list srt :=
    mn_inhabited_iter (Datatypes.S (List.length syms)) syms
      (match c with [] => [] | (_, s) :: _ => [s] end).

  (* The rule of one equation: the words of its two sides in its own
     context (CQL: trans(eq.first, eq.second), trans(eq.first, eq.third)). *)
  Definition mn_eq_rules (e : kb_eq V Ty En Sym Fk Att Gen Sk Obj)
      : list rule :=
    let '(c, l, r) := e in
    match mn_word_of (mn_prefix c) l, mn_word_of (mn_prefix c) r with
    | Some u, Some w => [(u, w)]
    | _, _ => []
    end.

  (* All rules before orientation, for a question in context c:
     !_1 = (empty word), the head rules, inh_s.!_s = !_1 for each sort s
     with a term in c, and the equations. *)
  Definition mn_raw_rules (th : theory) (c : dp_ctx V Ty En) : list rule :=
    ([ml_end1], [])
      :: flat_map (mn_head_rules (kb_syms th)) (kb_syms th)
      ++ map (fun s => ([ml_inh s; ml_end s], [ml_end1]))
             (mn_inhabited (kb_syms th) c)
      ++ flat_map mn_eq_rules (kb_eqs th).

  (* ---------------------------------------------------------------- *)
  (* The shortlex order.                                               *)
  (* ---------------------------------------------------------------- *)

  Fixpoint mn_nodup_letters (l : word) : word :=
    match l with
    | [] => []
    | a :: l' =>
        if existsb (mn_letter_eqb a) l' then mn_nodup_letters l'
        else a :: mn_nodup_letters l'
    end.

  (* The alphabet: every letter of the rules, once. Its order orders
     the letters. *)
  Definition mn_alphabet (R : list rule) : word :=
    mn_nodup_letters (flat_map (fun p => fst p ++ snd p) R).

  (* A letter's place in the alphabet (its length if absent). *)
  Fixpoint mn_index (a : letter) (al : word) : nat :=
    match al with
    | [] => 0
    | b :: al' => if mn_letter_eqb a b then 0 else Datatypes.S (mn_index a al')
    end.

  Fixpoint mn_lex (al : word) (u w : word) : comparison :=
    match u, w with
    | [], [] => Eq
    | [], _ :: _ => Lt
    | _ :: _, [] => Gt
    | a :: u', b :: w' =>
        match Nat.compare (mn_index a al) (mn_index b al) with
        | Eq => mn_lex al u' w'
        | o => o
        end
    end.

  (* Shortlex: shorter first, then dictionary order. *)
  Definition mn_shortlex (al : word) (u w : word) : comparison :=
    match Nat.compare (List.length u) (List.length w) with
    | Eq => mn_lex al u w
    | o => o
    end.

  (* Orient a pair: bigger side on the left. The same word twice gives
     no rule. Two different words the order does not tell apart (only
     possible for letters outside the alphabet) are kept as they are;
     the checker then rejects the rule set. *)
  Definition mn_orient (al : word) (u w : word) : option rule :=
    match mn_shortlex al u w with
    | Lt => Some (w, u)
    | Gt => Some (u, w)
    | Eq => if mn_word_eqb u w then None else Some (u, w)
    end.

  Definition mn_orient_all (al : word) (ps : list rule) : list rule :=
    fold_left
      (fun R p =>
         match mn_orient al (fst p) (snd p) with
         | Some q => mn_add_rule R q
         | None => R
         end)
      ps [].

  (* The alphabet and the oriented starting rules for context c. *)
  Definition mn_initial (th : theory) (c : dp_ctx V Ty En)
      : word * list rule :=
    let raw := mn_raw_rules th c in
    let al := mn_alphabet raw in
    (al, mn_orient_all al raw).

  (* ---------------------------------------------------------------- *)
  (* Rewriting, with the step limit.                                   *)
  (* ---------------------------------------------------------------- *)

  Fixpoint mn_is_prefix (p w : word) : bool :=
    match p, w with
    | [], _ => true
    | a :: p', b :: w' => mn_letter_eqb a b && mn_is_prefix p' w'
    | _ :: _, [] => false
    end.

  (* Rewrite at the start of w with the first rule (non-empty left side)
     that applies. *)
  Fixpoint mn_rewrite_here (R : list rule) (w : word) : option word :=
    match R with
    | [] => None
    | (l, r) :: R' =>
        match l with
        | [] => mn_rewrite_here R' w
        | _ :: _ =>
            if mn_is_prefix l w then Some (r ++ skipn (List.length l) w)
            else mn_rewrite_here R' w
        end
    end.

  (* One rewrite step at the leftmost place where a rule applies; None
     when w is a normal form. *)
  Fixpoint mn_rewrite1 (R : list rule) (w : word) : option word :=
    match mn_rewrite_here R w with
    | Some w' => Some w'
    | None =>
        match w with
        | [] => None
        | a :: w' =>
            match mn_rewrite1 R w' with
            | Some v => Some (a :: v)
            | None => None
            end
        end
    end.

  (* The normal form of w, each rewrite step costing one unit of the
     step limit. Some (normal form, steps left), or None when the limit
     ran out. *)
  Fixpoint mn_nf (fuel : nat) (R : list rule) (w : word)
      : option (word * nat) :=
    match mn_rewrite1 R w with
    | None => Some (w, fuel)
    | Some w' =>
        match fuel with
        | O => None
        | Datatypes.S f => mn_nf f R w' end
    end.

  (* ---------------------------------------------------------------- *)
  (* Critical pairs.                                                   *)
  (* ---------------------------------------------------------------- *)

  (* Proper overlaps: l1 = x y, l2 = y z with y and z non-empty and x
     non-empty; the word x y z rewrites to r1 z and to x r2. *)
  Definition mn_overlaps (p q : rule) : list (word * word) :=
    let '(l1, r1) := p in
    let '(l2, r2) := q in
    flat_map
      (fun k =>
         if Nat.ltb k (List.length l2)
            && mn_word_eqb (skipn (List.length l1 - k) l1) (firstn k l2)
         then [(r1 ++ skipn k l2, firstn (List.length l1 - k) l1 ++ r2)]
         else [])
      (seq 1 (List.length l1 - 1)).

  (* Inclusions: l1 = x l2 z with l2 non-empty; l1 rewrites to r1 and
     to x r2 z. *)
  Definition mn_inclusions (p q : rule) : list (word * word) :=
    let '(l1, r1) := p in
    let '(l2, r2) := q in
    match l2 with
    | [] => []
    | _ :: _ =>
        flat_map
          (fun i =>
             if mn_word_eqb (firstn (List.length l2) (skipn i l1)) l2
             then [(r1, firstn i l1 ++ r2 ++ skipn (i + List.length l2) l1)]
             else [])
          (seq 0 (Datatypes.S (List.length l1 - List.length l2)))
    end.

  (* Every critical pair of every ordered pair of rules (a rule with
     itself included). *)
  Definition mn_critical_pairs (R : list rule) : list (word * word) :=
    flat_map
      (fun p => flat_map (fun q => mn_overlaps p q ++ mn_inclusions p q) R)
      R.

  (* ---------------------------------------------------------------- *)
  (* Completion.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* Normalize both sides of each critical pair with R; each pair whose
     normal forms differ gives a new oriented rule. None when the step
     limit ran out. *)
  Fixpoint mn_new_rules (al : word) (R : list rule) (fuel : nat)
      (cps : list (word * word)) (acc : list rule)
      : option (list rule * nat) :=
    match cps with
    | [] => Some (acc, fuel)
    | (u, v) :: cps' =>
        match mn_nf fuel R u with
        | None => None
        | Some (u', f1) =>
            match mn_nf f1 R v with
            | None => None
            | Some (v', f2) =>
                match mn_orient al u' v' with
                | None => mn_new_rules al R f2 cps' acc
                | Some q => mn_new_rules al R f2 cps' (mn_add_rule acc q)
                end
            end
        end
    end.

  (* Completion rounds. Each round costs one unit of the step limit,
     then its rewrite steps; a round that finds no new rule ends the
     completion with the rules so far and the steps left. The round
     count n is only a bound for Coq: it starts at the step limit, and
     every round uses at least one unit of it. *)
  Fixpoint mn_complete_go (n : nat) (al : word) (fuel : nat)
      (R : list rule) : option (list rule * nat) :=
    match n, fuel with
    | O, _ => None
    | _, O => None
    | Datatypes.S n', Datatypes.S f =>
        match mn_new_rules al R f (mn_critical_pairs R) [] with
        | None => None
        | Some ([], f') => Some (R, f')
        | Some (N, f') => mn_complete_go n' al f' (R ++ N)
        end
    end.

  Definition mn_complete (al : word) (fuel : nat) (R : list rule)
      : option (list rule * nat) :=
    mn_complete_go fuel al fuel R.

  (* ---------------------------------------------------------------- *)
  (* The checker.                                                      *)
  (* ---------------------------------------------------------------- *)

  Definition mn_decreasing (al : word) (p : rule) : bool :=
    match mn_shortlex al (snd p) (fst p) with
    | Lt => true
    | _ => false
    end.

  (* Every critical pair joins: Some true; one does not: Some false;
     the step limit ran out: None. *)
  Fixpoint mn_all_join (R : list rule) (fuel : nat)
      (cps : list (word * word)) : option bool :=
    match cps with
    | [] => Some true
    | (u, v) :: cps' =>
        match mn_nf fuel R u with
        | None => None
        | Some (u', f1) =>
            match mn_nf f1 R v with
            | None => None
            | Some (v', f2) =>
                if mn_word_eqb u' v' then mn_all_join R f2 cps'
                else Some false
            end
        end
    end.

  (* The checker accepts R when every rule decreases in shortlex and
     every overlap of two rules joins. *)
  Definition mn_check (al : word) (fuel : nat) (R : list rule)
      : mn_verdict :=
    if forallb (mn_decreasing al) R then
      match mn_all_join R fuel (mn_critical_pairs R) with
      | Some true => mv_accepted
      | Some false => mv_rejected
      | None => mv_out_of_steps
      end
    else mv_rejected.

  (* ---------------------------------------------------------------- *)
  (* The question.                                                     *)
  (* ---------------------------------------------------------------- *)

  (* In order: a context of more than one variable, or a term with a
     symbol of two or more arguments, is not decided; a context sort
     the theory does not have, or two terms that are not well-sorted
     terms of one sort, are not decided. Otherwise the rules for the
     context are completed and both words normalized, all within the
     one step limit: same normal form, "equal"; different, "not equal"
     when the checker accepts the completed rules, else "did not
     decide". *)
  Definition mn_question (th : theory) (fuel : nat)
      : question_fn V Ty En Sym Fk Att Gen Sk Obj :=
    fun c lhs rhs =>
      if Nat.ltb 1 (List.length c) then
        d_undecided (dr_cannot monoidal_question_msg)
      else
        match mn_word_of (mn_prefix c) lhs, mn_word_of (mn_prefix c) rhs with
        | Some u, Some w =>
            if negb (forallb (fun p => mn_srt_mem (snd p) (kb_tys th)) c) then
              d_undecided (dr_cannot monoidal_undeclared_msg)
            else
              match kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                            Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                            (kb_syms th) c lhs,
                    kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                            Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                            (kb_syms th) c rhs with
              | Some s1, Some s2 =>
                  if mn_srt_eqb s1 s2 then
                    let '(al, R0) := mn_initial th c in
                    match mn_complete al fuel R0 with
                    | None => d_undecided dr_out_of_steps
                    | Some (R, f1) =>
                        match mn_nf f1 R u with
                        | None => d_undecided dr_out_of_steps
                        | Some (u', f2) =>
                            match mn_nf f2 R w with
                            | None => d_undecided dr_out_of_steps
                            | Some (w', f3) =>
                                if mn_word_eqb u' w' then d_equal
                                else
                                  match mn_check al f3 R with
                                  | mv_accepted => d_not_equal
                                  | mv_out_of_steps =>
                                      d_undecided dr_out_of_steps
                                  | mv_rejected =>
                                      d_undecided
                                        (dr_cannot monoidal_unchecked_msg)
                                  end
                            end
                        end
                    end
                  else d_undecided (dr_cannot cong_ill_sorted_question_msg)
              | _, _ => d_undecided (dr_cannot cong_ill_sorted_question_msg)
              end
        | _, _ => d_undecided (dr_cannot monoidal_question_msg)
        end.

  (* ---------------------------------------------------------------- *)
  (* The decider.                                                      *)
  (* ---------------------------------------------------------------- *)

  (* Building refuses a theory that is not well-sorted (CQL:
     KBTheory.validate in Collage.toKB, before any decider), then one
     that is not monoidal (CQL: the MonoidalFreeDP constructor). The
     step limit is passed to every question. *)
  Definition monoidal_decider
      : decider V Ty En Sym Fk Att Gen Sk Obj theory :=
    fun fuel th =>
      if negb (cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                              Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                              En_eq_dec th) then
        built_refused (dr_cannot cong_ill_sorted_theory_msg)
      else if negb (mn_theory_monoidal th) then
        built_refused (dr_cannot monoidal_refusal_msg)
      else
        built_ok (mn_question th fuel).

End MonoidalDecider.

Arguments mn_word_of {V Ty En Sym Fk Att Gen Sk Obj} pre t.
Arguments mn_unary {V Ty En Sym Fk Att Gen Sk Obj} t.
Arguments mn_prefix {V Ty En Sym Fk Att Gen Sk Obj} c.
Arguments mn_eq_monoidal {V Ty En Sym Fk Att Gen Sk Obj} e.
Arguments mn_theory_monoidal {V Ty En Sym Fk Att Gen Sk Obj} th.
Arguments mn_question {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th fuel _ _ _.
Arguments monoidal_decider {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec _ th.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_decide_monoidal.v). Statements only.  *)
(* ------------------------------------------------------------------ *)

(* The monoidal decider's answers are right (base_decide_sound's
   decider_right): "equal" only when the terms are provable equal from
   the theory's equations, "not equal" only when they are not. *)
Definition monoidal_decider_right : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y}),
    decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                  (monoidal_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                                    Att_eq_dec Gen_eq_dec Sk_eq_dec
                                    Obj_eq_dec En_eq_dec).

(* Building refuses exactly the theories that are not well-sorted or
   have an equation in more than one variable or with a symbol of two
   or more arguments, whatever the step limit. *)
Definition monoidal_refuses_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj),
    (exists why,
       monoidal_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                        Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th
       = built_refused why)
    <-> (cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                        Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th = false
         \/ mn_theory_monoidal th = false).

(* A question whose context has more than one entry, or one of whose
   terms uses a typeside symbol of two or more arguments, is answered
   "did not decide", never "equal" or "not equal". *)
Definition monoidal_question_not_monoidal : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    (1 < List.length c \/ mn_unary (En := En) lhs = false
                       \/ mn_unary (En := En) rhs = false) ->
    exists why,
      decide (monoidal_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                               En_eq_dec)
             fuel th c lhs rhs
      = d_undecided why.

(* More steps never change a decided answer: if the decider answers
   "equal" or "not equal" with some step limit, it gives the same
   answer with any larger one. *)
Definition monoidal_fuel_monotone : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (fuel fuel' : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    fuel <= fuel' ->
    answer_decided
      (decide (monoidal_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                                En_eq_dec)
              fuel th c lhs rhs) = true ->
    decide (monoidal_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                             Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                             En_eq_dec)
           fuel' th c lhs rhs
    = decide (monoidal_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                               En_eq_dec)
             fuel th c lhs rhs.

