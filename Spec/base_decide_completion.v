(* Piece base-decide-completion: the fifth equation decider, standard
   (failing) Knuth-Bendix completion with the lexicographic path order
   and inter-reduction of the rules, in the common form of a decider
   (Spec.base_decide), over the theory record kb_theory
   (Spec.base_decide_free).
   Building: refuse a theory that is not well-sorted; choose the
   precedence (the caller's, or a default computed from the theory);
   with no precedence given, refuse unless the default orients every
   equation left to right as written (C9); turn every equation into a
   rule oriented by the order (Spec.base_decide_completion_lpo); process
   those rules again as equations, each normalized by the rules so far
   and added with inter-reduction (C10): collapse (a rule whose left
   side the new rule rewrites goes back to the equations to process)
   and compose (every right side to normal form by the other rules);
   then rounds: the critical pairs of the rules (as
   Spec.base_decide_completion_cp computes them, with the unifier of
   Spec.base_decide_completion_unify) processed the same way; finished
   when a round adds no rule. An equation that cannot be oriented, a
   variable whose sort may be empty, or running out of steps stops the
   building: "did not decide", never an answer.
   A question: both sides normalized by the completed rules. Same
   normal form: "equal". Different: "not equal" only when the shared
   checker (Spec.base_decide_completion_cp.cp_check) accepts the
   completed rules; else "did not decide".
   One step limit bounds the rounds, every equation processed, every
   normal form and the checker.
   Not here: unfailing (ordered) completion, CQL's completion_sort,
   completion_compose, completion_filter_subsumed,
   completion_syntactic_ac as options, the reading of the
   completion_precedence string, the automatic choice of a decider.*)

From Stdlib Require Import List PeanoNat Bool String.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.
From CqlCoq Require Import Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong.
From CqlCoq Require Import Spec.base_decide_sound.
From CqlCoq Require Import Spec.base_decide_completion_unify.
From CqlCoq Require Import Spec.base_decide_completion_lpo.
From CqlCoq Require Import Spec.base_decide_completion_cp.

Set Warnings "-register-all".
Local Open Scope bool_scope.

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
(* Messages (our text; where CQL has a message for the same case, it   *)
(* is named in the comment).                                           *)
(* ------------------------------------------------------------------ *)

(* A precedence given by the caller that leaves out a head of the
   theory's signature. CQL CompletionProver: "Incorrect precedence.
   Symbols in signature but not precedence: " followed by the set. *)
Definition completion_precedence_msg : string :=
  "Incorrect precedence: a symbol of the signature is not in the precedence"%string.

(* No precedence given, and the default precedence does not orient
   some equation of the theory left to right as written (C9). CQL LPOUKB.inferPrec: "There is no LPO precedence that
   can orient all rules in their given left to right order." *)
Definition completion_default_orient_msg : string :=
  "No precedence was given (completion_precedence is absent), and an equation is not oriented left to right as written (left side greater than right side) by the default precedence"%string.

(* An equation neither side of which is greater in the order. CQL with
   completion_unfailing = false: "Unorientable: s = t". *)
Definition completion_unorientable_msg : string :=
  "Unorientable: an equation neither side of which is greater in the lexicographic path order; standard completion stops here (unfailing completion is not built)"%string.

(* An equation that uses a head the precedence does not list. CQL:
   "Anomaly: please report" (LPOUKB.lift), thrown only when the
   comparison reaches that head. *)
Definition completion_unlisted_msg : string :=
  "an equation uses a symbol that is not in the precedence"%string.

(* An equation that uses one function symbol with two numbers of
   arguments. CQL: "Anomaly: please report" (LPOUKB.gt_lpo_lex),
   thrown only when the comparison reaches that symbol. *)
Definition completion_arity_msg : string :=
  "an equation uses one function symbol with two numbers of arguments"%string.

(* An equation whose context has a variable that occurs on neither
   side, of a sort with no closed term (the sort may be empty, so the
   variable cannot be dropped). CQL's min keeps such a variable. *)
Definition completion_empty_sort_msg : string :=
  "an equation has a variable on neither side whose sort may have no closed term"%string.

(* An equation with a variable its context gives no sort. *)
Definition completion_open_msg : string :=
  "an equation uses a variable that its context gives no sort"%string.

(* The caller's variable supply gives one variable twice among the
   positions needed. *)
Definition completion_supply_msg : string :=
  "the variable supply repeats a variable"%string.

(* A completed rule whose left side is a variable, or that has a
   context variable not in its left side. *)
Definition completion_unfit_msg : string :=
  "a completed rule has a variable as left side, or a context variable not in its left side"%string.

(* A question whose context gives a variable a sort the theory does not
   have. *)
Definition completion_undeclared_msg : string :=
  "the context's sort is not a sort of the theory"%string.

(* The checker rejects the completed rules for a reason other than
   running out of steps. *)
Definition completion_unchecked_msg : string :=
  "the completed rules did not pass the check (a rule does not decrease or a critical pair does not join)"%string.

(* The result of a building step: a value, or a stop with a reason. *)
Inductive kc_outcome (A : Type) : Type :=
| ko_ok (x : A)
| ko_stop (why : decide_reason).

Arguments ko_ok {A} x.
Arguments ko_stop {A} why.

Section CompletionDecider.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation ctx := (dp_ctx V Ty En).
  Local Abbreviation theory := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation sym_entry := (hd * (list srt * srt))%type.
  Local Abbreviation rule := (Spec.base_decide_completion_cp.cp_rule
                                V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation prec := (Spec.base_decide_completion_lpo.lpo_prec
                                Ty Sym Fk Att Gen Sk Obj).

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation teqb :=
    (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec).
  Local Abbreviation heqb :=
    (Spec.base_decide_completion_lpo.lpo_head_eqb Ty_eq_dec Sym_eq_dec
       Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation seqb := (srt_eqb Ty_eq_dec En_eq_dec).
  Local Abbreviation gt_of :=
    (Spec.base_decide_completion_lpo.lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation nf :=
    (Spec.base_decide_completion_cp.cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  (* ---------------------------------------------------------------- *)
  (* Small tests on lists.                                             *)
  (* ---------------------------------------------------------------- *)

  Definition kc_vmem (x : V) (l : list V) : bool :=
    existsb (fun y => if V_eq_dec x y then true else false) l.

  Definition kc_srt_mem (s : srt) (l : list srt) : bool :=
    existsb (seqb s) l.

  (* No variable twice in the list. *)
  Fixpoint kc_distinct (l : list V) : bool :=
    match l with
    | [] => true
    | x :: l' => negb (kc_vmem x l') && kc_distinct l'
    end.

  (* The first position of x in l. *)
  Fixpoint kc_index (x : V) (l : list V) : option nat :=
    match l with
    | [] => None
    | y :: l' =>
        if V_eq_dec x y then Some 0
        else match kc_index x l' with
             | Some i => Some (S i)
             | None => None
             end
    end.

  (* The first table entry of a head (as kb_sort reads the table). *)
  Fixpoint kc_lookup (h : hd) (l : list sym_entry)
      : option (list srt * srt) :=
    match l with
    | [] => None
    | (h', e) :: l' => if heqb h h' then Some e else kc_lookup h l'
    end.

  (* Same context, entry by entry. *)
  Fixpoint kc_ctx_eqb (c d : ctx) : bool :=
    match c, d with
    | [], [] => true
    | (x, s) :: c', (y, r) :: d' =>
        (if V_eq_dec x y then true else false) && seqb s r && kc_ctx_eqb c' d'
    | _, _ => false
    end.

  (* ---------------------------------------------------------------- *)
  (* Sorts with a closed term (CQL LPOUKB.groundInhabited).            *)
  (* ---------------------------------------------------------------- *)

  (* One pass: add the result sort of every head whose first table
     entry has all its argument sorts already found. *)
  Definition kc_inhabited_step (syms : list sym_entry) (acc : list srt)
      : list srt :=
    fold_left
      (fun acc e =>
         match kc_lookup (fst e) syms with
         | Some (ss, r) =>
             if forallb (fun s => kc_srt_mem s acc) ss
                && negb (kc_srt_mem r acc)
             then acc ++ [r] else acc
         | None => acc
         end)
      syms acc.

  Fixpoint kc_inhabited_iter (n : nat) (syms : list sym_entry)
      (acc : list srt) : list srt :=
    match n with
    | O => acc
    | S n' => kc_inhabited_iter n' syms (kc_inhabited_step syms acc)
    end.

  (* The sorts that have a closed term (a term with no variables). One
     pass per table entry, plus one, is enough: each pass that changes
     anything adds the result sort of an entry. *)
  Definition kc_inhabited (syms : list sym_entry) : list srt :=
    kc_inhabited_iter (S (List.length syms)) syms [].

  (* ---------------------------------------------------------------- *)
  (* The precedence.                                                   *)
  (* ---------------------------------------------------------------- *)

  (* The rank of an arity in the default precedence, smallest first:
     0 < 2 < 1 < 3 < 4 <... (CQL LPOUKB.toPrec's comment:
     "arity-0 < arity-2 < arity-1 < arity-3 < arity-4"). The arity
     rank as default: C8. *)
  Definition kc_rank (n : nat) : nat :=
    match n with
    | 1 => 2
    | 2 => 1
    | _ => n
    end.

  (* Insert a head with its arity after every entry of no greater
     rank. *)
  Fixpoint kc_insert (e : hd * nat) (l : list (hd * nat)) : list (hd * nat) :=
    match l with
    | [] => [e]
    | e' :: l' =>
        if Nat.ltb (kc_rank (snd e)) (kc_rank (snd e')) then e :: l
        else e' :: kc_insert e l'
    end.

  (* The default precedence: every head of the table, once, with its
     first entry's number of arguments, ordered by rank, and within one
     rank by first place in the table; a later position is greater. *)
  Definition kc_default_prec (th : theory) : prec :=
    map fst
      (fold_left
         (fun acc e =>
            if existsb (fun q => heqb (fst e) (fst q)) acc then acc
            else kc_insert (fst e, List.length (fst (snd e))) acc)
         (kb_syms th) []).

  (* The precedence used: the caller's, when it lists every head of
     the table; the default when the caller gives none. None: the
     caller's leaves out a head. *)
  Definition kc_prec_choice (th : theory) (op : option prec)
      : option prec :=
    match op with
    | None => Some (kc_default_prec th)
    | Some p =>
        match Spec.base_decide_completion_lpo.lpo_first_unlisted
                Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec p (map fst (kb_syms th)) with
        | Some _ => None
        | None => Some p
        end
    end.

  (* Every equation (c, l, r) of the theory is oriented left to right
     as written by the precedence p: l greater than r in the order. *)
  Definition kc_orients_as_written (p : prec) (th : theory) : bool :=
    forallb (fun e => let '(_, l, r) := e in gt_of p l r) (kb_eqs th).

  (* C9: with no precedence given, building goes on
     only when the default precedence orients every equation left to
     right as written. *)
  Definition kc_default_orients (th : theory) : bool :=
    kc_orients_as_written (kc_default_prec th) th.

  (* ---------------------------------------------------------------- *)
  (* From an equation to a rule.                                       *)
  (* ---------------------------------------------------------------- *)

  (* Keep the first entry of each variable of a context. *)
  Fixpoint kc_dedup (c : ctx) : ctx :=
    match c with
    | [] => []
    | (x, s) :: c' =>
        (x, s) :: filter (fun e => if V_eq_dec (fst e) x then false else true)
                         (kc_dedup c')
    end.

  (* The context of an equation a = b, trimmed (CQL LPOUKB.min): the
     first entry of each variable, then the variables on neither side
     dropped. A dropped variable must have a sort with a closed term;
     otherwise stop. A variable of a or b that the context gives no
     sort: stop. *)
  Definition kc_trim (inh : list srt) (c : ctx) (a b : tm) : kc_outcome ctx :=
    let c' := kc_dedup c in
    let occ := Spec.base_decide_completion_unify.un_vars a
               ++ Spec.base_decide_completion_unify.un_vars b in
    if negb (forallb (fun x => kc_vmem x (map fst c')) occ) then
      ko_stop (dr_cannot completion_open_msg)
    else if existsb (fun e => negb (kc_vmem (fst e) occ)
                              && negb (kc_srt_mem (snd e) inh)) c' then
      ko_stop (dr_cannot completion_empty_sort_msg)
    else ko_ok (filter (fun e => kc_vmem (fst e) occ) c').

  (* Orient a = b (a and b different) by the order: (a, b) when a is
     greater, (b, a) when b is, else stop (CQL with
     completion_unfailing = false: "Unorientable"). The comparison is
     Spec.base_decide_completion_lpo.lpo_compare, which first refuses
     a head not in the precedence or a symbol with two numbers of
     arguments anywhere in a or b. *)
  Definition kc_orient (p : prec) (a b : tm) : kc_outcome (tm * tm) :=
    match Spec.base_decide_completion_lpo.lpo_compare V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
            p a b with
    | Spec.base_decide_completion_lpo.la_unlisted _ =>
        ko_stop (dr_cannot completion_unlisted_msg)
    | Spec.base_decide_completion_lpo.la_arity_clash _ =>
        ko_stop (dr_cannot completion_arity_msg)
    | Spec.base_decide_completion_lpo.la_gt true => ko_ok (a, b)
    | Spec.base_decide_completion_lpo.la_gt false =>
        if gt_of p b a then ko_ok (b, a)
        else ko_stop (dr_cannot completion_unorientable_msg)
    end.

  (* The renaming of a context's variables to vs i, vs (i+1),... in
     order, and the renamed context. *)
  Fixpoint kc_canon_go (vs : nat -> V) (i : nat) (c : ctx)
      : Spec.base_decide_completion_unify.un_bindings V Ty Sym Fk Att Gen
          Sk Obj * ctx :=
    match c with
    | [] => ([], [])
    | (x, s) :: c' =>
        let '(b, c'') := kc_canon_go vs (S i) c' in
        ((x, t_var (vs i)) :: b, (vs i, s) :: c'')
    end.

  (* A rule with its variables renamed to vs 0, vs 1,... (CQL renames
     rules with fresh variables from the iterator VarIt). The supply
     must give as many different variables as the context has. *)
  Definition kc_canon (vs : nat -> V) (c : ctx) (l r : tm)
      : kc_outcome rule :=
    if negb (kc_distinct (map vs (seq 0 (List.length c)))) then
      ko_stop (dr_cannot completion_supply_msg)
    else
      let '(b, c') := kc_canon_go vs 0 c in
      ko_ok (c', Spec.base_decide_completion_unify.un_apply V_eq_dec b l,
                 Spec.base_decide_completion_unify.un_apply V_eq_dec b r).

  (* An equation, sides already normalized, to a rule: nothing when the
     two sides are the same term; else trim the context, orient, and
     rename. *)
  Definition kc_prepare (inh : list srt) (p : prec) (vs : nat -> V)
      (c : ctx) (a b : tm) : kc_outcome (option rule) :=
    if teqb a b then ko_ok None
    else
      match kc_trim inh c a b with
      | ko_stop why => ko_stop why
      | ko_ok c' =>
          match kc_orient p a b with
          | ko_stop why => ko_stop why
          | ko_ok (l, r) =>
              match kc_canon vs c' l r with
              | ko_stop why => ko_stop why
              | ko_ok q => ko_ok (Some q)
              end
          end
      end.

  (* Add a rule unless the same rule (context, left side, right side)
     is already there. *)
  Definition kc_add (acc : list rule) (q : rule) : list rule :=
    let '(c, l, r) := q in
    if existsb (fun q' => let '(c', l', r') := q' in
                          kc_ctx_eqb c c' && teqb l l' && teqb r r') acc
    then acc else acc ++ [q].

  (* Normalize both sides of each equation by R, then make it a rule;
     the new rules gathered in acc. Each rewrite step costs one unit of
     the step limit. *)
  Fixpoint kc_process (inh : list srt) (p : prec) (vs : nat -> V)
      (R : list rule) (fuel : nat) (eqs : list (ctx * tm * tm))
      (acc : list rule) : kc_outcome (list rule * nat) :=
    match eqs with
    | [] => ko_ok (acc, fuel)
    | (c, a, b) :: eqs' =>
        match nf fuel R a with
        | None => ko_stop dr_out_of_steps
        | Some (a', f1) =>
            match nf f1 R b with
            | None => ko_stop dr_out_of_steps
            | Some (b', f2) =>
                match kc_prepare inh p vs c a' b' with
                | ko_stop why => ko_stop why
                | ko_ok None => kc_process inh p vs R f2 eqs' acc
                | ko_ok (Some q) => kc_process inh p vs R f2 eqs' (kc_add acc q)
                end
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* Critical pairs with their contexts.                               *)
  (* ---------------------------------------------------------------- *)

  (* The renaming used for critical pairs of rules whose variables are
     among vs 0.. vs (n-1): it swaps vs i with vs (n+i) for i < n and
     leaves every other variable as it is. *)
  Definition kc_swap (vs : nat -> V) (n : nat) (x : V) : V :=
    match kc_index x (map vs (seq 0 n)) with
    | Some i => vs (n + i)
    | None =>
        match kc_index x (map vs (seq n n)) with
        | Some i => vs i
        | None => x
        end
    end.

  (* The largest context of a rule set. *)
  Definition kc_width (R : list rule) : nat :=
    fold_left (fun m q => Nat.max m (List.length (fst (fst q)))) R 0.

  (* The renaming for a rule set. *)
  Definition kc_ren (vs : nat -> V) (R : list rule) : V -> V :=
    kc_swap vs (kc_width R).

  (* Spec.base_decide_completion_cp.cp_overlaps_at, the same pairs in
     the same order, each with a context: the context c of the two
     rules with every variable the unifier binds removed. *)
  Fixpoint kc_overlaps_at (c : ctx) (r1 l2 r2 : tm)
      (ss : list (tm * (tm -> tm))) : option (list (ctx * tm * tm)) :=
    match ss with
    | [] => Some []
    | (s, k) :: ss' =>
        match Spec.base_decide_completion_unify.unify V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec s l2 with
        | Spec.base_decide_completion_unify.ur_mgu b =>
            match kc_overlaps_at c r1 l2 r2 ss' with
            | Some ps =>
                Some ((filter (fun e =>
                                 match Spec.base_decide_completion_unify.un_lookup
                                         V_eq_dec (fst e) b with
                                 | None => true
                                 | Some _ => false
                                 end) c,
                       Spec.base_decide_completion_unify.un_apply V_eq_dec b r1,
                       Spec.base_decide_completion_unify.un_apply V_eq_dec b (k r2))
                      :: ps)
            | None => None
            end
        | Spec.base_decide_completion_unify.ur_none =>
            kc_overlaps_at c r1 l2 r2 ss'
        | Spec.base_decide_completion_unify.ur_out_of_steps => None
        end
    end.

  (* Spec.base_decide_completion_cp.cp_overlaps with contexts: the
     context of the outer rule p followed by the renamed context of the
     inner rule q. *)
  Definition kc_overlaps (ren : V -> V) (p q : rule)
      : option (list (ctx * tm * tm)) :=
    let '(c1, l1, r1) := p in
    let '(c2, l2, r2) := q in
    kc_overlaps_at (c1 ++ map (fun e => (ren (fst e), snd e)) c2) r1
      (Spec.base_decide_completion_cp.cp_rename ren l2)
      (Spec.base_decide_completion_cp.cp_rename ren r2)
      (Spec.base_decide_completion_cp.cp_subterms l1).

  Fixpoint kc_collect (xs : list (option (list (ctx * tm * tm))))
      : option (list (ctx * tm * tm)) :=
    match xs with
    | [] => Some []
    | None :: _ => None
    | Some ps :: xs' =>
        match kc_collect xs' with
        | Some qs => Some (ps ++ qs)
        | None => None
        end
    end.

  (* Spec.base_decide_completion_cp.cp_critical_pairs with contexts:
     every ordered pair of rules, a rule with itself included. *)
  Definition kc_critical_pairs (ren : V -> V) (R : list rule)
      : option (list (ctx * tm * tm)) :=
    kc_collect (flat_map (fun p => map (fun q => kc_overlaps ren p q) R) R).

  (* ---------------------------------------------------------------- *)
  (* Inter-reduction (C10).                                           *)
  (* ---------------------------------------------------------------- *)

  (* The rule q rewrites somewhere in t: one step of q alone applies. *)
  Definition kc_reduces (q : rule) (t : tm) : bool :=
    match Spec.base_decide_completion_cp.cp_rewrite1 V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
            [q] t with
    | Some _ => true
    | None => false
    end.

  (* Compose (C10 (b)): the right side of every rule, in list order,
     rewritten to normal form by the other rules (those already
     composed, pre, and those still to come, post). Each rewrite step
     costs one unit of the step limit. *)
  Fixpoint kc_compose (fuel : nat) (pre post : list rule)
      : kc_outcome (list rule * nat) :=
    match post with
    | [] => ko_ok (pre, fuel)
    | (c, l, r) :: post' =>
        match nf fuel (pre ++ post') r with
        | None => ko_stop dr_out_of_steps
        | Some (r', f) => kc_compose f (pre ++ [(c, l, r')]) post'
        end
    end.

  (* Add the new rule q to R (C10): collapse (a), every rule of R whose
     left side q rewrites is taken out and returned as an equation to
     process again (in the order of R); then q is added at the end;
     then compose (b) on every rule of the new set, q included (as
     CQL's compose, each right side by the set without that rule).
     Result: the new rules, the equations taken out, the steps left. *)
  Definition kc_insert_rule (fuel : nat) (R : list rule) (q : rule)
      : kc_outcome (list rule * list (ctx * tm * tm) * nat) :=
    let back := filter (fun q' => let '(_, l', _) := q' in kc_reduces q l') R in
    let keep := filter (fun q' => let '(_, l', _) := q' in
                                  negb (kc_reduces q l')) R in
    match kc_compose fuel [] (kc_add keep q) with
    | ko_stop why => ko_stop why
    | ko_ok (R', f) => ko_ok (R', back, f)
    end.

  (* Process the equations still to process, E, in order, against the
     rules R: each equation taken costs one unit of the step limit; its
     sides are normalized by the current R; when they differ it is made
     a rule (kc_prepare) and added by kc_insert_rule, and the equations
     collapse takes out go to the front of E (as CQL's collapseBy,
     addFront). Ends when E is empty, with
     the rules, the number of rules added, and the steps left. The
     count n is only a bound for Coq: started above the step limit,
     and every equation taken uses one unit of both. *)
  Fixpoint kc_saturate (inh : list srt) (p : prec) (vs : nat -> V)
      (n fuel : nat) (R : list rule) (E : list (ctx * tm * tm))
      (added : nat) : kc_outcome (list rule * nat * nat) :=
    match n with
    | O => ko_stop dr_out_of_steps
    | S n' =>
        match E with
        | [] => ko_ok (R, added, fuel)
        | (c, a, b) :: E' =>
            match fuel with
            | O => ko_stop dr_out_of_steps
            | S f0 =>
                match nf f0 R a with
                | None => ko_stop dr_out_of_steps
                | Some (a', f1) =>
                    match nf f1 R b with
                    | None => ko_stop dr_out_of_steps
                    | Some (b', f2) =>
                        match kc_prepare inh p vs c a' b' with
                        | ko_stop why => ko_stop why
                        | ko_ok None => kc_saturate inh p vs n' f2 R E' added
                        | ko_ok (Some q) =>
                            match kc_insert_rule f2 R q with
                            | ko_stop why => ko_stop why
                            | ko_ok (R', back, f3) =>
                                kc_saturate inh p vs n' f3 R' (back ++ E')
                                  (S added)
                            end
                        end
                    end
                end
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* Completion.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* Completion rounds. Each round costs one unit of the step limit,
     then its own steps. A round checks that the supply gives
     2 * (width of R) different variables, takes the critical pairs of
     R, and processes them with kc_saturate (normalize, orient, add with
     collapse and compose); a round that adds no rule (so R is
     unchanged and every critical pair of R joins) ends the completion
     with the rules and the steps left. The round count n is only a
     bound for Coq: it starts at the step limit, and every round uses
     at least one unit of it. *)
  Fixpoint kc_complete_go (inh : list srt) (p : prec) (vs : nat -> V)
      (n fuel : nat) (R : list rule) : kc_outcome (list rule * nat) :=
    match n, fuel with
    | O, _ => ko_stop dr_out_of_steps
    | _, O => ko_stop dr_out_of_steps
    | S n', S f =>
        let w := kc_width R in
        if negb (kc_distinct (map vs (seq 0 (w + w)))) then
          ko_stop (dr_cannot completion_supply_msg)
        else
          match kc_critical_pairs (kc_swap vs w) R with
          | None => ko_stop dr_out_of_steps
          | Some cps =>
              match kc_saturate inh p vs (S f) f R cps 0 with
              | ko_stop why => ko_stop why
              | ko_ok (R', O, f') => ko_ok (R', f')
              | ko_ok (R', S _, f') => kc_complete_go inh p vs n' f' R'
              end
          end
    end.

  Definition kc_complete (inh : list srt) (p : prec) (vs : nat -> V)
      (fuel : nat) (R : list rule) : kc_outcome (list rule * nat) :=
    kc_complete_go inh p vs fuel fuel R.

  (* The rules of the theory's equations, each oriented as given
     (kc_process with no rules: C1); then those rules, as equations, processed in order with
     inter-reduction (kc_saturate from no rules, C10); then completion
     rounds. *)
  Definition kc_build (th : theory) (p : prec) (vs : nat -> V) (fuel : nat)
      : kc_outcome (list rule * nat) :=
    let inh := kc_inhabited (kb_syms th) in
    match kc_process inh p vs [] fuel (kb_eqs th) [] with
    | ko_stop why => ko_stop why
    | ko_ok (R0, f0) =>
        match kc_saturate inh p vs (S f0) f0 [] R0 0 with
        | ko_stop why => ko_stop why
        | ko_ok (R1, _, f1) => kc_complete inh p vs f1 R1
        end
    end.

  (* Every rule's left side is not a variable and holds every variable
     of its context (the computable form of
     Spec.base_decide_completion_cp.cp_rules_fit_contexts). *)
  Definition kc_fits (R : list rule) : bool :=
    forallb (fun q => let '(c, l, _) := q in
                      negb (Spec.base_term.term_is_var l)
                      && forallb (fun e => kc_vmem (fst e)
                                     (Spec.base_decide_completion_unify.un_vars l))
                                 c)
            R.

  (* ---------------------------------------------------------------- *)
  (* The question.                                                     *)
  (* ---------------------------------------------------------------- *)

  (* In order: a context sort the theory does not have, or two terms
     that are not well-sorted terms of one sort, are not decided.
     Otherwise both sides are normalized by the completed rules R
     within the step limit: same normal form, "equal"; different, "not
     equal" when the checker accepts R (with the order of the
     precedence and the renaming of R), else "did not decide". *)
  Definition kc_question (th : theory) (p : prec) (vs : nat -> V)
      (R : list rule) (fuel : nat)
      : question_fn V Ty En Sym Fk Att Gen Sk Obj :=
    fun c lhs rhs =>
      if negb (forallb (fun e => kc_srt_mem (snd e) (kb_tys th)) c) then
        d_undecided (dr_cannot completion_undeclared_msg)
      else
        match kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                      (kb_syms th) c lhs,
              kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                      (kb_syms th) c rhs with
        | Some s1, Some s2 =>
            if seqb s1 s2 then
              match nf fuel R lhs with
              | None => d_undecided dr_out_of_steps
              | Some (u, f1) =>
                  match nf f1 R rhs with
                  | None => d_undecided dr_out_of_steps
                  | Some (w, f2) =>
                      if teqb u w then d_equal
                      else
                        match Spec.base_decide_completion_cp.cp_check
                                V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                                (gt_of p) (kc_ren vs R) f2 R with
                        | Spec.base_decide_completion_cp.cv_accepted =>
                            d_not_equal
                        | Spec.base_decide_completion_cp.cv_out_of_steps =>
                            d_undecided dr_out_of_steps
                        | Spec.base_decide_completion_cp.cv_rejected =>
                            d_undecided (dr_cannot completion_unchecked_msg)
                        end
                  end
              end
            else d_undecided (dr_cannot cong_ill_sorted_question_msg)
        | _, _ => d_undecided (dr_cannot cong_ill_sorted_question_msg)
        end.

  (* ---------------------------------------------------------------- *)
  (* The decider.                                                      *)
  (* ---------------------------------------------------------------- *)

  (* The caller's inputs besides the step limit and the theory:
     vs, a supply of variables (CQL VarIt.it()); op, the precedence
     (CQL completion_precedence, already read into heads), None when
     not given. Both are parameters outside kb_theory (C7). Building refuses a theory that is not well-sorted,
     then a precedence that leaves out a head of the table (CQL
     CompletionProver), then, when no precedence is given, a theory
     with an equation the default precedence does not orient left to
     right as written (C9; CQL LPOUKB.inferPrec),
     then whatever completion stops with, then completed rules that do
     not fit their contexts. The steps left after completion are
     passed to every question. *)
  Definition completion_decider (vs : nat -> V) (op : option prec)
      : decider V Ty En Sym Fk Att Gen Sk Obj theory :=
    fun fuel th =>
      if negb (cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                              Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                              En_eq_dec th) then
        built_refused (dr_cannot cong_ill_sorted_theory_msg)
      else
        match kc_prec_choice th op with
        | None => built_refused (dr_cannot completion_precedence_msg)
        | Some p =>
            if match op with
               | None => negb (kc_orients_as_written p th)
               | Some _ => false
               end
            then built_refused (dr_cannot completion_default_orient_msg)
            else
              match kc_build th p vs fuel with
              | ko_stop why => built_refused why
              | ko_ok (R, f) =>
                  if kc_fits R then built_ok (kc_question th p vs R f)
                  else built_refused (dr_cannot completion_unfit_msg)
              end
        end.

End CompletionDecider.

Arguments kc_vmem {V} V_eq_dec x l.
Arguments kc_srt_mem {Ty En} Ty_eq_dec En_eq_dec s l.
Arguments kc_distinct {V} V_eq_dec l.
Arguments kc_index {V} V_eq_dec x l.
Arguments kc_lookup {Ty En Sym Fk Att Gen Sk Obj}
  Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
  Obj_eq_dec h l.
Arguments kc_ctx_eqb {V Ty En} V_eq_dec Ty_eq_dec En_eq_dec c d.
Arguments kc_inhabited_step {Ty En Sym Fk Att Gen Sk Obj}
  Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
  Obj_eq_dec En_eq_dec syms acc.
Arguments kc_inhabited_iter {Ty En Sym Fk Att Gen Sk Obj}
  Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
  Obj_eq_dec En_eq_dec n syms acc.
Arguments kc_inhabited {Ty En Sym Fk Att Gen Sk Obj}
  Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
  Obj_eq_dec En_eq_dec syms.
Arguments kc_insert {Ty Sym Fk Att Gen Sk Obj} e l.
Arguments kc_default_prec {V Ty En Sym Fk Att Gen Sk Obj}
  Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
  Obj_eq_dec th.
Arguments kc_prec_choice {V Ty En Sym Fk Att Gen Sk Obj}
  Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
  Obj_eq_dec th op.
Arguments kc_orients_as_written {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec p th.
Arguments kc_default_orients {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec th.
Arguments kc_dedup {V Ty En} V_eq_dec c.
Arguments kc_trim {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec En_eq_dec inh c a b.
Arguments kc_orient {V Ty Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec p a b.
Arguments kc_canon_go {V Ty En Sym Fk Att Gen Sk Obj} vs i c.
Arguments kc_canon {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec vs c l r.
Arguments kc_prepare {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec inh p vs c a b.
Arguments kc_add {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec acc q.
Arguments kc_process {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec inh p vs R fuel eqs acc.
Arguments kc_swap {V} V_eq_dec vs n x.
Arguments kc_width {V Ty En Sym Fk Att Gen Sk Obj} R.
Arguments kc_ren {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec vs R _.
Arguments kc_overlaps_at {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec c r1 l2 r2 ss.
Arguments kc_overlaps {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec ren p q.
Arguments kc_collect {V Ty En Sym Fk Att Gen Sk Obj} xs.
Arguments kc_critical_pairs {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec ren R.
Arguments kc_reduces {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec q t.
Arguments kc_compose {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec fuel pre post.
Arguments kc_insert_rule {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec fuel R q.
Arguments kc_saturate {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec inh p vs n fuel R E added.
Arguments kc_complete_go {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec inh p vs n fuel R.
Arguments kc_complete {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec inh p vs fuel R.
Arguments kc_build {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th p vs fuel.
Arguments kc_fits {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec R.
Arguments kc_question {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th p vs R fuel _ _ _.
Arguments completion_decider {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec vs op _ th.

(* ------------------------------------------------------------------ *)
(* Propositions (proved elsewhere).                                    *)
(* ------------------------------------------------------------------ *)

(* Whatever the variable supply and the precedence, the decider's
   answers are right (Spec.base_decide_sound.decider_right): "equal"
   only for provably equal terms, "not equal" only for terms that are
   not provably equal. *)
Definition completion_decider_right : Prop :=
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
         (vs : nat -> V)
         (op : option (Spec.base_decide_completion_lpo.lpo_prec
                         Ty Sym Fk Att Gen Sk Obj)),
    Spec.base_decide_sound.decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (completion_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec vs op).

(* A theory that is not well-sorted is refused, with the message of
   Spec.base_decide_cong, whatever the step limit. *)
Definition completion_refuses_ill_sorted : Prop :=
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
         (vs : nat -> V)
         (op : option (Spec.base_decide_completion_lpo.lpo_prec
                         Ty Sym Fk Att Gen Sk Obj))
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj),
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                   Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th = false ->
    completion_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec vs op fuel th
    = built_refused (dr_cannot cong_ill_sorted_theory_msg).

(* A well-sorted theory with a given precedence that leaves out a head
   of the theory's table is refused with completion_precedence_msg,
   whatever the step limit. *)
Definition completion_refuses_precedence : Prop :=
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
         (vs : nat -> V)
         (p : Spec.base_decide_completion_lpo.lpo_prec
                Ty Sym Fk Att Gen Sk Obj)
         (h : head Ty Sym Fk Att Gen Sk Obj)
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj),
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                   Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    Spec.base_decide_completion_lpo.lpo_first_unlisted Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      p (map fst (kb_syms th)) = Some h ->
    completion_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec vs (Some p) fuel th
    = built_refused (dr_cannot completion_precedence_msg).

(* C9: a well-sorted theory, with no precedence
   given, that has an equation (c, l, r) whose left side is not greater
   than its right side under the default precedence is refused with
   completion_default_orient_msg, whatever the step limit. *)
Definition completion_refuses_default_unoriented : Prop :=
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
         (vs : nat -> V)
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (l r : term V Ty Sym Fk Att Gen Sk Obj),
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                   Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    In (c, l, r) (kb_eqs th) ->
    Spec.base_decide_completion_lpo.lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (kc_default_prec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen_eq_dec Sk_eq_dec Obj_eq_dec th) l r = false ->
    completion_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec vs None fuel th
    = built_refused (dr_cannot completion_default_orient_msg).

(* C9, the other side: when the default precedence orients every
   equation of the theory left to right as written, giving no
   precedence is the same as giving the default precedence. *)
Definition completion_default_as_given : Prop :=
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
         (vs : nat -> V)
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj),
    (forall (c : dp_ctx V Ty En) (l r : term V Ty Sym Fk Att Gen Sk Obj),
        In (c, l, r) (kb_eqs th) ->
        Spec.base_decide_completion_lpo.lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          (kc_default_prec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
             Gen_eq_dec Sk_eq_dec Obj_eq_dec th) l r = true) ->
    completion_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec vs None fuel th
    = completion_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec vs
        (Some (kc_default_prec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec th)) fuel th.

(* The default precedence lists every head of the theory's table. *)
Definition completion_default_prec_lists_all : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj),
    Spec.base_decide_completion_lpo.lpo_first_unlisted Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (kc_default_prec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen_eq_dec Sk_eq_dec Obj_eq_dec th)
      (map fst (kb_syms th)) = None.

(* Standard completion fails on an equation of the theory that the
   order cannot orient: when the two sides differ and neither is
   greater in the precedence used, building is refused (for some
   reason: this equation's, or an earlier stop), never built. *)
Definition completion_unorientable_refused : Prop :=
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
         (vs : nat -> V)
         (op : option (Spec.base_decide_completion_lpo.lpo_prec
                         Ty Sym Fk Att Gen Sk Obj))
         (p : Spec.base_decide_completion_lpo.lpo_prec
                Ty Sym Fk Att Gen Sk Obj)
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (l r : term V Ty Sym Fk Att Gen Sk Obj),
    kc_prec_choice Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec th op = Some p ->
    In (c, l, r) (kb_eqs th) ->
    l <> r ->
    Spec.base_decide_completion_lpo.lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec p l r = false ->
    Spec.base_decide_completion_lpo.lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec p r l = false ->
    exists why,
      completion_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec vs op fuel th
      = built_refused why.

(* More steps never change an answer that was decided. *)
Definition completion_fuel_monotone : Prop :=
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
         (vs : nat -> V)
         (op : option (Spec.base_decide_completion_lpo.lpo_prec
                         Ty Sym Fk Att Gen Sk Obj))
         (fuel fuel' : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    fuel <= fuel' ->
    answer_decided
      (decide (completion_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                 Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec vs op)
              fuel th c lhs rhs) = true ->
    decide (completion_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec vs op)
           fuel' th c lhs rhs
    = decide (completion_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec vs op)
             fuel th c lhs rhs.

(* What completion keeps, for the shared lemmas of
   Spec.base_decide_completion_cp: when building a well-sorted theory
   ends with rules R, every rule is provable in its context
   (cp_rules_provable), every rule fits its context
   (cp_rules_fit_contexts), the two sides of every equation of the
   theory are convertible by R (cp_eqs_convertible), and the renaming
   the question hands to cp_check renames R apart
   (cp_renaming_apart). *)
Definition completion_rules_invariants : Prop :=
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
         (vs : nat -> V)
         (p : Spec.base_decide_completion_lpo.lpo_prec
                Ty Sym Fk Att Gen Sk Obj)
         (fuel f : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (R : list (Spec.base_decide_completion_cp.cp_rule
                      V Ty En Sym Fk Att Gen Sk Obj)),
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                   Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    kc_build V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec th p vs fuel = ko_ok (R, f) ->
    Spec.base_decide_completion_cp.cp_rules_provable V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec th R
    /\ Spec.base_decide_completion_cp.cp_rules_fit_contexts R
    /\ Spec.base_decide_completion_cp.cp_eqs_convertible th R
    /\ Spec.base_decide_completion_cp.cp_renaming_apart
         (kc_ren V_eq_dec vs R) R.
