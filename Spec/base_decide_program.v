(* Piece base-decide-program: the fourth equation decider, for theories
   whose equations read as a functional program: size-reducing rewrite
   rules, left-linear, whose critical pairs have two identical sides
   (ProgramProver.java, with CqlProver.reorient),
   in the common form of a decider (Spec.base_decide), over the theory
   record kb_theory (Spec.base_decide_free).
   Building: the theory must be well-sorted; each equation is oriented
   with its larger side (by term_size, CQL's CqlProver.size) on the
   left, equal sizes refused; each oriented rule must have every variable
   at most as often on the right as on the left (occurrences counted),
   a linear left side, and every variable of its context in its left
   side; every critical pair of the rules must have two identical sides.
   Anything else is refused, with a named message.
   Asking: both terms are rewritten to normal form within the one step
   limit (Spec.base_decide_completion_cp.cp_nf); the same normal form is
   "equal", different normal forms are "not equal", running out of
   steps is "did not decide".
   Rules, matching, rewriting, normal forms, critical pairs and the
   facts about them are those of Spec.base_decide_completion_cp; this
   file adds the orientation, the size and variable-count tests, the
   left-linearity and context tests, the identity test on critical
   pairs, the renaming used for critical pairs, and the decider.
   Not here: the automatic choice of a decider (base-decide-auto, which
   does not try this one), the simplifier, the
   triviality check, the KBtoDP wrapper, and CQL's three unsafe options.
   Sources: CQL CqlProver.java, ProgramProver.java, KBExp.java,
   KBUnifier.java, LPOUKB.java, ProgramProverTest.java; the specs
   base_term, base_decide, base_decide_free, base_decide_sound,
   base_decide_monoidal and base_decide_completion_cp.*)

From Stdlib Require Import List PeanoNat Bool String.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.
From CqlCoq Require Import Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong.
From CqlCoq Require Import Spec.base_decide_sound.
From CqlCoq Require Import Spec.base_decide_completion_unify.
From CqlCoq Require Import Spec.base_decide_completion_cp.


(* ------------------------------------------------------------------ *)
(* Messages (ours, not CQL's text).                                    *)
(* ------------------------------------------------------------------ *)

(* An equation whose two sides have the same size (CQL reorient:
   "Cannot orient <eq> in a size reducing manner."). *)
Definition program_orient_msg : string :=
  "Cannot orient an equation in a size reducing manner: its two sides have the same size"%string.

(* An oriented equation with a variable that occurs more often on its
   smaller side than on its larger side (P1; CQL's numOccs means this
   test and checks nothing). *)
Definition program_vars_msg : string :=
  "Cannot orient an equation in a size reducing manner: a variable occurs more often on the smaller side than on the larger side"%string.

(* An oriented equation whose larger side has a variable twice (CQL
   isProgram: "Not left linear (cotains duplicated variable on lhs)"). *)
Definition program_linear_msg : string :=
  "Not left linear: a variable occurs twice in the larger side of an equation"%string.

(* An oriented equation whose context has a variable that does not
   occur in its larger side. The program decider refuses such a theory
   at build; CQL has no such test. *)
Definition program_context_msg : string :=
  "an equation's context has a variable that does not occur in the larger side of the equation"%string.

(* Two oriented equations overlap with a critical pair whose two sides
   differ (CQL isProgram: "Is not a program: equation... overlaps
   with..."). *)
Definition program_overlap_msg : string :=
  "Is not a program: two equations overlap and the critical pair has two different sides"%string.

(* A question whose context gives a variable a sort the theory does not
   have. *)
Definition program_undeclared_msg : string :=
  "the context's sort is not a sort of the theory"%string.

(* ------------------------------------------------------------------ *)
(* A renaming for variables of type string.                            *)
(* ------------------------------------------------------------------ *)

(* n underscores. *)
Fixpoint pg_underscores (n : nat) : string :=
  match n with
  | O => EmptyString
  | S m => String.append "_"%string (pg_underscores m)
  end.

(* The fresh name of x, avoiding the names in avoid: x after more
   underscores than the longest name in avoid has characters. One-to-one
   in x, and longer than every name in avoid. *)
Definition pg_fresh_string (avoid : list string) (x : string) : string :=
  String.append
    (pg_underscores (S (list_max (map String.length avoid)))) x.

Section ProgramDecider.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation theory := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation rule :=
    (Spec.base_decide_completion_cp.cp_rule V Ty En Sym Fk Att Gen Sk Obj).

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  (* The renaming used for critical pairs is made by fresh: given the
     variables to avoid, a renaming of variables. What it must satisfy
     is pg_fresh_ok below, a premise of the propositions that need it. *)
  Variable fresh : list V -> V -> V.

  (* ---------------------------------------------------------------- *)
  (* P1: the size test and the variable-count test.                    *)
  (* ---------------------------------------------------------------- *)

  (* l is larger than r by CQL's size (CqlProver.size = term_size). *)
  Definition pg_size_gt (l r : tm) : bool :=
    Nat.ltb (Spec.base_term.term_size r) (Spec.base_term.term_size l).

  (* How often x occurs in t. *)
  Definition pg_count (x : V) (t : tm) : nat :=
    count_occ V_eq_dec (Spec.base_decide_completion_unify.un_vars t) x.

  (* Every variable occurs in r at most as often as in l (occurrences
     counted, not a set). A variable not in r occurs 0 times there. *)
  Definition pg_vars_ok (l r : tm) : bool :=
    forallb (fun x => Nat.leb (pg_count x r) (pg_count x l))
            (Spec.base_decide_completion_unify.un_vars r).

  (* The order the rules must decrease in: larger size and the
     variable-count test. *)
  Definition pg_gt (l r : tm) : bool :=
    pg_size_gt l r && pg_vars_ok l r.

  (* ---------------------------------------------------------------- *)
  (* Orienting the equations (CQL CqlProver.reorient).                 *)
  (* ---------------------------------------------------------------- *)

  (* The larger side on the left; equal sizes: None. *)
  Definition pg_orient (e : kb_eq V Ty En Sym Fk Att Gen Sk Obj)
      : option rule :=
    let '(c, l, r) := e in
    if Nat.ltb (Spec.base_term.term_size r) (Spec.base_term.term_size l)
    then Some (c, l, r)
    else if Nat.ltb (Spec.base_term.term_size l) (Spec.base_term.term_size r)
    then Some (c, r, l)
    else None.

  (* Every equation, in order; None when one cannot be oriented. *)
  Fixpoint pg_orient_all (es : list (kb_eq V Ty En Sym Fk Att Gen Sk Obj))
      : option (list rule) :=
    match es with
    | [] => Some []
    | e :: es' =>
        match pg_orient e, pg_orient_all es' with
        | Some p, Some R => Some (p :: R)
        | _, _ => None
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The tests on each oriented rule.                                  *)
  (* ---------------------------------------------------------------- *)

  Definition pg_rule_vars_ok (p : rule) : bool :=
    let '(_, l, r) := p in pg_vars_ok l r.

  (* No variable twice in the list. *)
  Fixpoint pg_nodup (xs : list V) : bool :=
    match xs with
    | [] => true
    | x :: xs' =>
        negb (existsb (fun y => if V_eq_dec x y then true else false) xs')
        && pg_nodup xs'
    end.

  (* The left side is linear (CQL isProgram's first loop). *)
  Definition pg_rule_linear (p : rule) : bool :=
    let '(_, l, _) := p in
    pg_nodup (Spec.base_decide_completion_unify.un_vars l).

  (* Every variable of the rule's context occurs
     in its left side. This is the context part of
     Spec.base_decide_completion_cp.cp_rules_fit_contexts for one rule.
     Its other part, "the left side is not a variable", is not tested here because it cannot fail
     after orientation: every term has term_size at least 1 and a
     variable has term_size 1, so a side strictly larger than the other
     has term_size at least 2 and is not a variable. program_built_iff
     states the whole of cp_rules_fit_contexts (through pg_rules_ok). *)
  Definition pg_rule_fits (p : rule) : bool :=
    let '(c, l, _) := p in
    forallb (fun q => existsb (fun y => if V_eq_dec (fst q) y then true else false)
                              (Spec.base_decide_completion_unify.un_vars l))
            c.

  (* ---------------------------------------------------------------- *)
  (* Critical pairs: the renaming and the identity test.               *)
  (* ---------------------------------------------------------------- *)

  (* Every variable of every rule's two sides. *)
  Definition pg_all_vars (R : list rule) : list V :=
    flat_map (fun p => let '(_, l, r) := p in
                       Spec.base_decide_completion_unify.un_vars l
                       ++ Spec.base_decide_completion_unify.un_vars r) R.

  (* The renaming used for the inner rule of each overlap: it avoids
     every variable of the rules. *)
  Definition pg_ren (R : list rule) : V -> V :=
    fresh (pg_all_vars R).

  (* Every critical pair has two identical sides (CQL isProgram:
     cp.first.equals(cp.second)). *)
  Definition pg_identical (cps : list (tm * tm)) : bool :=
    forallb (fun p => Spec.base_decide_completion_cp.cp_same V_eq_dec Ty_eq_dec
                        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                        Obj_eq_dec (fst p) (snd p)) cps.

  (* ---------------------------------------------------------------- *)
  (* Building: the rules, or a refusal.                                *)
  (* ---------------------------------------------------------------- *)

  (* In order: a theory that is not well-sorted (CQL: KBTheory.validate,
     before any decider); an equation that cannot be oriented; a rule
     that fails the variable count; a rule whose left side is not
     linear; a rule that does not fit its context (P5); the unifier
     running out of steps while the critical pairs are computed; a
     critical pair with two different sides. Otherwise the oriented
     rules, in the order of the equations. *)
  Definition pg_build (th : theory) : list rule + decide_reason :=
    if negb (Spec.base_decide_cong.cong_theory_ok V_eq_dec Ty_eq_dec
               Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
               Obj_eq_dec En_eq_dec th) then
      inr (dr_cannot Spec.base_decide_cong.cong_ill_sorted_theory_msg)
    else
      match pg_orient_all (kb_eqs th) with
      | None => inr (dr_cannot program_orient_msg)
      | Some R =>
          if negb (forallb pg_rule_vars_ok R) then
            inr (dr_cannot program_vars_msg)
          else if negb (forallb pg_rule_linear R) then
            inr (dr_cannot program_linear_msg)
          else if negb (forallb pg_rule_fits R) then
            inr (dr_cannot program_context_msg)
          else
            match Spec.base_decide_completion_cp.cp_critical_pairs V_eq_dec
                    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                    Sk_eq_dec Obj_eq_dec (pg_ren R) R with
            | None => inr dr_out_of_steps
            | Some cps =>
                if pg_identical cps then inl R
                else inr (dr_cannot program_overlap_msg)
            end
      end.

  (* ---------------------------------------------------------------- *)
  (* The question.                                                     *)
  (* ---------------------------------------------------------------- *)

  Definition pg_srt_mem (a : srt) (l : list srt) : bool :=
    existsb (Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec a) l.

  (* In order: a context sort the theory does not have, or two terms
     that are not well-sorted terms of one sort, are not decided
     (as in the monoidal decider).
     Otherwise both terms are rewritten to normal form, the second with
     the steps the first left over: the same normal form is "equal",
     different normal forms are "not equal", running out of steps is
     "did not decide". *)
  Definition pg_question (th : theory) (R : list rule) (fuel : nat)
      : question_fn V Ty En Sym Fk Att Gen Sk Obj :=
    fun c lhs rhs =>
      if negb (forallb (fun p => pg_srt_mem (snd p) (kb_tys th)) c) then
        d_undecided (dr_cannot program_undeclared_msg)
      else
        match Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                (kb_syms th) c lhs,
              Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                (kb_syms th) c rhs with
        | Some s1, Some s2 =>
            if Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s1 s2 then
              match Spec.base_decide_completion_cp.cp_nf V_eq_dec Ty_eq_dec
                      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                      Obj_eq_dec fuel R lhs with
              | None => d_undecided dr_out_of_steps
              | Some (u, f1) =>
                  match Spec.base_decide_completion_cp.cp_nf V_eq_dec Ty_eq_dec
                          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                          Obj_eq_dec f1 R rhs with
                  | None => d_undecided dr_out_of_steps
                  | Some (v, _) =>
                      if Spec.base_decide_completion_cp.cp_same V_eq_dec
                           Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                           Sk_eq_dec Obj_eq_dec u v
                      then d_equal
                      else d_not_equal
                  end
              end
            else
              d_undecided
                (dr_cannot Spec.base_decide_cong.cong_ill_sorted_question_msg)
        | _, _ =>
            d_undecided
              (dr_cannot Spec.base_decide_cong.cong_ill_sorted_question_msg)
        end.

  (* ---------------------------------------------------------------- *)
  (* The decider.                                                      *)
  (* ---------------------------------------------------------------- *)

  (* Building reads no step limit; the step limit is passed to every
     question. *)
  Definition program_decider : decider V Ty En Sym Fk Att Gen Sk Obj theory :=
    fun fuel th =>
      match pg_build th with
      | inl R => built_ok (pg_question th R fuel)
      | inr why => built_refused why
      end.

End ProgramDecider.

#[local] Arguments pg_size_gt {V Ty Sym Fk Att Gen Sk Obj} l r.
#[local] Arguments pg_count {V Ty Sym Fk Att Gen Sk Obj} V_eq_dec x t.
#[local] Arguments pg_vars_ok {V Ty Sym Fk Att Gen Sk Obj} V_eq_dec l r.
Arguments pg_gt {V Ty Sym Fk Att Gen Sk Obj} V_eq_dec l r.
#[local] Arguments pg_orient {V Ty En Sym Fk Att Gen Sk Obj} e.
Arguments pg_orient_all {V Ty En Sym Fk Att Gen Sk Obj} es.
#[local] Arguments pg_rule_vars_ok {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec p.
#[local] Arguments pg_nodup {V} V_eq_dec xs.
#[local] Arguments pg_rule_linear {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec p.
#[local] Arguments pg_rule_fits {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec p.
#[local] Arguments pg_all_vars {V Ty En Sym Fk Att Gen Sk Obj} R.
Arguments pg_ren {V Ty En Sym Fk Att Gen Sk Obj} fresh R _.
#[local] Arguments pg_identical {V Ty Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec cps.
Arguments pg_build {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec fresh th.
#[local] Arguments pg_srt_mem {Ty En} Ty_eq_dec En_eq_dec a l.
Arguments pg_question {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th R fuel _ _ _.
Arguments program_decider {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec fresh _ th.

(* What the renaming maker must satisfy: for every list of variables to
   avoid, the renaming it gives is one-to-one and never gives a variable
   in that list. (With pg_ren, this renames the rules apart in the sense
   of Spec.base_decide_completion_cp.cp_renaming_apart.) *)
Definition pg_fresh_ok {V : Type} (fresh : list V -> V -> V) : Prop :=
  forall avoid : list V,
    (forall x y : V, fresh avoid x = fresh avoid y -> x = y) /\
    (forall x : V, ~ In (fresh avoid x) avoid).

(* An oriented equation: e = (c, l, r) and p is (c, l, r) when l is the
   larger side, (c, r, l) when r is; never when the sizes are equal. *)
Definition pg_oriented {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (e p : dp_ctx V Ty En * term V Ty Sym Fk Att Gen Sk Obj
           * term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  let '(c, l, r) := e in
  (Spec.base_term.term_size r < Spec.base_term.term_size l /\ p = (c, l, r)) \/
  (Spec.base_term.term_size l < Spec.base_term.term_size r /\ p = (c, r, l)).

(* What P1 and P5 ask of every oriented rule, in the standard library's
   terms: the left side is larger, every variable occurs on the right at
   most as often as on the left, the left side is linear; and the rule
   fits its context (Spec.base_decide_completion_cp.cp_rules_fit_contexts,
   asked of the whole list). *)
Definition pg_rules_ok {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (R : list (Spec.base_decide_completion_cp.cp_rule V Ty En Sym Fk Att
                 Gen Sk Obj)) : Prop :=
  (forall (c : dp_ctx V Ty En) (l r : term V Ty Sym Fk Att Gen Sk Obj),
     In (c, l, r) R ->
     Spec.base_term.term_size r < Spec.base_term.term_size l /\
     (forall x : V,
        count_occ V_eq_dec (Spec.base_decide_completion_unify.un_vars r) x
        <= count_occ V_eq_dec (Spec.base_decide_completion_unify.un_vars l) x) /\
     NoDup (Spec.base_decide_completion_unify.un_vars l)) /\
  Spec.base_decide_completion_cp.cp_rules_fit_contexts R.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_decide_program.v). Statements only.   *)
(* ------------------------------------------------------------------ *)

(* The renaming maker for string variables meets pg_fresh_ok. *)
Definition pg_fresh_string_ok : Prop :=
  pg_fresh_ok pg_fresh_string.

(* P2, termination: the order of the size test and the variable-count
   test is a reduction order (well founded, closed under substitution
   and under context), in the sense of
   Spec.base_decide_completion_cp.cp_reduction_order. *)
Definition pg_gt_reduction_order : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y}),
    Spec.base_decide_completion_cp.cp_reduction_order
      (V := V) (Ty := Ty) (Sym := Sym) (Fk := Fk) (Att := Att) (Gen := Gen)
      (Sk := Sk) (Obj := Obj) (pg_gt V_eq_dec).

(* The program decider's answers are right (base_decide_sound's
   decider_right): "equal" only when the terms are provable equal from
   the theory's equations, "not equal" only when they are not; for any
   renaming maker that meets pg_fresh_ok. *)
Definition program_decider_right : Prop :=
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
         (fresh : list V -> V -> V),
    pg_fresh_ok fresh ->
    Spec.base_decide_sound.decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (program_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                       Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fresh).

(* Building succeeds exactly when the theory is well-sorted, every
   equation can be oriented (giving R, in the order of the equations),
   every rule of R passes P1's tests and fits its context, and the
   critical pairs of R (with the renaming pg_ren) are computed and each
   has two identical sides; whatever the step limit. *)
Definition program_built_iff : Prop :=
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
         (fresh : list V -> V -> V)
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj),
    (exists q,
       program_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                       Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fresh fuel th
       = built_ok q)
    <->
    (Spec.base_decide_cong.cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th = true /\
     exists R : list (Spec.base_decide_completion_cp.cp_rule V Ty En Sym Fk
                        Att Gen Sk Obj),
       Forall2 pg_oriented (kb_eqs th) R /\
       pg_rules_ok V_eq_dec R /\
       exists cps : list (term V Ty Sym Fk Att Gen Sk Obj
                          * term V Ty Sym Fk Att Gen Sk Obj),
         Spec.base_decide_completion_cp.cp_critical_pairs V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           (pg_ren fresh R) R = Some cps /\
         (forall a b : term V Ty Sym Fk Att Gen Sk Obj, In (a, b) cps -> a = b)).

(* Every refusal at build carries one of the named reasons. *)
Definition program_refusal_reasons : Prop :=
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
         (fresh : list V -> V -> V)
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (why : decide_reason),
    program_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fresh fuel th
    = built_refused why ->
    why = dr_out_of_steps \/
    In why (map dr_cannot
              [Spec.base_decide_cong.cong_ill_sorted_theory_msg;
               program_orient_msg; program_vars_msg; program_linear_msg;
               program_context_msg; program_overlap_msg]).

(* Once built (giving the rules R), every rule set is terminating and
   confluent, with unique normal forms (P2), for any renaming maker that
   meets pg_fresh_ok. *)
Definition program_built_confluent : Prop :=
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
         (fresh : list V -> V -> V)
         (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (R : list (Spec.base_decide_completion_cp.cp_rule V Ty En Sym Fk Att
                      Gen Sk Obj)),
    pg_fresh_ok fresh ->
    pg_build V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec fresh th = inl R ->
    Spec.base_decide_completion_cp.cp_terminating R /\
    Spec.base_decide_completion_cp.cp_confluent R /\
    Spec.base_decide_completion_cp.cp_unique_normal_forms R.

(* Once built (giving the rules R), on a question the relation is
   about: the decider's answer is "equal" exactly when both terms reach
   the same normal form within the step limit. Building succeeding is
   assumed once, as pg_build giving R; the answer is that of decide,
   which builds and asks (Spec.base_decide), so no separate question
   function is named. *)
Definition program_equal_iff_same_nf : Prop :=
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
         (fresh : list V -> V -> V)
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (R : list (Spec.base_decide_completion_cp.cp_rule V Ty En Sym Fk Att
                      Gen Sk Obj))
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    pg_build V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec fresh th = inl R ->
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c lhs rhs ->
    (decide (program_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                     Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     fresh)
            fuel th c lhs rhs = d_equal <->
     exists (w : term V Ty Sym Fk Att Gen Sk Obj) (f1 f2 : nat),
       Spec.base_decide_completion_cp.cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fuel R lhs
       = Some (w, f1) /\
       Spec.base_decide_completion_cp.cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec f1 R rhs
       = Some (w, f2)).

(* Once built (giving the rules R), on a question the relation is
   about: the decider's answer is "not equal" exactly when both terms
   reach normal forms within the step limit and the two normal forms
   differ. *)
Definition program_not_equal_iff_different_nf : Prop :=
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
         (fresh : list V -> V -> V)
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (R : list (Spec.base_decide_completion_cp.cp_rule V Ty En Sym Fk Att
                      Gen Sk Obj))
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    pg_build V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec fresh th = inl R ->
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c lhs rhs ->
    (decide (program_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                     Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     fresh)
            fuel th c lhs rhs = d_not_equal <->
     exists (u v : term V Ty Sym Fk Att Gen Sk Obj) (f1 f2 : nat),
       Spec.base_decide_completion_cp.cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fuel R lhs
       = Some (u, f1) /\
       Spec.base_decide_completion_cp.cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec f1 R rhs
       = Some (v, f2) /\
       u <> v).

(* Once built (giving the rules R), on a question the relation is
   about: the decider's answer "did not decide" happens only by running
   out of steps, and exactly when one of the two normal forms is not
   reached within the step limit. *)
Definition program_undecided_iff_out_of_steps : Prop :=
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
         (fresh : list V -> V -> V)
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (R : list (Spec.base_decide_completion_cp.cp_rule V Ty En Sym Fk Att
                      Gen Sk Obj))
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj)
         (why : decide_reason),
    pg_build V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec fresh th = inl R ->
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c lhs rhs ->
    (decide (program_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                     Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     fresh)
            fuel th c lhs rhs = d_undecided why <->
     why = dr_out_of_steps /\
     (Spec.base_decide_completion_cp.cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fuel R lhs = None
      \/
      exists (u : term V Ty Sym Fk Att Gen Sk Obj) (f1 : nat),
        Spec.base_decide_completion_cp.cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fuel R lhs
        = Some (u, f1) /\
        Spec.base_decide_completion_cp.cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec f1 R rhs
        = None)).

(* Once built, a question the relation is not about (a context sort the
   theory does not have, or two terms that are not well-sorted terms of
   one sort) is answered "did not decide", never "equal" or "not
   equal". *)
Definition program_question_not_ok_undecided : Prop :=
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
         (fresh : list V -> V -> V)
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    program_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fresh fuel th
    = built_ok q ->
    ~ Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        th c lhs rhs ->
    exists why, q c lhs rhs = d_undecided why.

(* More steps never change a decided answer: if the decider answers
   "equal" or "not equal" with some step limit, it gives the same
   answer with any larger one. *)
Definition program_fuel_monotone : Prop :=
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
         (fresh : list V -> V -> V)
         (fuel fuel' : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    fuel <= fuel' ->
    answer_decided
      (decide (program_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                               En_eq_dec fresh)
              fuel th c lhs rhs) = true ->
    decide (program_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                            Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                            En_eq_dec fresh)
           fuel' th c lhs rhs
    = decide (program_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                              Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                              En_eq_dec fresh)
             fuel th c lhs rhs.
