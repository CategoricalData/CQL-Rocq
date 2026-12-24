(* Piece base-decide-completion-unify: unification of two terms.
   Given two terms s and t of Spec.base_term, either a most general
   unifier (a substitution sigma, applied with
   Spec.base_decide_sound.tm_subst, with s[sigma] = t[sigma], through
   which every other unifier factors), or "none" (no substitution
   makes the two terms equal). Two-sided: variables of both terms may
   be bound (CQL KBUnifier.unify0). One-sided matching (CQL
   KBUnifier.findSubst) is not here.
   Like CQL's unifier this is purely syntactic: it does not look at
   sorts or contexts. One proposition below says that on two terms of
   one sort in a context, the unifier keeps sorts.
   Sources: CQL KBUnifier.java, KBExp.java, Term.java, Head.java; paper
   Def. 4.10, 4.11; Lean Term.subst; the specs base_term and
   base_decide_sound.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.
From CqlCoq Require Import Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong.
From CqlCoq Require Import Spec.base_decide_sound.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Unify.

  Variables V Ty Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  (* ---------------------------------------------------------------- *)
  (* Substitutions as finite lists of bindings.                        *)
  (* ---------------------------------------------------------------- *)

  (* A substitution as CQL holds it (Map<V, KBExp>): a list of
     bindings (x, u). A variable with no binding stays as it is
     (Term.java subst: map.get(var) == null returns the variable). *)
  Definition un_bindings : Type := list (V * tm).

  (* The first binding of x, if any. *)
  Fixpoint un_lookup (x : V) (l : un_bindings) : option tm :=
    match l with
    | [] => None
    | (y, u) :: l' => if V_eq_dec x y then Some u else un_lookup x l'
    end.

  (* The list of bindings read as the total function tm_subst takes:
     a bound variable goes to its term, every other variable to
     itself. *)
  Definition un_subst_of (l : un_bindings) : V -> tm :=
    fun x => match un_lookup x l with
             | Some u => u
             | None => t_var x
             end.

  (* Apply a list of bindings to a term, with base_decide_sound's
     substitution. *)
  Definition un_apply (l : un_bindings) (t : tm) : tm :=
    Spec.base_decide_sound.tm_subst (un_subst_of l) t.

  (* The one-binding substitution [x:= u]. *)
  Definition un_single (x : V) (u : tm) : V -> tm :=
    fun y => if V_eq_dec y x then u else t_var y.

  (* ---------------------------------------------------------------- *)
  (* Variables of a term, and the occurs check.                        *)
  (* ---------------------------------------------------------------- *)

  (* The variables of a term, left to right, with repeats (CQL
     KBExp.vars). Generators, labelled nulls and external values hold
     no variable. *)
  Fixpoint un_vars (t : tm) {struct t} : list V :=
    match t with
    | t_var x => [x]
    | t_sym _ args =>
        (fix go (ts : list tm) : list V :=
           match ts with
           | [] => []
           | u :: ts' => un_vars u ++ go ts'
           end) args
    | t_att _ u => un_vars u
    | t_fk _ u => un_vars u
    | t_gen _ | t_sk _ | t_obj _ _ => []
    end.

  (* Does x occur in t?  CQL unify0: t.getVars().contains(v). *)
  Definition un_occurs (x : V) (t : tm) : bool :=
    existsb (fun y => if V_eq_dec x y then true else false) (un_vars t).

  (* ---------------------------------------------------------------- *)
  (* The algorithm: a list of equations still to solve, worked from    *)
  (* the front. An equation whose two sides are the same term is       *)
  (* dropped; two terms with the same head and the same number of      *)
  (* arguments give the equations between their arguments, in order;  *)
  (* a variable against a term in which it does not occur is bound to *)
  (* it and the binding is applied to everything else; a variable     *)
  (* against a larger term containing it, or two different heads, or  *)
  (* one head with two argument counts, has no unifier.               *)
  (* ---------------------------------------------------------------- *)

  Local Abbreviation eqn := (tm * tm)%type.

  (* The total number of constructors in a list of equations. *)
  Definition un_eqs_size (eqs : list eqn) : nat :=
    list_sum (map (fun p => Spec.base_term.term_size (fst p)
                            + Spec.base_term.term_size (snd p)) eqs).

  (* The variables of a list of equations, with repeats. *)
  Definition un_eqs_vars (eqs : list eqn) : list V :=
    flat_map (fun p => un_vars (fst p) ++ un_vars (snd p)) eqs.

  (* How many different variables a list of equations holds. *)
  Definition un_eqs_nvars (eqs : list eqn) : nat :=
    length (nodup V_eq_dec (un_eqs_vars eqs)).

  (* What working the front of the list gives, before a variable has
     to be bound. *)
  Inductive un_step : Type :=
  | us_done                                   (* nothing left to solve *)
  | us_clash                                  (* no unifier *)
  | us_bind (x : V) (u : tm) (rest : list eqn) (* bind x to u next *)
  | us_out.                                   (* out of steps *)

  Definition un_same (s t : tm) : bool :=
    Spec.base_term.term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec s t.

  (* Drop equal pairs and split equal heads until a variable meets a
     different term, the list is empty, or two heads clash. Each step
     removes at least two constructors from the list, so a step limit
     of un_eqs_size eqs + 1 is always enough (un_decomp_steps_enough
     below). *)
  Fixpoint un_decomp (m : nat) (eqs : list eqn) : un_step :=
    match m with
    | 0 => us_out
    | S m' =>
        match eqs with
        | [] => us_done
        | (s, t) :: rest =>
            if un_same s t then un_decomp m' rest
            else
              match s, t with
              | t_var x, _ => us_bind x t rest
              | _, t_var y => us_bind y s rest
              | t_sym f ss, t_sym g ts =>
                  if Sym_eq_dec f g then
                    if Nat.eqb (length ss) (length ts)
                    then un_decomp m' (combine ss ts ++ rest)
                    else us_clash
                  else us_clash
              | t_att a u, t_att b w =>
                  if Att_eq_dec a b then un_decomp m' ((u, w) :: rest)
                  else us_clash
              | t_fk k u, t_fk l w =>
                  if Fk_eq_dec k l then un_decomp m' ((u, w) :: rest)
                  else us_clash
              | _, _ => us_clash
              end
        end
    end.

  (* The answer of the unifier. *)
  Inductive unify_result : Type :=
  | ur_mgu (l : un_bindings)   (* a most general unifier *)
  | ur_none                    (* no unifier exists *)
  | ur_out_of_steps.           (* a step limit ran out (never happens
                                  with the limits unify uses) *)

  (* Apply [x:= u] to both sides of an equation. *)
  Definition un_subst_eqn (x : V) (u : tm) (p : eqn) : eqn :=
    (Spec.base_decide_sound.tm_subst (un_single x u) (fst p),
     Spec.base_decide_sound.tm_subst (un_single x u) (snd p)).

  (* Solve a list of equations, with the bindings found so far in acc.
     n bounds the number of variables still to be bound: each binding
     removes one variable from the equations for good, so
     un_eqs_nvars eqs + 1 is always enough. Inside, each round of
     un_decomp gets the size of the current equations plus one. A new
     binding x:= u is applied to the terms of the earlier bindings
     and to the remaining equations, so the bindings never mention a
     bound variable on their right. *)
  Fixpoint un_solve (n : nat) (eqs : list eqn) (acc : un_bindings)
      : unify_result :=
    match n with
    | 0 => ur_out_of_steps
    | S n' =>
        match un_decomp (un_eqs_size eqs + 1) eqs with
        | us_out => ur_out_of_steps
        | us_done => ur_mgu acc
        | us_clash => ur_none
        | us_bind x u rest =>
            if un_occurs x u then ur_none
            else
              un_solve n' (map (un_subst_eqn x u) rest)
                (map (fun b => (fst b,
                                Spec.base_decide_sound.tm_subst
                                  (un_single x u) (snd b))) acc
                 ++ [(x, u)])
        end
    end.

  (* Unify two terms. *)
  Definition unify (s t : tm) : unify_result :=
    un_solve (un_eqs_nvars [(s, t)] + 1) [(s, t)] [].

End Unify.

Arguments un_lookup {V Ty Sym Fk Att Gen Sk Obj} V_eq_dec x l.
Arguments un_subst_of {V Ty Sym Fk Att Gen Sk Obj} V_eq_dec l x.
Arguments un_apply {V Ty Sym Fk Att Gen Sk Obj} V_eq_dec l t.
Arguments un_single {V Ty Sym Fk Att Gen Sk Obj} V_eq_dec x u y.
Arguments un_vars {V Ty Sym Fk Att Gen Sk Obj} t.
Arguments un_occurs {V Ty Sym Fk Att Gen Sk Obj} V_eq_dec x t.
Arguments un_eqs_size {V Ty Sym Fk Att Gen Sk Obj} eqs.
Arguments un_eqs_vars {V Ty Sym Fk Att Gen Sk Obj} eqs.
Arguments un_eqs_nvars {V Ty Sym Fk Att Gen Sk Obj} V_eq_dec eqs.
Arguments us_done {V Ty Sym Fk Att Gen Sk Obj}.
Arguments us_clash {V Ty Sym Fk Att Gen Sk Obj}.
Arguments us_bind {V Ty Sym Fk Att Gen Sk Obj} x u rest.
Arguments us_out {V Ty Sym Fk Att Gen Sk Obj}.
Arguments un_same {V Ty Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec s t.
Arguments un_decomp {V Ty Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec m eqs.
Arguments ur_mgu {V Ty Sym Fk Att Gen Sk Obj} l.
Arguments ur_none {V Ty Sym Fk Att Gen Sk Obj}.
Arguments ur_out_of_steps {V Ty Sym Fk Att Gen Sk Obj}.
Arguments un_subst_eqn {V Ty Sym Fk Att Gen Sk Obj} V_eq_dec x u p.
Arguments un_solve {V Ty Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec n eqs acc.
Arguments unify {V Ty Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec s t.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_decide_completion_unify.v).           *)
(* Statements only.                                                    *)
(* ------------------------------------------------------------------ *)

(* The step limits are enough: inside, un_decomp given the size of its
   equations plus one never runs out. *)
Definition un_decomp_steps_enough : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (eqs : list (term V Ty Sym Fk Att Gen Sk Obj
                      * term V Ty Sym Fk Att Gen Sk Obj)),
    un_decomp V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec (un_eqs_size eqs + 1) eqs
    <> us_out.

(* The unifier never runs out of steps: on any two terms it answers a
   most general unifier or "none". *)
Definition unify_steps_enough : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (s t : term V Ty Sym Fk Att Gen Sk Obj),
    unify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec s t
    <> ur_out_of_steps.

(* An answered unifier unifies: s[sigma] = t[sigma]. *)
Definition unify_unifies : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (s t : term V Ty Sym Fk Att Gen Sk Obj)
         (l : list (V * term V Ty Sym Fk Att Gen Sk Obj)),
    unify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec s t = ur_mgu l ->
    Spec.base_decide_sound.tm_subst (un_subst_of V_eq_dec l) s
    = Spec.base_decide_sound.tm_subst (un_subst_of V_eq_dec l) t.

(* An answered unifier is most general: every substitution tau that
   unifies s and t factors through it, tau = sigma followed by tau,
   checked on every variable: tau x = (sigma x)[tau]. (So for every
   unifier tau there is a theta, namely tau itself, with
   tau x = (sigma x)[theta] for all x.) *)
Definition unify_most_general : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (s t : term V Ty Sym Fk Att Gen Sk Obj)
         (l : list (V * term V Ty Sym Fk Att Gen Sk Obj))
         (tau : V -> term V Ty Sym Fk Att Gen Sk Obj),
    unify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec s t = ur_mgu l ->
    Spec.base_decide_sound.tm_subst tau s
    = Spec.base_decide_sound.tm_subst tau t ->
    forall x : V,
      tau x = Spec.base_decide_sound.tm_subst tau (un_subst_of V_eq_dec l x).

(* "None" only when no unifier exists: no substitution makes the two
   terms equal. *)
Definition unify_none_no_unifier : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (s t : term V Ty Sym Fk Att Gen Sk Obj),
    unify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec s t = ur_none ->
    forall tau : V -> term V Ty Sym Fk Att Gen Sk Obj,
      Spec.base_decide_sound.tm_subst tau s
      <> Spec.base_decide_sound.tm_subst tau t.

(* An answered unifier is idempotent: applying it twice is applying it
   once, (sigma x)[sigma] = sigma x for every variable. *)
Definition unify_idempotent : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (s t : term V Ty Sym Fk Att Gen Sk Obj)
         (l : list (V * term V Ty Sym Fk Att Gen Sk Obj)),
    unify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec s t = ur_mgu l ->
    forall x : V,
      Spec.base_decide_sound.tm_subst (un_subst_of V_eq_dec l)
        (un_subst_of V_eq_dec l x)
      = un_subst_of V_eq_dec l x.

(* An answered unifier uses only the variables of s and t: every bound
   variable, and every variable in a bound term, is a variable of s or
   of t. *)
Definition unify_vars_within : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (s t : term V Ty Sym Fk Att Gen Sk Obj)
         (l : list (V * term V Ty Sym Fk Att Gen Sk Obj)),
    unify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec s t = ur_mgu l ->
    forall (x : V) (u : term V Ty Sym Fk Att Gen Sk Obj),
      In (x, u) l ->
      In x (un_vars s ++ un_vars t) /\
      (forall y : V, In y (un_vars u) -> In y (un_vars s ++ un_vars t)).

(* On two terms of one sort in a context c, an answered unifier keeps
   sorts: it is a context morphism c -> c in the sense of
   base_decide_sound (every variable c gives a sort goes to a term of
   that sort in c), so pv_subst can be used with it. *)
Definition unify_keeps_sorts : Prop :=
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
         (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En)
         (s t : term V Ty Sym Fk Att Gen Sk Obj)
         (r : (Ty + En)%type)
         (l : list (V * term V Ty Sym Fk Att Gen Sk Obj)),
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c s = Some r ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c t = Some r ->
    unify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec s t = ur_mgu l ->
    Spec.base_decide_sound.ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th c c (un_subst_of V_eq_dec l).
