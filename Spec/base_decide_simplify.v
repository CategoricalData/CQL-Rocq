(* Piece base-decide-simplify: CQL's definitional simplification of a
   collage (CollageSimplifier), run before any decider is built, and the
   way a question about the original collage is rewritten before the
   decider built from the simplified collage is asked (CqlProver's
   constructor, lines 65-87 and 223; KBtoDP.eq, lines 48-70 without
   the external-value steps).
   An equation  forall x1..xn. h(x1,...,xn) = t  (either way round),
   whose left side is not a variable or an external value, whose
   arguments are distinct variables making up exactly the equation's
   context, and whose right side does not contain h, removes h from the
   collage and puts t, with the arguments for the variables, in place
   of h everywhere.
   Not here: choosing the decider (`auto`), how each decider is built
   from the theory, the triviality check, the reduction of external
   values and the handling of new external values in KBtoDP, and which
   equations go into an instance's entity-side collage.
   Sources: CQL
   `CollageSimplifier.java`, `Collage.java` (`remove`, `defn`,
   `getVarArgsUnique`, `CCollage`), `Eq.java`, `Head.java`,
   `Term.java` (`contains`, `replaceHead`, `subst`, `make`,
   `equals2`), `CqlProver.java`, `KBtoDP.java`, `CqlOptions.java`;
   paper Def. `def:substitution`.*)

From Stdlib Require Import List String ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_decide_free Spec.base_collage.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the type arguments of the constructors of `term`
   and `head` are left for Coq to fill in. *)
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
(* How the simplifier can fail.                                        *)
(* ------------------------------------------------------------------ *)

(* CQL throws in these cases; here each is an error value.
     se_missing_arg    a symbol being replaced occurs with fewer
                       arguments than its definition has variables
                       (Term.replaceHead: args.get(i++) is out of
                       bounds)
     se_remove_value   removing the declaration of an external value
                       (Collage.remove: "Anomaly: please report"); the
                       simplifier never asks for this, since the left
                       side of a definition is never an external value
     se_out_of_steps   the step limit of the loop ran out; the limit
                       used by `simplify` is large enough that this
                       does not happen (simplify_enough_steps below) *)
Inductive simp_error : Type :=
| se_missing_arg
| se_remove_value
| se_out_of_steps.

(* A result or an error. *)
Inductive simp_result (A : Type) : Type :=
| simp_ok (a : A)
| simp_failed (e : simp_error).

Arguments simp_ok {A} a.
Arguments simp_failed {A} e.

(* CQL's message for removing an external value (Collage.remove). *)
Definition simp_anomaly_msg : string := "Anomaly: please report"%string.

(* The reason a decider is not built, or a question not answered,
   because simplification failed. Running out of steps is the decider
   interface's own reason; the others are "cannot", with a message. *)
Definition simp_error_reason (e : simp_error) : decide_reason :=
  match e with
  | se_missing_arg =>
      dr_cannot ("definitional simplification: a defined symbol occurs with fewer arguments than its definition has variables (index out of bounds)")%string
  | se_remove_value => dr_cannot simp_anomaly_msg
  | se_out_of_steps => dr_out_of_steps
  end.

(* CQL's default for the option prover_simplify_max
   (CqlOptions: case prover_simplify_max -> 64). *)
Definition default_simplify_max : Z := 64%Z.

Section Simplify.

  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation ctx := (dp_ctx V Ty En).
  Local Abbreviation ceq := (col_eq V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  (* Same term: base-term's term_eqb, CQL's equals2 (CQL compares terms
     by identity, and terms are shared through a cache keyed by
     equals2). *)
  Definition s_term_eqb (t u : tm) : bool :=
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
             Gen_eq_dec Sk_eq_dec Obj_eq_dec t u.

  Definition s_var_eqb (x y : V) : bool :=
    if V_eq_dec x y then true else false.

  (* Same head.  CQL: Head.equals is identity, and heads are shared
     through a cache keyed by equals2: same kind and equal object; for
     an external value the object is the pair (value, type). *)
  Definition s_head_eqb (h g : hd) : bool :=
    match h, g with
    | h_sym f, h_sym f' => if Sym_eq_dec f f' then true else false
    | h_fk k, h_fk k' => if Fk_eq_dec k k' then true else false
    | h_att a, h_att a' => if Att_eq_dec a a' then true else false
    | h_gen x, h_gen x' => if Gen_eq_dec x x' then true else false
    | h_sk s, h_sk s' => if Sk_eq_dec s s' then true else false
    | h_obj o ty, h_obj o' ty' =>
        if Obj_eq_dec o o' then (if Ty_eq_dec ty ty' then true else false)
        else false
    | _, _ => false
    end.

  (* ---------------------------------------------------------------- *)
  (* Reading a candidate definition.  CQL: Collage.getVarArgsUnique,  *)
  (* Collage.defn and the tests at the start of simplify2.            *)
  (* ---------------------------------------------------------------- *)

  (* The arguments of a term, when they are all variables and no
     variable is repeated; None otherwise.  CQL: getVarArgsUnique: for
     each argument, in order, null if it is not a variable or its
     variable was already seen. A term with no arguments gives the
     empty list. *)
  Fixpoint var_args_unique_from (seen : list V) (args : list tm)
    : option (list V) :=
    match args with
    | [] => Some []
    | t_var x :: rest =>
        if existsb (s_var_eqb x) seen then None
        else option_map (cons x) (var_args_unique_from (x :: seen) rest)
    | _ :: _ => None
    end.

  Definition get_var_args_unique (t : tm) : option (list V) :=
    var_args_unique_from [] (term_args t).

  (* The variables a context names.  CQL: ctx.keySet(). *)
  Definition ctx_keys (c : ctx) : list V := map fst c.

  (* Two lists of variables name the same set.  CQL:
     new THashSet<>(vars).equals(ctx.keySet()). *)
  Definition same_var_set (xs ys : list V) : bool :=
    forallb (fun x => existsb (s_var_eqb x) ys) xs
    && forallb (fun y => existsb (s_var_eqb y) xs) ys.

  (* Does the head h occur in t?  CQL: Term.contains: a variable
     contains nothing; otherwise the term's own head, then its
     arguments (args()). *)
  Fixpoint term_contains (h : hd) (t : tm) {struct t} : bool :=
    match t with
    | t_var _ => false
    | t_sym f args => s_head_eqb (h_sym f) h || existsb (term_contains h) args
    | t_att a arg => s_head_eqb (h_att a) h || term_contains h arg
    | t_fk k arg => s_head_eqb (h_fk k) h || term_contains h arg
    | t_gen g => s_head_eqb (h_gen g) h
    | t_sk s => s_head_eqb (h_sk s) h
    | t_obj o ty => s_head_eqb (h_obj o ty) h
    end.

  (* Is  ctx |- lhs = rhs  a definition of the head of lhs?  If so, that
     head and the list of variables its arguments are.  CQL: the tests
     of simplify2 before anything is changed, which are the tests of
     Collage.defn:
       - lhs is not a variable and not an external value;
       - its arguments are distinct variables (getVarArgsUnique);
       - they are exactly the variables of the context;
       - rhs does not contain the head of lhs. *)
  Definition defn_of (c : ctx) (lhs rhs : tm) : option (hd * list V) :=
    match term_head lhs with
    | None => None
    | Some (h_obj _ _) => None
    | Some h =>
        match get_var_args_unique lhs with
        | None => None
        | Some vars =>
            if same_var_set vars (ctx_keys c) then
              if term_contains h rhs then None else Some (h, vars)
            else None
        end
    end.

  (* CQL: Collage.defn, the same test as a yes/no answer. *)
  Definition defn (c : ctx) (lhs rhs : tm) : bool :=
    match defn_of c lhs rhs with
    | Some _ => true
    | None => false
    end.

  (* ---------------------------------------------------------------- *)
  (* Replacing a head by its definition.  CQL: Term.subst and the     *)
  (* three-argument Term.replaceHead.                                  *)
  (* ---------------------------------------------------------------- *)

  (* The term a variable is sent to: the first entry for it. *)
  Fixpoint subst_lookup (x : V) (m : list (V * tm)) : option tm :=
    match m with
    | [] => None
    | (y, u) :: m' => if s_var_eqb x y then Some u else subst_lookup x m'
    end.

  (* Simultaneous substitution.  CQL: Term.subst: a variable with an
     entry is replaced by it, a variable without one is kept, any other
     term is rebuilt from its substituted arguments (make: a generator,
     labelled null or external value is returned as it is). Paper:
     def:substitution, simultaneous form. *)
  Fixpoint simp_subst (m : list (V * tm)) (t : tm) {struct t} : tm :=
    match t with
    | t_var x =>
        match subst_lookup x m with
        | Some u => u
        | None => t
        end
    | t_sym f args => t_sym f (map (simp_subst m) args)
    | t_att a arg => t_att a (simp_subst m arg)
    | t_fk k arg => t_fk k (simp_subst m arg)
    | t_gen _ | t_sk _ | t_obj _ _ => t
    end.

  (* Pair the definition's variables with the arguments found, in
     order.  CQL: map.put(var, args.get(i++)) for each var: arguments
     beyond the variables are not used; a variable without an argument
     is out of bounds. *)
  Fixpoint bind_vars (vars : list V) (args : list tm)
    : option (list (V * tm)) :=
    match vars, args with
    | [], _ => Some []
    | x :: vs, a :: rest => option_map (cons (x, a)) (bind_vars vs rest)
    | _ :: _, [] => None
    end.

  (* All results present, or None. *)
  Fixpoint all_some {A : Type} (l : list (option A)) : option (list A) :=
    match l with
    | [] => Some []
    | Some a :: l' => option_map (cons a) (all_some l')
    | None :: _ => None
    end.

  (* At one occurrence of the head: its (already replaced) arguments
     put for the definition's variables in the definition's right
     side. *)
  Definition replace_here (vars : list V) (r : tm) (args : list tm)
    : option tm :=
    option_map (fun m => simp_subst m r) (bind_vars vars args).

  (* Replace every occurrence of the head h by the right side r of its
     definition, with variables vars.  CQL: replaceHead(replacee, vars,
     replacer): a variable is kept; otherwise the arguments are replaced
     first; a term whose head is not h is rebuilt from them (make); a
     term whose head is h becomes r with the replaced arguments put for
     vars. None: an occurrence of h with fewer arguments than vars. *)
  Fixpoint replace_head (h : hd) (vars : list V) (r : tm) (t : tm)
      {struct t} : option tm :=
    match t with
    | t_var _ => Some t
    | t_sym f args =>
        match all_some (map (replace_head h vars r) args) with
        | None => None
        | Some args' =>
            if s_head_eqb (h_sym f) h then replace_here vars r args'
            else Some (t_sym f args')
        end
    | t_att a arg =>
        match replace_head h vars r arg with
        | None => None
        | Some arg' =>
            if s_head_eqb (h_att a) h then replace_here vars r [arg']
            else Some (t_att a arg')
        end
    | t_fk k arg =>
        match replace_head h vars r arg with
        | None => None
        | Some arg' =>
            if s_head_eqb (h_fk k) h then replace_here vars r [arg']
            else Some (t_fk k arg')
        end
    | t_gen g =>
        if s_head_eqb (h_gen g) h then replace_here vars r [] else Some t
    | t_sk s =>
        if s_head_eqb (h_sk s) h then replace_here vars r [] else Some t
    | t_obj o ty =>
        if s_head_eqb (h_obj o ty) h then replace_here vars r [] else Some t
    end.

  (* ---------------------------------------------------------------- *)
  (* Equations as CQL's Eq: equality, and the set the simplifier       *)
  (* stores them in.                                                   *)
  (* ---------------------------------------------------------------- *)

  Definition srt_eqb' (s u : srt) : bool :=
    match s, u with
    | inl a, inl b => if Ty_eq_dec a b then true else false
    | inr a, inr b => if En_eq_dec a b then true else false
    | _, _ => false
    end.

  (* The sort a context gives a variable: its first entry. *)
  Fixpoint ctx_lookup (x : V) (c : ctx) : option srt :=
    match c with
    | [] => None
    | (y, s) :: c' => if s_var_eqb x y then Some s else ctx_lookup x c'
    end.

  Definition opt_srt_eqb (a b : option srt) : bool :=
    match a, b with
    | Some s, Some u => srt_eqb' s u
    | None, None => true
    | _, _ => false
    end.

  (* Two contexts are the same map: the same variables, each with the
     same sort.  CQL: Map.equals on the contexts. *)
  Definition ctx_map_eqb (c1 c2 : ctx) : bool :=
    forallb (fun x => opt_srt_eqb (ctx_lookup x c1) (ctx_lookup x c2))
            (ctx_keys c1 ++ ctx_keys c2).

  (* Two equations are the same equation.  CQL: Eq.equals: same
     context (as a map), same left side, same right side. *)
  Definition col_eq_eqb (e1 e2 : ceq) : bool :=
    ctx_map_eqb (ceq_ctx e1) (ceq_ctx e2)
    && s_term_eqb (ceq_lhs e1) (ceq_lhs e2)
    && s_term_eqb (ceq_rhs e1) (ceq_rhs e2).

  (* Keep each equation once: the first of equal equations stays, in
     list order.  CQL: the THashSet neweqs. *)
  Fixpoint dedupe_from (seen : list ceq) (l : list ceq) : list ceq :=
    match l with
    | [] => []
    | e :: l' =>
        if existsb (col_eq_eqb e) seen then dedupe_from seen l'
        else e :: dedupe_from (e :: seen) l'
    end.

  Definition dedupe_eqs (l : list ceq) : list ceq := dedupe_from [] l.

  (* ---------------------------------------------------------------- *)
  (* Changing a collage.                                               *)
  (* ---------------------------------------------------------------- *)

  (* The same collage with other equations. *)
  Definition with_eqs (C : col) (es : list ceq) : col :=
    Build_collage (col_sig C) (col_ens C) (col_atts C) (col_fks C)
                  (col_gens C) (col_sks C) es.

  (* Remove the declaration of a head.  CQL: Collage.remove: the
     attribute, foreign key, typeside symbol, generator or labelled null
     is taken out of its map (every entry for it, since the map has at
     most one); the equations are not touched. An external value has no
     declaration: CQL throws "Anomaly: please report". *)
  Definition col_remove (h : hd) (C : col) : option col :=
    match h with
    | h_att a =>
        Some (Build_collage (col_sig C) (col_ens C)
                (filter (fun p => if Att_eq_dec (fst p) a then false else true)
                        (col_atts C))
                (col_fks C) (col_gens C) (col_sks C) (col_eqs C))
    | h_fk k =>
        Some (Build_collage (col_sig C) (col_ens C) (col_atts C)
                (filter (fun p => if Fk_eq_dec (fst p) k then false else true)
                        (col_fks C))
                (col_gens C) (col_sks C) (col_eqs C))
    | h_sym f =>
        Some (Build_collage
                (Build_base_sig (sig_sorts (col_sig C))
                   (filter (fun p => if Sym_eq_dec (fst p) f then false else true)
                           (sig_syms (col_sig C))))
                (col_ens C) (col_atts C) (col_fks C) (col_gens C) (col_sks C)
                (col_eqs C))
    | h_gen g =>
        Some (Build_collage (col_sig C) (col_ens C) (col_atts C) (col_fks C)
                (filter (fun p => if Gen_eq_dec (fst p) g then false else true)
                        (col_gens C))
                (col_sks C) (col_eqs C))
    | h_sk s =>
        Some (Build_collage (col_sig C) (col_ens C) (col_atts C) (col_fks C)
                (col_gens C)
                (filter (fun p => if Sk_eq_dec (fst p) s then false else true)
                        (col_sks C))
                (col_eqs C))
    | h_obj _ _ => None
    end.

  (* ---------------------------------------------------------------- *)
  (* The simplifier.  CQL: CollageSimplifier.                          *)
  (* ---------------------------------------------------------------- *)

  (* One recorded definition: the removed head, the variables of its
     arguments, and the term put in its place.  CQL: the Triple
     (head, vars, rhs) added to `list`. *)
  Record simp_defn : Type := mk_simp_defn {
    sd_head : hd;
    sd_vars : list V;
    sd_rhs  : tm
  }.

  (* Replace the head in both sides of an equation; the context is
     kept.  CQL: new Eq<>(eq.ctx, eq.lhs.replaceHead(..),
     eq.rhs.replaceHead(..)). *)
  Definition rewrite_eq (h : hd) (vars : list V) (r : tm) (e : ceq)
    : option ceq :=
    match replace_head h vars r (ceq_lhs e) with
    | None => None
    | Some l =>
        match replace_head h vars r (ceq_rhs e) with
        | None => None
        | Some r' => Some (Build_col_eq (ceq_ctx e) l r')
        end
    end.

  (* CQL: simplify2(ctx, lhs, rhs).
       None                  not a definition (simplify2 returns false)
       Some (simp_ok (C', d)) the head is removed from C, d is recorded,
                             and every equation of C is rewritten, the
                             results kept once each (simplify2 returns
                             true)
       Some (simp_failed e)  CQL throws on the way *)
  Definition simplify2 (C : col) (c : ctx) (lhs rhs : tm)
    : option (simp_result (col * simp_defn)) :=
    match defn_of c lhs rhs with
    | None => None
    | Some (h, vars) =>
        Some
          (match col_remove h C with
           | None => simp_failed se_remove_value
           | Some C1 =>
               match all_some (map (rewrite_eq h vars rhs) (col_eqs C1)) with
               | None => simp_failed se_missing_arg
               | Some es =>
                   simp_ok (with_eqs C1 (dedupe_eqs es),
                            mk_simp_defn h vars rhs)
               end
           end)
    end.

  (* CQL: simplify1: the equations in order; each read left side first,
     then right side first; the first definition found is used. *)
  Fixpoint simplify1_in (C : col) (es : list ceq)
    : option (simp_result (col * simp_defn)) :=
    match es with
    | [] => None
    | e :: es' =>
        match simplify2 C (ceq_ctx e) (ceq_lhs e) (ceq_rhs e) with
        | Some r => Some r
        | None =>
            match simplify2 C (ceq_ctx e) (ceq_rhs e) (ceq_lhs e) with
            | Some r => Some r
            | None => simplify1_in C es'
            end
        end
    end.

  Definition simplify1 (C : col) : option (simp_result (col * simp_defn)) :=
    simplify1_in C (col_eqs C).

  (* CQL: while (simplify1()) {}, with a step limit: each step uses one
     unit, the last (finding nothing) too. The definitions are recorded
     in the order they are found. *)
  Fixpoint simplify_loop (fuel : nat) (C : col) (defs : list simp_defn)
    : simp_result (col * list simp_defn) :=
    match fuel with
    | O => simp_failed se_out_of_steps
    | S n =>
        match simplify1 C with
        | None => simp_ok (C, defs)
        | Some (simp_failed e) => simp_failed e
        | Some (simp_ok (C', d)) => simplify_loop n C' (defs ++ [d])
        end
    end.

  (* A step limit that is never reached: one more than the total size
     of the sides of the equations. Each step removes from the
     equations every occurrence of one head and brings in no new head,
     so there are at most as many steps as distinct heads in the
     equations. *)
  Definition simplify_fuel (C : col) : nat :=
    S (list_sum (map (fun e => term_size (ceq_lhs e) + term_size (ceq_rhs e))
                     (col_eqs C))).

  (* The simplifier's result: the simplified collage and the recorded
     definitions, in order.  CQL: the fields `simplified` and `list`. *)
  Record simp_out : Type := mk_simp_out {
    so_collage : col;
    so_defs    : list simp_defn
  }.

  (* CQL: new CollageSimplifier(in): the loop, then every equation
     whose two sides are the same term is dropped. *)
  Definition simplify (C : col) : simp_result simp_out :=
    match simplify_loop (simplify_fuel C) C [] with
    | simp_failed e => simp_failed e
    | simp_ok (C', defs) =>
        simp_ok (mk_simp_out
                   (with_eqs C'
                      (filter (fun e => negb (s_term_eqb (ceq_lhs e) (ceq_rhs e)))
                              (col_eqs C')))
                   defs)
    end.

  (* Rewrite a term about the original collage into a term about the
     simplified one.  CQL: the function `simp`: replaceHead once for
     each recorded definition, in the order recorded. *)
  Fixpoint simp_term (defs : list simp_defn) (t : tm) : simp_result tm :=
    match defs with
    | [] => simp_ok t
    | d :: defs' =>
        match replace_head (sd_head d) (sd_vars d) (sd_rhs d) t with
        | None => simp_failed se_missing_arg
        | Some t' => simp_term defs' t'
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* When it runs.  CQL: CqlProver's constructor, lines 65-87.         *)
  (* ---------------------------------------------------------------- *)

  (* shouldSimplify = col.eqs().size() < prover_simplify_max, except
     that CQL's prover = auto on a collage with no equations does not
     simplify (it goes to the free decider). *)
  Definition should_simplify (prover_is_auto : bool) (simplify_max : Z)
      (C : col) : bool :=
    match prover_is_auto, col_eqs C with
    | true, [] => false
    | _, _ => (Z.of_nat (List.length (col_eqs C)) <? simplify_max)%Z
    end.

  (* The collage the decider is built from (col_simpl) and the
     definitions the questions are rewritten with (fn): the simplifier's
     result, or the collage itself and no definitions (the identity). *)
  Definition simplify_for_prover (prover_is_auto : bool) (simplify_max : Z)
      (C : col) : simp_result simp_out :=
    if should_simplify prover_is_auto simplify_max C then simplify C
    else simp_ok (mk_simp_out C []).

  (* ---------------------------------------------------------------- *)
  (* Asking a question about the original collage.  CQL: KBtoDP.eq,   *)
  (* lines 48 (same term: equal), 52-53 (simp of both sides), 64 (the  *)
  (* rewritten sides are the same term: equal) and 70 (otherwise the   *)
  (* decider built on the simplified collage is asked). The reduction  *)
  (* of external values (lines 58-61), dealWithNew and the retry       *)
  (* (lines 66-78) are not here.                                        *)
  (* ---------------------------------------------------------------- *)

  Definition simp_wrap (defs : list simp_defn)
      (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
      : question_fn V Ty En Sym Fk Att Gen Sk Obj :=
    same_term_first V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (fun c lhs rhs =>
         match simp_term defs lhs with
         | simp_failed e => d_undecided (simp_error_reason e)
         | simp_ok lhs2 =>
             match simp_term defs rhs with
             | simp_failed e => d_undecided (simp_error_reason e)
             | simp_ok rhs2 =>
                 if s_term_eqb lhs2 rhs2 then d_equal else q c lhs2 rhs2
             end
         end).

  (* Build a decider on the simplified collage's theory and wrap it.
     CQL: CqlProver's constructor without the choice of `auto`, the
     triviality check and the external-value steps: simplification
     (lines 78-87), the decider built from col_simpl.toKB(), and
     new KBtoDP<>(js, fn, dpkb,...) (line 223). A failure of the
     simplifier is a refusal to build. *)
  Definition build_simplified
      (d : decider V Ty En Sym Fk Att Gen Sk Obj
                   (kb_theory V Ty En Sym Fk Att Gen Sk Obj))
      (fuel : nat) (prover_is_auto : bool) (simplify_max : Z) (C : col)
      : built V Ty En Sym Fk Att Gen Sk Obj :=
    match simplify_for_prover prover_is_auto simplify_max C with
    | simp_failed e => built_refused (simp_error_reason e)
    | simp_ok o =>
        match d fuel (col_to_kb (so_collage o)) with
        | built_ok q => built_ok (simp_wrap (so_defs o) q)
        | built_refused why => built_refused why
        end
    end.

End Simplify.

Arguments simp_defn V Ty Sym Fk Att Gen Sk Obj : clear implicits.
Arguments simp_out V Ty En Sym Fk Att Gen Sk Obj : clear implicits.

(* ------------------------------------------------------------------ *)
(* Statements only; proofs in Proofs/base_decide_simplify.v.           *)
(* ------------------------------------------------------------------ *)

(* The step limit `simplify` uses is never reached. *)
Definition simplify_enough_steps : Prop :=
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
         (C : collage V Ty En Sym Fk Att Gen Sk Obj),
    simplify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec C
    <> simp_failed se_out_of_steps.

(* The simplifier never asks to remove an external value. *)
Definition simplify_never_removes_value : Prop :=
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
         (C : collage V Ty En Sym Fk Att Gen Sk Obj),
    simplify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec C
    <> simp_failed se_remove_value.

(* A collage with no equations is left as it is, with no
   definitions. *)
Definition simplify_no_eqs : Prop :=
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
         (C : collage V Ty En Sym Fk Att Gen Sk Obj),
    col_eqs C = [] ->
    simplify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec C
    = simp_ok (mk_simp_out C []).

(* No equation of the simplified collage has two equal sides. *)
Definition simplify_no_trivial_eqs : Prop :=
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
         (C : collage V Ty En Sym Fk Att Gen Sk Obj)
         (o : simp_out V Ty En Sym Fk Att Gen Sk Obj)
         (e : col_eq V Ty En Sym Fk Att Gen Sk Obj),
    simplify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec C = simp_ok o ->
    In e (col_eqs (so_collage o)) ->
    ceq_lhs e <> ceq_rhs e.

(* Nothing is left to define: the simplifier finds no definition in the
   simplified collage. *)
Definition simplify_done : Prop :=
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
         (C : collage V Ty En Sym Fk Att Gen Sk Obj)
         (o : simp_out V Ty En Sym Fk Att Gen Sk Obj),
    simplify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec C = simp_ok o ->
    simplify1 V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec En_eq_dec (so_collage o) = None.

(* A removed head occurs in no equation of the simplified collage. *)
Definition simplify_removed_heads_gone : Prop :=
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
         (C : collage V Ty En Sym Fk Att Gen Sk Obj)
         (o : simp_out V Ty En Sym Fk Att Gen Sk Obj)
         (d : simp_defn V Ty Sym Fk Att Gen Sk Obj)
         (e : col_eq V Ty En Sym Fk Att Gen Sk Obj),
    simplify V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec C = simp_ok o ->
    In d (so_defs o) ->
    In e (col_eqs (so_collage o)) ->
    term_contains Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec (sd_head d) (ceq_lhs e) = false
    /\ term_contains Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                     Sk_eq_dec Obj_eq_dec (sd_head d) (ceq_rhs e) = false.
