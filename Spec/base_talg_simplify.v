(* Piece base-talg-simplify: CQL's simplification of the type algebra
   (TalgSimplifier.Step and its round loop), and the attribute cell
   values it gives (InitialAlgebra.att and sk, i.e. reprT0).
   Input: the type algebra of base_talg.v (its generators with their
   types and its equations, as a list) and the number of rounds
   (the option talg_reduction, default Integer.MAX_VALUE).
   One round walks the equations in the order of that list. For an
   instance, the order of its own equations is not fixed by the sources
   (CQL holds them in a set built by Collectors.toSet() and walks that
   set); talg_simplify_inst therefore takes that order as an argument
   (a permutation of the equations' positions) and refuses a list that
   is not one. An equation whose left side,
   after the definitions found so far are applied, is a generator still
   present and not occurring in the right side defines that generator
   as the right side; otherwise the same test is made with the sides
   swapped (only when the left side was not such a generator). A defined
   generator is removed and its definition substituted everywhere. If
   the round defined anything, every equation is rewritten with the
   definitions; an equation whose two sides become the same term is
   dropped, repeated equations are kept once, and an equation whose two
   sides become two different external values is a contradiction, which
   stops the work. Rounds go on until one defines nothing or the number
   of rounds is reached.
   The value of a cell (attribute att at row x) and of a labelled null
   is its definition when it was removed, and the generator itself
   when it remains.
   Every function computes. The work either gives the result or stops
   and says why.
   Not here: building the type algebra (base_talg.v); the
   require_consistency check on what remains (base-consistency);
   evaluation of external functions (js.reduce), which this slice does
   not have (base_typeside_ext.v); any claim that the result presents
   the same algebra.*)

From Stdlib Require Import List ZArith Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* CQL's default for the option talg_reduction: Integer.MAX_VALUE
   (CqlOptions.getDefault). *)
Definition ts_reduction_default : Z := 2147483647%Z.

Section TalgSimplify.

  Variables V Ty Sym Sk Att Obj : Type.

  (* Equality on everything a type-algebra term holds.  CQL: Term
     equality (identity of hash-consed terms, i.e. equals2), Chc and
     Pair equality on generators. *)
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation tgen := (talg_gen Sk Att).
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att Obj).

  (* Same term?  CQL: l.equals(r). *)
  Definition ts_term_eqb (t u : ttm) : bool :=
    Spec.base_talg.talg_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
      Sk_eq_dec Obj_eq_dec t u.

  (* Same generator?  CQL: Chc.equals. *)
  Definition ts_gen_eqb (x y : tgen) : bool :=
    if Spec.base_talg.talg_gen_eq_dec Att_eq_dec Sk_eq_dec x y then true
    else false.

  (* Same equation?  CQL: Pair.equals on (left, right), as used by the
     THashSet the equations go into after a round. *)
  Definition ts_eq_eqb (e f : ttm * ttm) : bool :=
    andb (ts_term_eqb (fst e) (fst f)) (ts_term_eqb (snd e) (snd f)).

  (* ---------------------------------------------------------------- *)
  (* The definitions found so far.  CQL: the map subst, from the head  *)
  (* of a removed generator to the term it was replaced by.            *)
  (* ---------------------------------------------------------------- *)

  Definition ts_subst : Type := list (tgen * ttm).

  (* The definition of y, if any.  CQL: subst.get(Head.SkHead(y)). *)
  Fixpoint ts_lookup (s : ts_subst) (y : tgen) : option ttm :=
    match s with
    | [] => None
    | (z, t) :: s' => if ts_gen_eqb y z then Some t else ts_lookup s' y
    end.

  (* Apply the definitions once.  CQL: simpl(t) = t.replaceHead(subst,
     null): every generator with a definition is replaced by it (the
     definition itself is not rewritten again), everything else is
     rebuilt from its rewritten arguments. A type-algebra term has no
     attributes, foreign keys or instance generators. *)
  Fixpoint ts_simpl (s : ts_subst) (t : ttm) {struct t} : ttm :=
    match t with
    | t_var v => t_var v
    | t_sym f args => t_sym f (map (ts_simpl s) args)
    | t_sk y => match ts_lookup s y with Some r => r | None => t_sk y end
    | t_obj o ty => t_obj o ty
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    end.

  (* Replace the generator y by r everywhere.  CQL: t.replaceHead(hSk,
     EMPTY_LIST, replacer). *)
  Fixpoint ts_replace (y : tgen) (r : ttm) (t : ttm) {struct t} : ttm :=
    match t with
    | t_var v => t_var v
    | t_sym f args => t_sym f (map (ts_replace y r) args)
    | t_sk z => if ts_gen_eqb z y then r else t_sk z
    | t_obj o ty => t_obj o ty
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    end.

  (* Does the generator y occur in t?  CQL: t.contains(Head.SkHead(y)). *)
  Fixpoint ts_occurs (y : tgen) (t : ttm) {struct t} : bool :=
    match t with
    | t_var _ => false
    | t_sym _ args => existsb (ts_occurs y) args
    | t_sk z => ts_gen_eqb z y
    | t_obj _ _ => false
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    end.

  (* Record that y is defined as r.  CQL: compose(y, r): every existing
     definition has y replaced by r, then y |-> r is added. *)
  Definition ts_compose (s : ts_subst) (y : tgen) (r : ttm) : ts_subst :=
    map (fun p => (fst p, ts_replace y r (snd p))) s ++ [(y, r)].

  (* Is y still a generator?  CQL: out.sks.containsKey(y). *)
  Definition ts_mem (y : tgen) (sks : list (tgen * Ty)) : bool :=
    existsb (fun p => ts_gen_eqb y (fst p)) sks.

  (* Remove the generator y.  CQL: out.sks.remove(y). *)
  Definition ts_remove (y : tgen) (sks : list (tgen * Ty)) : list (tgen * Ty) :=
    filter (fun p => negb (ts_gen_eqb y (fst p))) sks.

  (* ---------------------------------------------------------------- *)
  (* One round.                                                        *)
  (* ---------------------------------------------------------------- *)

  (* Does the equation define a generator?  CQL: talg_h(eq). The state
     is the generators still present and the definitions so far; both
     change when the equation defines a generator. The left side is
     tried first; when it is a present generator the right side is not
     tried, even if the left one occurs in the right side. *)
  Definition ts_define (st : list (tgen * Ty) * ts_subst) (e : ttm * ttm)
      : bool * (list (tgen * Ty) * ts_subst) :=
    let sks := fst st in
    let s := snd st in
    let l := ts_simpl s (fst e) in
    let r := ts_simpl s (snd e) in
    let try_right :=
      match r with
      | t_sk y =>
          if andb (ts_mem y sks) (negb (ts_occurs y l))
          then (true, (ts_remove y sks, ts_compose s y l))
          else (false, st)
      | _ => (false, st)
      end in
    match l with
    | t_sk y =>
        if ts_mem y sks then
          if ts_occurs y r then (false, st)
          else (true, (ts_remove y sks, ts_compose s y r))
        else try_right
    | _ => try_right
    end.

  (* Every equation in order, the state carried along; true when any of
     them defined a generator.  CQL: talg_h1 (b = talg_h(eq) | b, so no
     equation is skipped). *)
  Fixpoint ts_define_all (st : list (tgen * Ty) * ts_subst) (eqs : list (ttm * ttm))
      : bool * (list (tgen * Ty) * ts_subst) :=
    match eqs with
    | [] => (false, st)
    | e :: es =>
        let (b1, st1) := ts_define st e in
        let (b2, st2) := ts_define_all st1 es in
        (orb b1 b2, st2)
    end.

  (* Rewrite one equation with the definitions.  CQL: fn(x, errs).
       ts_drop          the two sides become the same term
       ts_keep l r      keep (l, r)
       ts_clash l r     the two sides become two different external
                        values: a contradiction (CQL still returns the
                        pair, then throws after the round)
     CQL also compares js.reduce of the two sides; with no external
     functions js.reduce gives back its argument, so that comparison is
     the first one again. *)
  Inductive ts_rewritten : Type :=
  | ts_drop
  | ts_keep (l r : ttm)
  | ts_clash (l r : ttm).

  Definition ts_rewrite (s : ts_subst) (e : ttm * ttm) : ts_rewritten :=
    let l := ts_simpl s (fst e) in
    let r := ts_simpl s (snd e) in
    if ts_term_eqb l r then ts_drop
    else
      match l, r with
      | t_obj _ _, t_obj _ _ => ts_clash l r
      | _, _ => ts_keep l r
      end.

  (* Add an equation unless it is already there.  CQL: THashSet.add. *)
  Definition ts_add (e : ttm * ttm) (acc : list (ttm * ttm)) : list (ttm * ttm) :=
    if existsb (ts_eq_eqb e) acc then acc else acc ++ [e].

  (* Rewrite every equation in order: the equations kept (each once, in
     the order first met), and the contradictions found. *)
  Fixpoint ts_rewrite_all (s : ts_subst) (eqs : list (ttm * ttm))
      (kept : list (ttm * ttm)) (clashes : list (ttm * ttm))
      : list (ttm * ttm) * list (ttm * ttm) :=
    match eqs with
    | [] => (kept, clashes)
    | e :: es =>
        match ts_rewrite s e with
        | ts_drop => ts_rewrite_all s es kept clashes
        | ts_keep l r => ts_rewrite_all s es (ts_add (l, r) kept) clashes
        | ts_clash l r =>
            ts_rewrite_all s es (ts_add (l, r) kept) (clashes ++ [(l, r)])
        end
    end.

  (* What a round gives.  CQL: new Step(previous step).
       ts_same              nothing was defined (changed = false); the
                            type algebra and the definitions stay
       ts_changed A' s'     something was defined: the new type algebra
                            and definitions
       ts_contra cs         something was defined and the rewritten
                            equations hold contradictions cs (CQL throws
                            "Contradictions:...") *)
  Inductive ts_round_result : Type :=
  | ts_same
  | ts_changed (A' : ta) (s' : ts_subst)
  | ts_contra (cs : list (ttm * ttm)).

  Definition ts_round (A : ta) (s : ts_subst) : ts_round_result :=
    let (changed, st) := ts_define_all (talg_sks A, s) (talg_eqs A) in
    if changed then
      let (kept, clashes) := ts_rewrite_all (snd st) (talg_eqs A) [] [] in
      match clashes with
      | [] => ts_changed (mk_talg (fst st) kept) (snd st)
      | _ :: _ => ts_contra clashes
      end
    else ts_same.

  (* ---------------------------------------------------------------- *)
  (* The rounds.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* The result: the type algebra that remains (generators not defined,
     and the rewritten equations), and the definitions.  CQL: talg.out
     and subst. *)
  Record ts_result : Type := mk_ts_result {
    ts_talg : ta;
    ts_defs : ts_subst
  }.

  (* Why the simplification stopped.
       ts_contradiction cs  a round produced contradictions cs (CQL:
                            "Contradictions: " and one line a = b each)
       ts_out_of_fuel       more rounds were allowed but the count given
                            to ts_rounds ran out; talg_simplify gives a
                            count one more than the number of generators,
                            which is never reached (see
                            talg_simplify_never_out_of_fuel) *)
  Inductive ts_stop : Type :=
  | ts_contradiction (cs : list (ttm * ttm))
  | ts_out_of_fuel.

  Inductive ts_run : Type :=
  | ts_ok (R : ts_result)
  | ts_fail (why : ts_stop).

  (* At most `remaining` more rounds (CQL: for (i = 0; i < reduce; i++)),
     stopping after the first round that defines nothing (CQL: if
     (!talg.changed) return). `fuel` bounds the recursion. *)
  Fixpoint ts_rounds (fuel : nat) (remaining : Z) (A : ta) (s : ts_subst) : ts_run :=
    if Z.leb remaining 0 then ts_ok (mk_ts_result A s)
    else
      match fuel with
      | O => ts_fail ts_out_of_fuel
      | S fuel' =>
          match ts_round A s with
          | ts_same => ts_ok (mk_ts_result A s)
          | ts_contra cs => ts_fail (ts_contradiction cs)
          | ts_changed A' s' => ts_rounds fuel' (Z.pred remaining) A' s'
          end
      end.

  (* Simplify the type algebra A with at most `reduction` rounds (the
     value of talg_reduction; zero or less: no round).  CQL: the
     TalgSimplifier constructor after talg_h0, starting from no
     definitions. The first round walks A's equations in the order of
     its list (CQL: the LinkedList eqsNoDefns built by talg_h0). Each round that defines something removes a generator,
     so one more round than there are generators is always enough. *)
  Definition talg_simplify (A : ta) (reduction : Z) : ts_run :=
    ts_rounds (S (length (talg_sks A))) reduction A [].

  (* ---------------------------------------------------------------- *)
  (* Values.  CQL: reprT0(y) = talg.simpl(Term.Sk(y)) (js.reduce gives *)
  (* back its argument with no external functions).                   *)
  (* ---------------------------------------------------------------- *)

  (* The value of generator y: its definition when it was removed, y
     itself when it remains, None when it is neither (not a generator
     of the type algebra simplified). *)
  Definition ts_value (R : ts_result) (y : tgen) : option ttm :=
    match ts_lookup (ts_defs R) y with
    | Some t => Some t
    | None => if ts_mem y (talg_sks (ts_talg R)) then Some (t_sk y) else None
    end.

  (* The cell of attribute a at row x.  CQL: att(a, x). *)
  Definition ts_att_value (R : ts_result) (x : nat) (a : Att) : option ttm :=
    ts_value R (inr (x, a)).

  (* The value of the labelled null s.  CQL: sk(s). *)
  Definition ts_sk_value (R : ts_result) (s : Sk) : option ttm :=
    ts_value R (inl s).

End TalgSimplify.

Arguments ts_term_eqb {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec Sym_eq_dec
  Att_eq_dec Sk_eq_dec Obj_eq_dec t u.
Arguments ts_gen_eqb {Sk Att} Att_eq_dec Sk_eq_dec x y.
Arguments ts_eq_eqb {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec Sym_eq_dec
  Att_eq_dec Sk_eq_dec Obj_eq_dec e f.
Arguments ts_subst V Ty Sym Sk Att Obj : clear implicits.
Arguments ts_lookup {V Ty Sym Sk Att Obj} Att_eq_dec Sk_eq_dec s y.
Arguments ts_simpl {V Ty Sym Sk Att Obj} Att_eq_dec Sk_eq_dec s t.
Arguments ts_replace {V Ty Sym Sk Att Obj} Att_eq_dec Sk_eq_dec y r t.
Arguments ts_occurs {V Ty Sym Sk Att Obj} Att_eq_dec Sk_eq_dec y t.
Arguments ts_compose {V Ty Sym Sk Att Obj} Att_eq_dec Sk_eq_dec s y r.
Arguments ts_mem {Ty Sk Att} Att_eq_dec Sk_eq_dec y sks.
Arguments ts_remove {Ty Sk Att} Att_eq_dec Sk_eq_dec y sks.
Arguments ts_define {V Ty Sym Sk Att Obj} Att_eq_dec Sk_eq_dec st e.
Arguments ts_define_all {V Ty Sym Sk Att Obj} Att_eq_dec Sk_eq_dec st eqs.
Arguments ts_rewritten V Ty Sym Sk Att Obj : clear implicits.
Arguments ts_drop {V Ty Sym Sk Att Obj}.
Arguments ts_keep {V Ty Sym Sk Att Obj} l r.
Arguments ts_clash {V Ty Sym Sk Att Obj} l r.
Arguments ts_rewrite {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec Sym_eq_dec
  Att_eq_dec Sk_eq_dec Obj_eq_dec s e.
Arguments ts_add {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec Sym_eq_dec
  Att_eq_dec Sk_eq_dec Obj_eq_dec e acc.
Arguments ts_rewrite_all {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec Sym_eq_dec
  Att_eq_dec Sk_eq_dec Obj_eq_dec s eqs kept clashes.
Arguments ts_round_result V Ty Sym Sk Att Obj : clear implicits.
Arguments ts_same {V Ty Sym Sk Att Obj}.
Arguments ts_changed {V Ty Sym Sk Att Obj} A' s'.
Arguments ts_contra {V Ty Sym Sk Att Obj} cs.
Arguments ts_round {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec Sym_eq_dec
  Att_eq_dec Sk_eq_dec Obj_eq_dec A s.
Arguments ts_result V Ty Sym Sk Att Obj : clear implicits.
Arguments mk_ts_result {V Ty Sym Sk Att Obj} ts_talg ts_defs.
Arguments ts_talg {V Ty Sym Sk Att Obj} _.
Arguments ts_defs {V Ty Sym Sk Att Obj} _.
Arguments ts_stop V Ty Sym Sk Att Obj : clear implicits.
Arguments ts_contradiction {V Ty Sym Sk Att Obj} cs.
Arguments ts_out_of_fuel {V Ty Sym Sk Att Obj}.
Arguments ts_run V Ty Sym Sk Att Obj : clear implicits.
Arguments ts_ok {V Ty Sym Sk Att Obj} R.
Arguments ts_fail {V Ty Sym Sk Att Obj} why.
Arguments ts_rounds {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec Sym_eq_dec
  Att_eq_dec Sk_eq_dec Obj_eq_dec fuel remaining A s.
Arguments talg_simplify {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec Sym_eq_dec
  Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction.
Arguments ts_value {V Ty Sym Sk Att Obj} Att_eq_dec Sk_eq_dec R y.
Arguments ts_att_value {V Ty Sym Sk Att Obj} Att_eq_dec Sk_eq_dec R x a.
Arguments ts_sk_value {V Ty Sym Sk Att Obj} Att_eq_dec Sk_eq_dec R s.

(* ------------------------------------------------------------------ *)
(* From an instance presentation: put its equations in the order     *)
(* given, saturate, build the type algebra, simplify.                 *)
(* CQL: InstExpRaw.eval0 adding the equations to the collage, then   *)
(* InitialAlgebra's constructor, `while                               *)
(* (saturate1(col));` then `new TalgSimplifier<>(this,                *)
(* col.eqsAsPairs().iterator(), col.sks(), (Integer)                  *)
(* ops.getOrDefault(CqlOption.talg_reduction))`.                      *)
(* ------------------------------------------------------------------ *)

(* The order of an instance's own equations.  CQL reads them into a
   set (InstExpRaw: this.eqs = LocStr.proj2(eqs), which collects with
   Collectors.toSet()) and adds them to the collage in that set's
   iteration order; no source fixes that order.  Here the order is an
   argument: `order` lists positions in the written list, each once,
   and the equations are taken in that order.  ts_reorder gives None
   when `order` is not a permutation of 0.. n-1. *)

(* The elements at the given positions, in that order; None when a
   position is past the end. *)
Fixpoint ts_pick {X : Type} (es : list X) (order : list nat) : option (list X) :=
  match order with
  | [] => Some []
  | i :: o =>
      match nth_error es i, ts_pick es o with
      | Some e, Some r => Some (e :: r)
      | _, _ => None
      end
  end.

(* Is `order` a permutation of 0.. n-1?  It has length n and every
   position below n occurs in it. *)
Definition ts_is_order (n : nat) (order : list nat) : bool :=
  andb (Nat.eqb (length order) n)
       (forallb (fun i => existsb (Nat.eqb i) order) (seq 0 n)).

Definition ts_reorder {X : Type} (order : list nat) (es : list X) : option (list X) :=
  if ts_is_order (length es) order then ts_pick es order else None.

(* The written order: positions 0.. n-1. *)
Definition ts_written_order {X : Type} (es : list X) : list nat :=
  seq 0 (length es).

(* Why it stopped: `order` is not a permutation of the instance's
   equations, building the type algebra stopped (base_talg.v, including
   saturation), or the simplification stopped. *)
Inductive tsi_run (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type :=
| tsi_ok (R : ts_result V Ty Sym Sk Att Obj)
| tsi_bad_order (order : list nat)
| tsi_talg_stop (why : talg_stop V Ty En Sym Fk Att Gen Sk Obj)
| tsi_simp_stop (why : ts_stop V Ty Sym Sk Att Obj).

Arguments tsi_ok {V Ty En Sym Fk Att Gen Sk Obj} R.
Arguments tsi_bad_order {V Ty En Sym Fk Att Gen Sk Obj} order.
Arguments tsi_talg_stop {V Ty En Sym Fk Att Gen Sk Obj} why.
Arguments tsi_simp_stop {V Ty En Sym Fk Att Gen Sk Obj} why.

(* The instance with its equations taken in the order `order`. The
   schema, generators and labelled nulls are unchanged. *)
Definition ts_inst_in_order {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (order : list nat) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : option (inst_pres V Ty En Sym Fk Att Gen Sk Obj) :=
  match ts_reorder order (inst_eqs I) with
  | None => None
  | Some es => Some (Build_inst_pres (inst_sch I) (inst_gens I) (inst_sks I) es)
  end.

Definition talg_simplify_inst {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (d : decider V Ty En Sym Fk Att Gen Sk Obj
           (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (order : list nat) (reduction : Z)
    : tsi_run V Ty En Sym Fk Att Gen Sk Obj :=
  match ts_inst_in_order order I with
  | None => tsi_bad_order order
  | Some I' =>
      match talg_inst V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I' with
      | ta_stop why => tsi_talg_stop why
      | ta_ok A =>
          match talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
                  Obj_eq_dec A reduction with
          | ts_ok R => tsi_ok R
          | ts_fail why => tsi_simp_stop why
          end
      end
  end.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_talg_simplify.v). Statements only.    *)
(* ------------------------------------------------------------------ *)

(* The bound on rounds that talg_simplify gives is never reached: it
   never stops for lack of fuel. *)
Definition talg_simplify_never_out_of_fuel : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (A : talg V Ty Sym Sk Att Obj) (reduction : Z),
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec A reduction <> ts_fail ts_out_of_fuel.

(* With talg_reduction zero or less, no round runs: the type algebra is
   returned as it is, with no definitions, so every value is the
   generator itself (base_talg.v's values). *)
Definition talg_simplify_no_rounds : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (A : talg V Ty Sym Sk Att Obj) (reduction : Z),
    (reduction <= 0)%Z ->
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec A reduction = ts_ok (mk_ts_result A []).

(* Every generator of the input either remains or was given a
   definition, and nothing else does. *)
Definition talg_simplify_partition : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (A : talg V Ty Sym Sk Att Obj) (reduction : Z)
         (R : ts_result V Ty Sym Sk Att Obj) (y : talg_gen Sk Att),
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec A reduction = ts_ok R ->
    (ts_mem Att_eq_dec Sk_eq_dec y (talg_sks A) = true
     <-> (ts_mem Att_eq_dec Sk_eq_dec y (talg_sks (ts_talg R)) = true
          \/ ts_lookup Att_eq_dec Sk_eq_dec (ts_defs R) y <> None)).

(* A generator that was given a definition is gone: it is no longer a
   generator, it occurs in no remaining equation, and it occurs in no
   value (no cell shows a removed null). *)
Definition talg_simplify_removed_gone : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (A : talg V Ty Sym Sk Att Obj) (reduction : Z)
         (R : ts_result V Ty Sym Sk Att Obj) (y : talg_gen Sk Att),
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec A reduction = ts_ok R ->
    ts_lookup Att_eq_dec Sk_eq_dec (ts_defs R) y <> None ->
    ts_mem Att_eq_dec Sk_eq_dec y (talg_sks (ts_talg R)) = false
    /\ (forall l r, In (l, r) (talg_eqs (ts_talg R)) ->
          ts_occurs Att_eq_dec Sk_eq_dec y l = false
          /\ ts_occurs Att_eq_dec Sk_eq_dec y r = false)
    /\ (forall (z : talg_gen Sk Att) (t : talg_term V Ty Sym Sk Att Obj),
          ts_value Att_eq_dec Sk_eq_dec R z = Some t ->
          ts_occurs Att_eq_dec Sk_eq_dec y t = false).

(* The order argument accepts exactly the permutations: when it is
   accepted, the equations are a rearrangement of the written ones; and
   the written order is accepted and changes nothing. *)
Definition ts_reorder_perm : Prop :=
  forall (X : Type) (order : list nat) (es es' : list X),
    ts_reorder order es = Some es' -> Permutation es es'.

Definition ts_reorder_written : Prop :=
  forall (X : Type) (es : list X),
    ts_reorder (ts_written_order es) es = Some es.

(* Every rearrangement of the equations is reachable by some order. *)
Definition ts_reorder_complete : Prop :=
  forall (X : Type) (es es' : list X),
    Permutation es es' -> exists order, ts_reorder order es = Some es'.
