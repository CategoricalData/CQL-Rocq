(* Piece base-decide-completion-cp: rewriting with a rule set, its
   critical pairs, the critical pair lemma and Newman's lemma.
   A rule is a context and two terms, the shape of an equation of a
   theory (kb_eq of Spec.base_decide_free), read from left to right.
   Here: one-sided matching (CQL KBUnifier.findSubst); the rewrite
   relation of a rule set on the terms of Spec.base_term, with
   substitution Spec.base_decide_sound.tm_subst; a computable rewrite
   step and a step-limited normal form; the critical pairs of a rule
   set, from the unifier of Spec.base_decide_completion_unify (CQL
   KBExp.cp); a checker that accepts a rule set when every rule
   decreases in a given order and every critical pair joins. Then the
   facts that tie them together: the critical pair lemma, Newman's
   lemma, unique normal forms; and the two facts a decider built on
   rewriting needs: a rewrite step is a provable equality when every
   rule is one (Spec.base_decide_sound.provable), and once the checker
   accepts, two terms with different normal forms are not provable
   equal.
   Termination is not computed here: the order is passed in, and what
   it must satisfy is a premise.
   Sources: CQL KBExp.java, KBUnifier.java, LPOUKB.java,
   ProgramProver.java, KB.cql; paper 10-impl.tex; the specs base_term,
   base_decide_free, base_decide_sound, base_decide_monoidal and
   base_decide_completion_unify.*)

From Stdlib Require Import List Relations.Relation_Operators.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.
From CqlCoq Require Import Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong.
From CqlCoq Require Import Spec.base_decide_sound.
From CqlCoq Require Import Spec.base_decide_completion_unify.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* The checker's answer. *)
Inductive cp_verdict : Type :=
| cv_accepted       (* every rule decreases and every critical pair joins *)
| cv_rejected       (* a rule does not decrease, or a critical pair does
                       not join *)
| cv_out_of_steps.  (* the step limit ran out first *)

Section Rewriting.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  (* ---------------------------------------------------------------- *)
  (* Rules.                                                            *)
  (* ---------------------------------------------------------------- *)

  (* A rule (c, l, r): the context c of its variables, the left side l
     and the right side r; it rewrites an instance of l to the same
     instance of r. The same shape as an equation of a theory
     (kb_eq: CQL's Triple<Map<V, T>, KBExp, KBExp>, as ProgramProver
     reads kb.eqs). *)
  Definition cp_rule : Type := (dp_ctx V Ty En * tm * tm)%type.

  Definition cp_same (s t : tm) : bool :=
    Spec.base_term.term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec s t.

  (* ---------------------------------------------------------------- *)
  (* Matching (CQL KBUnifier.findSubst0).                              *)
  (* ---------------------------------------------------------------- *)

  (* Match the pattern p against the term t, extending the bindings
     acc: a variable of p not yet bound is bound to t; a variable
     already bound must be bound to a term equal to t; a non-variable
     pattern needs the same head as t and the same number of
     arguments, and the arguments are matched in order, left to right.
     A variable of t is only ever matched by a variable of p. None
     when there is no match. *)
  Fixpoint cp_match_acc (p t : tm)
      (acc : Spec.base_decide_completion_unify.un_bindings V Ty Sym Fk Att
               Gen Sk Obj) {struct p}
      : option (Spec.base_decide_completion_unify.un_bindings V Ty Sym Fk
                  Att Gen Sk Obj) :=
    match p, t with
    | t_var x, _ =>
        match Spec.base_decide_completion_unify.un_lookup V_eq_dec x acc with
        | Some u => if cp_same u t then Some acc else None
        | None => Some ((x, t) :: acc)
        end
    | t_sym f ps, t_sym g ts =>
        if Sym_eq_dec f g then
          (fix go (ps ts : list tm)
               (acc : Spec.base_decide_completion_unify.un_bindings V Ty Sym
                        Fk Att Gen Sk Obj) {struct ps}
             : option (Spec.base_decide_completion_unify.un_bindings V Ty
                         Sym Fk Att Gen Sk Obj) :=
             match ps, ts with
             | [], [] => Some acc
             | p1 :: ps', t1 :: ts' =>
                 match cp_match_acc p1 t1 acc with
                 | Some acc' => go ps' ts' acc'
                 | None => None
                 end
             | _, _ => None
             end) ps ts acc
        else None
    | t_att a p', t_att b t' =>
        if Att_eq_dec a b then cp_match_acc p' t' acc else None
    | t_fk k p', t_fk k' t' =>
        if Fk_eq_dec k k' then cp_match_acc p' t' acc else None
    | t_gen g, t_gen h => if Gen_eq_dec g h then Some acc else None
    | t_sk s, t_sk s' => if Sk_eq_dec s s' then Some acc else None
    | t_obj o ty, t_obj o' ty' =>
        if Ty_eq_dec ty ty' then (if Obj_eq_dec o o' then Some acc else None)
        else None
    | _, _ => None
    end.

  (* Match p against t from no bindings (CQL findSubst). The bindings
     are applied with Spec.base_decide_completion_unify.un_subst_of: a
     variable with no binding stays as it is. *)
  Definition cp_match (p t : tm)
      : option (Spec.base_decide_completion_unify.un_bindings V Ty Sym Fk
                  Att Gen Sk Obj) :=
    cp_match_acc p t [].

  (* ---------------------------------------------------------------- *)
  (* The rewrite relation of a rule set.                               *)
  (* ---------------------------------------------------------------- *)

  (* t rewrites to t' in one step by R: an instance l[sigma] of the left
     side of a rule of R, at the root or at one argument position of a
     function symbol, attribute or foreign key, any number of layers
     down, is replaced by r[sigma]. The rule's context plays no part
     in the relation; what it must satisfy for a step to be a provable
     equality is a premise of cp_step_sound below. *)
  Inductive cp_step (R : list cp_rule) : tm -> tm -> Prop :=
  | cs_root (c : dp_ctx V Ty En) (l r : tm) (sigma : V -> tm) :
      In (c, l, r) R ->
      cp_step R (Spec.base_decide_sound.tm_subst sigma l)
                (Spec.base_decide_sound.tm_subst sigma r)
  | cs_sym (f : Sym) (pre post : list tm) (u u' : tm) :
      cp_step R u u' ->
      cp_step R (t_sym f (pre ++ u :: post)) (t_sym f (pre ++ u' :: post))
  | cs_att (a : Att) (u u' : tm) :
      cp_step R u u' -> cp_step R (t_att a u) (t_att a u')
  | cs_fk (k : Fk) (u u' : tm) :
      cp_step R u u' -> cp_step R (t_fk k u) (t_fk k u').

  (* Zero or more steps. *)
  Definition cp_steps (R : list cp_rule) : tm -> tm -> Prop :=
    clos_refl_trans tm (cp_step R).

  (* Convertibility: the equivalence relation the steps generate. *)
  Definition cp_conv (R : list cp_rule) : tm -> tm -> Prop :=
    clos_refl_sym_trans tm (cp_step R).

  (* t is a normal form: no step leaves it. *)
  Definition cp_normal (R : list cp_rule) (t : tm) : Prop :=
    forall t' : tm, ~ cp_step R t t'.

  (* a and b join: both reach one term. *)
  Definition cp_joinable (R : list cp_rule) (a b : tm) : Prop :=
    exists d : tm, cp_steps R a d /\ cp_steps R b d.

  (* No infinite chain of steps. *)
  Definition cp_terminating (R : list cp_rule) : Prop :=
    well_founded (fun u v : tm => cp_step R v u).

  (* Two one-step results of one term join. *)
  Definition cp_locally_confluent (R : list cp_rule) : Prop :=
    forall t a b : tm, cp_step R t a -> cp_step R t b -> cp_joinable R a b.

  (* Two results of any number of steps from one term join. *)
  Definition cp_confluent (R : list cp_rule) : Prop :=
    forall t a b : tm, cp_steps R t a -> cp_steps R t b -> cp_joinable R a b.

  (* A term reaches at most one normal form. *)
  Definition cp_unique_normal_forms (R : list cp_rule) : Prop :=
    forall t u v : tm,
      cp_steps R t u -> cp_steps R t v -> cp_normal R u -> cp_normal R v ->
      u = v.

  (* ---------------------------------------------------------------- *)
  (* Computing a step and a normal form.                               *)
  (* ---------------------------------------------------------------- *)

  (* A step at the root by the first rule of R, in list order, whose
     left side matches t. None when no rule matches at the root. *)
  Fixpoint cp_rewrite_root (R : list cp_rule) (t : tm) : option tm :=
    match R with
    | [] => None
    | (_, l, r) :: R' =>
        match cp_match l t with
        | Some b =>
            Some (Spec.base_decide_sound.tm_subst
                    (Spec.base_decide_completion_unify.un_subst_of V_eq_dec b)
                    r)
        | None => cp_rewrite_root R' t
        end
    end.

  (* One step, innermost first: the arguments, leftmost first, and only
     when no argument can step, the root (CQL step: arguments first,
     then the root). None exactly when t is a normal form. *)
  Fixpoint cp_rewrite1 (R : list cp_rule) (t : tm) {struct t} : option tm :=
    match t with
    | t_sym f args =>
        match (fix go (ts : list tm) : option (list tm) :=
                 match ts with
                 | [] => None
                 | u :: ts' =>
                     match cp_rewrite1 R u with
                     | Some u' => Some (u' :: ts')
                     | None =>
                         match go ts' with
                         | Some ts'' => Some (u :: ts'')
                         | None => None
                         end
                     end
                 end) args with
        | Some args' => Some (t_sym f args')
        | None => cp_rewrite_root R t
        end
    | t_att a u =>
        match cp_rewrite1 R u with
        | Some u' => Some (t_att a u')
        | None => cp_rewrite_root R t
        end
    | t_fk k u =>
        match cp_rewrite1 R u with
        | Some u' => Some (t_fk k u')
        | None => cp_rewrite_root R t
        end
    | _ => cp_rewrite_root R t
    end.

  (* The normal form of t, each step costing one unit of the step
     limit: Some (normal form, steps left), or None when the limit ran
     out before a normal form was reached. *)
  Fixpoint cp_nf (fuel : nat) (R : list cp_rule) (t : tm)
      : option (tm * nat) :=
    match cp_rewrite1 R t with
    | None => Some (t, fuel)
    | Some t' =>
        match fuel with
        | O => None
        | S f => cp_nf f R t'
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* Critical pairs (CQL KBExp.cp).                                    *)
  (* ---------------------------------------------------------------- *)

  (* Every non-variable subterm of t, the root included, with the
     function that puts a term in its place. *)
  Fixpoint cp_subterms (t : tm) {struct t} : list (tm * (tm -> tm)) :=
    match t with
    | t_var _ => []
    | t_sym f args =>
        (t, fun w => w)
        :: (fix go (pre ts : list tm) {struct ts}
              : list (tm * (tm -> tm)) :=
              match ts with
              | [] => []
              | u :: ts' =>
                  map (fun p => (fst p, fun w => t_sym f (pre ++ snd p w :: ts')))
                      (cp_subterms u)
                  ++ go (pre ++ [u]) ts'
              end) [] args
    | t_att a u =>
        (t, fun w => w)
        :: map (fun p => (fst p, fun w => t_att a (snd p w))) (cp_subterms u)
    | t_fk k u =>
        (t, fun w => w)
        :: map (fun p => (fst p, fun w => t_fk k (snd p w))) (cp_subterms u)
    | t_gen _ | t_sk _ | t_obj _ _ => [(t, fun w => w)]
    end.

  (* Rename the variables of a term by ren. *)
  Definition cp_rename (ren : V -> V) (t : tm) : tm :=
    Spec.base_decide_sound.tm_subst (fun x => t_var (ren x)) t.

  (* The overlaps of the left side l2 of a second rule (already renamed)
     on the listed subterms of the left side of a first rule with right
     side r1: where the subterm s and l2 have a most general unifier
     sigma, the pair (r1[sigma], l1 with s replaced by r2, under sigma).
     None when the unifier ran out of steps. *)
  Fixpoint cp_overlaps_at (r1 l2 r2 : tm) (ss : list (tm * (tm -> tm)))
      : option (list (tm * tm)) :=
    match ss with
    | [] => Some []
    | (s, k) :: ss' =>
        match Spec.base_decide_completion_unify.unify V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec s l2 with
        | Spec.base_decide_completion_unify.ur_mgu b =>
            match cp_overlaps_at r1 l2 r2 ss' with
            | Some ps =>
                Some ((Spec.base_decide_completion_unify.un_apply V_eq_dec b r1,
                       Spec.base_decide_completion_unify.un_apply V_eq_dec b (k r2))
                      :: ps)
            | None => None
            end
        | Spec.base_decide_completion_unify.ur_none =>
            cp_overlaps_at r1 l2 r2 ss'
        | Spec.base_decide_completion_unify.ur_out_of_steps => None
        end
    end.

  (* The critical pairs of rule p (outer) with rule q (inner, its
     variables renamed by ren): q's left side overlapping p's left side
     at every non-variable position, the root included. *)
  Definition cp_overlaps (ren : V -> V) (p q : cp_rule)
      : option (list (tm * tm)) :=
    let '(_, l1, r1) := p in
    let '(_, l2, r2) := q in
    cp_overlaps_at r1 (cp_rename ren l2) (cp_rename ren r2) (cp_subterms l1).

  (* Join a list of partial results: None if any is None. *)
  Fixpoint cp_collect (xs : list (option (list (tm * tm))))
      : option (list (tm * tm)) :=
    match xs with
    | [] => Some []
    | None :: _ => None
    | Some ps :: xs' =>
        match cp_collect xs' with
        | Some qs => Some (ps ++ qs)
        | None => None
        end
    end.

  (* The critical pairs of a rule set: every ordered pair of rules, a
     rule with itself included. None when the unifier ran out of
     steps. *)
  Definition cp_critical_pairs (ren : V -> V) (R : list cp_rule)
      : option (list (tm * tm)) :=
    cp_collect (flat_map (fun p => map (fun q => cp_overlaps ren p q) R) R).

  (* ---------------------------------------------------------------- *)
  (* The checker (the pattern of base_decide_monoidal's mn_check).     *)
  (* ---------------------------------------------------------------- *)

  (* Every pair joins (its two normal forms are the same term): Some
     true; one does not: Some false; the step limit ran out: None. One
     step limit is shared by all the normal forms computed. *)
  Fixpoint cp_all_join (R : list cp_rule) (fuel : nat)
      (cps : list (tm * tm)) : option bool :=
    match cps with
    | [] => Some true
    | (u, v) :: cps' =>
        match cp_nf fuel R u with
        | None => None
        | Some (u', f1) =>
            match cp_nf f1 R v with
            | None => None
            | Some (v', f2) =>
                if cp_same u' v' then cp_all_join R f2 cps' else Some false
            end
        end
    end.

  (* Every rule decreases in the order gt: gt l r for every rule. *)
  Definition cp_decreasing (gt : tm -> tm -> bool) (R : list cp_rule)
      : bool :=
    forallb (fun p => let '(_, l, r) := p in gt l r) R.

  (* The checker accepts R when every rule decreases in gt and every
     critical pair joins. *)
  Definition cp_check (gt : tm -> tm -> bool) (ren : V -> V) (fuel : nat)
      (R : list cp_rule) : cp_verdict :=
    if cp_decreasing gt R then
      match cp_critical_pairs ren R with
      | None => cv_out_of_steps
      | Some cps =>
          match cp_all_join R fuel cps with
          | Some true => cv_accepted
          | Some false => cv_rejected
          | None => cv_out_of_steps
          end
      end
    else cv_rejected.

  (* ---------------------------------------------------------------- *)
  (* What the inputs passed in must satisfy (premises below).          *)
  (* ---------------------------------------------------------------- *)

  (* gt is a reduction order: well founded, closed under substitution
     and under the one-layer contexts (an attribute, a foreign key, one
     argument position of a function symbol). The form of
     base_decide_completion_lpo's lpo_well_founded,
     lpo_closed_under_subst and lpo_closed_under_context. *)
  Definition cp_reduction_order (gt : tm -> tm -> bool) : Prop :=
    well_founded (fun u v : tm => gt v u = true) /\
    (forall (sigma : V -> tm) (s t : tm),
        gt s t = true ->
        gt (Spec.base_decide_sound.tm_subst sigma s)
           (Spec.base_decide_sound.tm_subst sigma t) = true) /\
    (forall s t : tm,
        gt s t = true ->
        (forall a : Att, gt (t_att a s) (t_att a t) = true) /\
        (forall k : Fk, gt (t_fk k s) (t_fk k t) = true) /\
        (forall (f : Sym) (l1 l2 : list tm),
            gt (t_sym f (l1 ++ s :: l2)) (t_sym f (l1 ++ t :: l2)) = true)).

  (* ren renames rules apart: it is one-to-one, and for any two rules
     p and q of R (p = q included), no renamed variable of q is a
     variable of p. *)
  Definition cp_renaming_apart (ren : V -> V) (R : list cp_rule) : Prop :=
    (forall x y : V, ren x = ren y -> x = y) /\
    (forall (c1 c2 : dp_ctx V Ty En) (l1 r1 l2 r2 : tm) (x : V),
        In (c1, l1, r1) R -> In (c2, l2, r2) R ->
        In x (Spec.base_decide_completion_unify.un_vars l2
              ++ Spec.base_decide_completion_unify.un_vars r2) ->
        ~ In (ren x)
             (Spec.base_decide_completion_unify.un_vars l1
              ++ Spec.base_decide_completion_unify.un_vars r1)).

  (* Every rule is a provable equality in its own context. *)
  Definition cp_rules_provable
      (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (R : list cp_rule)
      : Prop :=
    forall (c : dp_ctx V Ty En) (l r : tm),
      In (c, l, r) R ->
      Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        th c l r.

  (* Every rule's left side is not a variable, and every variable of
     its context occurs in its left side. (So a match binds every
     variable of the rule's context to a subterm of the term matched,
     and nothing is left to a sort that may be empty.) *)
  Definition cp_rules_fit_contexts (R : list cp_rule) : Prop :=
    forall (c : dp_ctx V Ty En) (l r : tm),
      In (c, l, r) R ->
      Spec.base_term.term_is_var l = false /\
      (forall (x : V) (s : (Ty + En)%type),
          In (x, s) c -> In x (Spec.base_decide_completion_unify.un_vars l)).

  (* The two sides of every equation of the theory are convertible by
     R. *)
  Definition cp_eqs_convertible
      (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (R : list cp_rule)
      : Prop :=
    forall (c : dp_ctx V Ty En) (l r : tm),
      In (c, l, r) (kb_eqs th) -> cp_conv R l r.

End Rewriting.

Arguments cp_rule V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments cp_same {V Ty Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec s t.
Arguments cp_match_acc {V Ty Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec p t acc.
Arguments cp_match {V Ty Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec p t.
Arguments cp_step {V Ty En Sym Fk Att Gen Sk Obj} R _ _.
Arguments cs_root {V Ty En Sym Fk Att Gen Sk Obj R} c l r sigma _.
Arguments cs_sym {V Ty En Sym Fk Att Gen Sk Obj R} f pre post u u' _.
Arguments cs_att {V Ty En Sym Fk Att Gen Sk Obj R} a u u' _.
Arguments cs_fk {V Ty En Sym Fk Att Gen Sk Obj R} k u u' _.
Arguments cp_steps {V Ty En Sym Fk Att Gen Sk Obj} R _ _.
Arguments cp_conv {V Ty En Sym Fk Att Gen Sk Obj} R _ _.
Arguments cp_normal {V Ty En Sym Fk Att Gen Sk Obj} R t.
Arguments cp_joinable {V Ty En Sym Fk Att Gen Sk Obj} R a b.
Arguments cp_terminating {V Ty En Sym Fk Att Gen Sk Obj} R.
Arguments cp_locally_confluent {V Ty En Sym Fk Att Gen Sk Obj} R.
Arguments cp_confluent {V Ty En Sym Fk Att Gen Sk Obj} R.
Arguments cp_unique_normal_forms {V Ty En Sym Fk Att Gen Sk Obj} R.
Arguments cp_rewrite_root {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec R t.
Arguments cp_rewrite1 {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec R t.
Arguments cp_nf {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec fuel R t.
Arguments cp_subterms {V Ty Sym Fk Att Gen Sk Obj} t.
Arguments cp_rename {V Ty Sym Fk Att Gen Sk Obj} ren t.
Arguments cp_overlaps_at {V Ty Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec r1 l2 r2 ss.
Arguments cp_overlaps {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec ren p q.
Arguments cp_collect {V Ty Sym Fk Att Gen Sk Obj} xs.
Arguments cp_critical_pairs {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec ren R.
Arguments cp_all_join {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec R fuel cps.
Arguments cp_decreasing {V Ty En Sym Fk Att Gen Sk Obj} gt R.
Arguments cp_check {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec gt ren fuel R.
Arguments cp_reduction_order {V Ty Sym Fk Att Gen Sk Obj} gt.
Arguments cp_renaming_apart {V Ty En Sym Fk Att Gen Sk Obj} ren R.
Arguments cp_rules_provable {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th R.
Arguments cp_rules_fit_contexts {V Ty En Sym Fk Att Gen Sk Obj} R.
Arguments cp_eqs_convertible {V Ty En Sym Fk Att Gen Sk Obj} th R.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_decide_completion_cp.v).              *)
(* Statements only.                                                    *)
(* ------------------------------------------------------------------ *)

(* Matching. An answered match is a match: the pattern under the
   bindings is the term. *)
Definition cp_match_some : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (p t : term V Ty Sym Fk Att Gen Sk Obj)
         (b : list (V * term V Ty Sym Fk Att Gen Sk Obj)),
    cp_match V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec p t = Some b ->
    Spec.base_decide_sound.tm_subst
      (Spec.base_decide_completion_unify.un_subst_of V_eq_dec b) p = t.

(* "No match" only when no substitution makes the pattern the term. *)
Definition cp_match_none : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (p t : term V Ty Sym Fk Att Gen Sk Obj),
    cp_match V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec p t = None ->
    forall sigma : V -> term V Ty Sym Fk Att Gen Sk Obj,
      Spec.base_decide_sound.tm_subst sigma p <> t.

(* The computed step is a step. *)
Definition cp_rewrite1_step : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj))
         (t t' : term V Ty Sym Fk Att Gen Sk Obj),
    cp_rewrite1 V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec R t = Some t' ->
    cp_step R t t'.

(* No computed step only on a normal form. *)
Definition cp_rewrite1_normal : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj))
         (t : term V Ty Sym Fk Att Gen Sk Obj),
    cp_rewrite1 V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec R t = None ->
    cp_normal R t.

(* An answered normal form is reached from t by steps, is a normal
   form, and leaves no more steps than were given. *)
Definition cp_nf_correct : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (fuel f : nat) (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj))
         (t u : term V Ty Sym Fk Att Gen Sk Obj),
    cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec fuel R t = Some (u, f) ->
    cp_steps R t u /\ cp_normal R u /\ f <= fuel.

(* More steps never change an answered normal form; the extra steps
   are left over. *)
Definition cp_nf_fuel_monotone : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (fuel fuel' f : nat)
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj))
         (t u : term V Ty Sym Fk Att Gen Sk Obj),
    fuel <= fuel' ->
    cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec fuel R t = Some (u, f) ->
    cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec fuel' R t = Some (u, f + (fuel' - fuel)).

(* On a terminating rule set, a large enough step limit gives a normal
   form: running out is only ever for lack of steps. *)
Definition cp_nf_terminates : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj))
         (t : term V Ty Sym Fk Att Gen Sk Obj),
    cp_terminating R ->
    exists (fuel f : nat) (u : term V Ty Sym Fk Att Gen Sk Obj),
      cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
            Sk_eq_dec Obj_eq_dec fuel R t = Some (u, f).

(* Newman's lemma, for any relation: terminating and locally confluent
   gives confluent. *)
Definition cp_newman : Prop :=
  forall (A : Type) (step : A -> A -> Prop),
    well_founded (fun u v : A => step v u) ->
    (forall t a b : A, step t a -> step t b ->
       exists d : A, clos_refl_trans A step a d /\ clos_refl_trans A step b d) ->
    forall t a b : A,
      clos_refl_trans A step t a -> clos_refl_trans A step t b ->
      exists d : A, clos_refl_trans A step a d /\ clos_refl_trans A step b d.

(* The critical pair lemma: with the rules renamed apart, if every
   critical pair joins, the rule set is locally confluent. *)
Definition cp_critical_pair_lemma : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (ren : V -> V)
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj))
         (cps : list (term V Ty Sym Fk Att Gen Sk Obj
                      * term V Ty Sym Fk Att Gen Sk Obj)),
    cp_renaming_apart ren R ->
    cp_critical_pairs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec ren R = Some cps ->
    (forall a b : term V Ty Sym Fk Att Gen Sk Obj,
        In (a, b) cps -> cp_joinable R a b) ->
    cp_locally_confluent R.

(* Terminating, and every critical pair joins: every term has at most
   one normal form. *)
Definition cp_unique_nf : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (ren : V -> V)
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj))
         (cps : list (term V Ty Sym Fk Att Gen Sk Obj
                      * term V Ty Sym Fk Att Gen Sk Obj)),
    cp_terminating R ->
    cp_renaming_apart ren R ->
    cp_critical_pairs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec ren R = Some cps ->
    (forall a b : term V Ty Sym Fk Att Gen Sk Obj,
        In (a, b) cps -> cp_joinable R a b) ->
    cp_confluent R /\ cp_unique_normal_forms R.

(* Every rule decreasing in a reduction order makes the rule set
   terminate. *)
Definition cp_decreasing_terminates : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (gt : term V Ty Sym Fk Att Gen Sk Obj ->
               term V Ty Sym Fk Att Gen Sk Obj -> bool)
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj)),
    cp_reduction_order gt ->
    cp_decreasing gt R = true ->
    cp_terminating R.

(* "All join" only when every listed pair joins. *)
Definition cp_all_join_correct : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (fuel : nat) (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj))
         (cps : list (term V Ty Sym Fk Att Gen Sk Obj
                      * term V Ty Sym Fk Att Gen Sk Obj)),
    cp_all_join V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec R fuel cps = Some true ->
    forall a b : term V Ty Sym Fk Att Gen Sk Obj,
      In (a, b) cps -> cp_joinable R a b.

(* An accepting checker, with a reduction order and a renaming that
   renames the rules apart, gives a terminating rule set with unique
   normal forms. *)
Definition cp_check_accepted_unique_nf : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (gt : term V Ty Sym Fk Att Gen Sk Obj ->
               term V Ty Sym Fk Att Gen Sk Obj -> bool)
         (ren : V -> V) (fuel : nat)
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj)),
    cp_reduction_order gt ->
    cp_renaming_apart ren R ->
    cp_check V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec gt ren fuel R = cv_accepted ->
    cp_terminating R /\ cp_confluent R /\ cp_unique_normal_forms R.

(* More steps never change an acceptance. *)
Definition cp_check_fuel_monotone : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (gt : term V Ty Sym Fk Att Gen Sk Obj ->
               term V Ty Sym Fk Att Gen Sk Obj -> bool)
         (ren : V -> V) (fuel fuel' : nat)
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj)),
    fuel <= fuel' ->
    cp_check V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec gt ren fuel R = cv_accepted ->
    cp_check V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec gt ren fuel' R = cv_accepted.

(* (b) A rewrite step is a provable equality when every rule is one:
   in a context c over the theory, a term with a sort in c rewrites
   only to a term provable equal to it, when every rule is provable in
   its own context, no left side is a variable and every variable of a
   rule's context occurs in its left side. *)
Definition cp_step_sound : Prop :=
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
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj))
         (c : dp_ctx V Ty En) (t t' : term V Ty Sym Fk Att Gen Sk Obj)
         (s : (Ty + En)%type),
    cp_rules_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th R ->
    cp_rules_fit_contexts R ->
    Spec.base_decide_sound.ctx_declared th c ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c t = Some s ->
    cp_step R t t' ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c t t'.

(* The same for any number of steps. *)
Definition cp_steps_sound : Prop :=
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
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj))
         (c : dp_ctx V Ty En) (t t' : term V Ty Sym Fk Att Gen Sk Obj)
         (s : (Ty + En)%type),
    cp_rules_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th R ->
    cp_rules_fit_contexts R ->
    Spec.base_decide_sound.ctx_declared th c ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c t = Some s ->
    cp_steps R t t' ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c t t'.

(* "Equal" from rewriting: on a question the relation is about, two
   terms with the same computed normal form are provable equal, under
   the premises of cp_step_sound. *)
Definition cp_same_nf_provable : Prop :=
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
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj))
         (c : dp_ctx V Ty En)
         (u v w : term V Ty Sym Fk Att Gen Sk Obj)
         (f1 f2 g1 g2 : nat),
    cp_rules_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th R ->
    cp_rules_fit_contexts R ->
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c u v ->
    cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec f1 R u = Some (w, g1) ->
    cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec f2 R v = Some (w, g2) ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c u v.

(* Provable equal terms are convertible, when every equation of the
   theory is. *)
Definition cp_provable_convertible : Prop :=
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
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj))
         (c : dp_ctx V Ty En) (u v : term V Ty Sym Fk Att Gen Sk Obj),
    cp_eqs_convertible th R ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c u v ->
    cp_conv R u v.

(* (a) "Not equal" from rewriting: once the checker accepts R (with a
   reduction order and a renaming that renames R apart), and every
   equation of the theory is convertible by R, two terms whose
   computed normal forms differ are not provable equal, in any
   context. *)
Definition cp_accepted_different_nf_not_provable : Prop :=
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
         (gt : term V Ty Sym Fk Att Gen Sk Obj ->
               term V Ty Sym Fk Att Gen Sk Obj -> bool)
         (ren : V -> V) (fuel f1 f2 g1 g2 : nat)
         (R : list (cp_rule V Ty En Sym Fk Att Gen Sk Obj))
         (c : dp_ctx V Ty En)
         (u v u' v' : term V Ty Sym Fk Att Gen Sk Obj),
    cp_reduction_order gt ->
    cp_renaming_apart ren R ->
    cp_check V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec gt ren fuel R = cv_accepted ->
    cp_eqs_convertible th R ->
    cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec f1 R u = Some (u', g1) ->
    cp_nf V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec f2 R v = Some (v', g2) ->
    u' <> v' ->
    ~ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c u v.
