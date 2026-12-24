(* Piece base-decide-sound: a decider's answers are right.
   What "provable from the equations" means for a theory of the kind the
   deciders are built from (kb_theory, Spec.base_decide_free): the
   paper's relation of Def. 4.16 (the smallest equivalence relation
   containing the equations, closed under function symbols and under
   substitution along context morphisms), as the Lean `Provable` writes
   it, read on CQL's terms and contexts. Then what it means that a
   decider's answers are right: "equal" only on provable pairs, "not
   equal" only on pairs that are not provable, "did not decide" claims
   nothing. Stated for the free and the congruence deciders.
   Sources: paper Def. 4.16 and
   10-impl.tex "Solving Word Problems", ERRATA.md on Remark 4.17, Lean
   `Provable`, CQL `DP.java`, `KBtoDP.java`, `Collage.toKB`,
   `FreeProver.java`, `CongruenceProverUniform.java`, the specs
   base_term, base_decide, base_decide_free, base_decide_cong.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.
From CqlCoq Require Import Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.

Section Provable.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation theory := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation ctx := (dp_ctx V Ty En).

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  (* The sort of a term in a context, against the theory's symbol
     table: base_decide_cong's kb_sort (CQL: KBExp.type). None when the
     term has no sort there. *)
  Definition sort_of (th : theory) (c : ctx) (t : tm) : option srt :=
    kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
            Sk_eq_dec Obj_eq_dec En_eq_dec (kb_syms th) c t.

  (* A context over the theory (paper Def. 4.6: each variable is given
     a sort of the signature): every sort the context lists is one of
     the theory's sorts. *)
  Definition ctx_declared (th : theory) (c : ctx) : Prop :=
    forall (x : V) (s : srt), In (x, s) c -> In s (kb_tys th).

  (* Simultaneous substitution t[x:= sigma(x)] (paper Def. 4.10, Lean
     Term.subst): every variable x is replaced by sigma x. Generators,
     labelled nulls and external values are symbols, not variables, and
     are left as they are. *)
  Fixpoint tm_subst (sigma : V -> tm) (t : tm) {struct t} : tm :=
    match t with
    | t_var x => sigma x
    | t_sym f args =>
        t_sym f ((fix go (ts : list tm) : list tm :=
                    match ts with
                    | [] => []
                    | u :: ts' => tm_subst sigma u :: go ts'
                    end) args)
    | t_att a u => t_att a (tm_subst sigma u)
    | t_fk k u => t_fk k (tm_subst sigma u)
    | other => other
    end.

  (* A context morphism Gamma -> Theta (paper Def. 4.11, Lean CtxHom):
     for every variable of Theta, of sort s there, a term of sort s in
     Gamma. Variables Theta does not give a sort to are not constrained. *)
  Definition ctx_morphism (th : theory) (gamma theta : ctx)
      (sigma : V -> tm) : Prop :=
    forall (x : V) (s : srt),
      sort_of th theta (t_var x) = Some s ->
      sort_of th gamma (sigma x) = Some s.

  (* Gamma |- t ~=_E t' (paper Def. 4.16, Lean Provable), with E the
     theory's equations. provable_args relates two argument lists
     position by position (rule 2 for a function symbol of any arity).
       pv_refl   reflexivity, on a term that has a sort
       pv_symm   symmetry
       pv_trans  transitivity
       pv_ax     (1) an equation of the theory, in its own context, when
                 its two sides have one sort there
       pv_sym, pv_att, pv_fk
                 (2) closure under a function symbol: a typeside symbol
                 of any arity, an attribute, a foreign key
       pv_subst  (3) closure under substitution along a context
                 morphism Gamma -> Theta
     The rules that start a derivation (pv_refl, pv_ax, pv_sym, whose
     argument lists may be empty) ask that the context is declared, and
     pv_subst asks it of its target; every other rule keeps it. So every
     rule keeps the context's sorts declared and both sides of one sort
     (stated below as provable_well_sorted). Generators, labelled
     nulls and external values have no arguments, so rule 2 says nothing
     new for them; reflexivity covers them. *)
  Inductive provable (th : theory) : ctx -> tm -> tm -> Prop :=
  | pv_refl (c : ctx) (t : tm) (s : srt) :
      ctx_declared th c ->
      sort_of th c t = Some s ->
      provable th c t t
  | pv_symm (c : ctx) (t t' : tm) :
      provable th c t t' -> provable th c t' t
  | pv_trans (c : ctx) (t t' t'' : tm) :
      provable th c t t' -> provable th c t' t'' -> provable th c t t''
  | pv_ax (c : ctx) (l r : tm) (s : srt) :
      In (c, l, r) (kb_eqs th) ->
      ctx_declared th c ->
      sort_of th c l = Some s ->
      sort_of th c r = Some s ->
      provable th c l r
  | pv_sym (c : ctx) (f : Sym) (ts us : list tm) (s : srt) :
      ctx_declared th c ->
      provable_args th c ts us ->
      sort_of th c (t_sym f ts) = Some s ->
      sort_of th c (t_sym f us) = Some s ->
      provable th c (t_sym f ts) (t_sym f us)
  | pv_att (c : ctx) (a : Att) (u u' : tm) (s : srt) :
      provable th c u u' ->
      sort_of th c (t_att a u) = Some s ->
      sort_of th c (t_att a u') = Some s ->
      provable th c (t_att a u) (t_att a u')
  | pv_fk (c : ctx) (k : Fk) (u u' : tm) (s : srt) :
      provable th c u u' ->
      sort_of th c (t_fk k u) = Some s ->
      sort_of th c (t_fk k u') = Some s ->
      provable th c (t_fk k u) (t_fk k u')
  | pv_subst (gamma theta : ctx) (t t' : tm) (sigma : V -> tm) :
      provable th theta t t' ->
      ctx_declared th gamma ->
      ctx_morphism th gamma theta sigma ->
      provable th gamma (tm_subst sigma t) (tm_subst sigma t')
  with provable_args (th : theory) : ctx -> list tm -> list tm -> Prop :=
  | pa_nil (c : ctx) : provable_args th c [] []
  | pa_cons (c : ctx) (t u : tm) (ts us : list tm) :
      provable th c t u ->
      provable_args th c ts us ->
      provable_args th c (t :: ts) (u :: us).

  (* A question the paper's relation is about: the context is a context
     over the theory, and both terms have one sort in it. *)
  Definition question_ok (th : theory) (c : ctx) (lhs rhs : tm) : Prop :=
    ctx_declared th c /\
    exists s : srt, sort_of th c lhs = Some s /\ sort_of th c rhs = Some s.

  (* The answers of a built decider are right for the theory: on every
     question the relation is about, "equal" only when the two terms are
     provable equal, "not equal" only when they are not. "Did not
     decide" claims nothing. *)
  Definition answers_right (th : theory)
      (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) : Prop :=
    forall (c : ctx) (lhs rhs : tm),
      question_ok th c lhs rhs ->
      (q c lhs rhs = d_equal -> provable th c lhs rhs) /\
      (q c lhs rhs = d_not_equal -> ~ provable th c lhs rhs).

  (* A decider's answers are right: whatever the step limit and the
     theory, once it is built its answers are right for that theory.
     A refusal to build claims nothing. *)
  Definition decider_right
      (d : decider V Ty En Sym Fk Att Gen Sk Obj theory) : Prop :=
    forall (fuel : nat) (th : theory)
           (q : question_fn V Ty En Sym Fk Att Gen Sk Obj),
      d fuel th = built_ok q -> answers_right th q.

End Provable.

Arguments sort_of {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th c t.
Arguments ctx_declared {V Ty En Sym Fk Att Gen Sk Obj} th c.
Arguments tm_subst {V Ty Sym Fk Att Gen Sk Obj} sigma t.
Arguments ctx_morphism {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th gamma theta sigma.
Arguments provable {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th _ _ _.
Arguments provable_args {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th _ _ _.
Arguments question_ok {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th c lhs rhs.
Arguments answers_right {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th q.
Arguments decider_right {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec d.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_decide_sound.v). Statements only.     *)
(* ------------------------------------------------------------------ *)

(* About the relation itself: two provable equal terms are a question
   the relation is about (context declared, one sort for both). *)
Definition provable_well_sorted : Prop :=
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
         (c : dp_ctx V Ty En) (t t' : term V Ty Sym Fk Att Gen Sk Obj),
    provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec th c t t' ->
    question_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec En_eq_dec th c t t'.

(* With no equations, two terms of a question are provable equal
   exactly when they are the same term. *)
Definition provable_no_eqs_iff_same : Prop :=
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
         (c : dp_ctx V Ty En) (t t' : term V Ty Sym Fk Att Gen Sk Obj),
    kb_eqs th = [] ->
    question_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec En_eq_dec th c t t' ->
    (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec En_eq_dec th c t t'
     <-> t = t').

(* CQL's shared first step (KBtoDP.eq: the same term is "equal") keeps
   answers right. *)
Definition same_term_first_right : Prop :=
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
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj),
    answers_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th q ->
    answers_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th
                  (same_term_first V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                                   Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec q).

(* The free decider's answers are right. *)
Definition free_decider_right : Prop :=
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
                  (free_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

(* The congruence decider's answers are right. *)
Definition cong_decider_right : Prop :=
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
                  (cong_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                                En_eq_dec).
