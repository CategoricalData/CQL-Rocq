(* Piece base-decide-completion-lpo: the lexicographic path order on the
   terms of Spec.base_term, built from a precedence on heads.
   - prec_gt: the precedence, a list of heads in which a later position
     is greater (CQL LPOUKB.lift, "a b c means a < b < c").
   - lpo_gt: the order itself, as a boolean comparison (CQL
     LPOUKB.gt_lpo, gt_lpo1, gt_lpo2, gt_lpo_lex).
   - lpo_compare: the same comparison with CQL's refusals: a head that
     is not in the precedence, or one function symbol used with two
     numbers of arguments, gives an error value instead of an answer.
   - Propositions: lpo_gt is irreflexive, transitive, well founded,
     closed under substitution (Spec.base_decide_sound.tm_subst) and
     closed under context: a reduction order, as decision D5 needs.
     No source states these properties; D5 is where they come from.
   Sources: CQL LPOUKB.java, CompletionProver.java, CqlProver.java,
   CqlHelp.java, Term.java, Head.java; the specs base_term and
   base_decide_sound; decisions D5, D6, C3.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.
From CqlCoq Require Import Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong.
From CqlCoq Require Import Spec.base_decide_sound.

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

Section Lpo.

  Variables V Ty Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  (* Equal terms: the test of base_term (CQL equals2, which
     CQL's identity test coincides with through hash-consing). *)
  Local Abbreviation teqb :=
    (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec).

  (* ---------------------------------------------------------------- *)
  (* The precedence.                                                   *)
  (* ---------------------------------------------------------------- *)

  (* Are two heads the same head?  CQL Head.equals2: same case, same
     thing held; an external value needs the same value and the same
     type. *)
  Definition lpo_head_eqb (h h' : hd) : bool :=
    match h, h' with
    | h_sym f, h_sym g => if Sym_eq_dec f g then true else false
    | h_fk k, h_fk l => if Fk_eq_dec k l then true else false
    | h_att a, h_att b => if Att_eq_dec a b then true else false
    | h_gen g, h_gen g' => if Gen_eq_dec g g' then true else false
    | h_sk s, h_sk s' => if Sk_eq_dec s s' then true else false
    | h_obj o ty, h_obj o' ty' =>
        if Ty_eq_dec ty ty' then (if Obj_eq_dec o o' then true else false)
        else false
    | _, _ => false
    end.

  (* A precedence: a list of heads; a later position is greater.
     CQL: List<C> prec, "a b c" means a < b < c. *)
  Definition lpo_prec : Type := list hd.

  (* The first position of a head in the precedence, or None when it is
     not there.  CQL: prec.indexOf(x), -1 when absent. *)
  Fixpoint lpo_prec_index (p : lpo_prec) (h : hd) : option nat :=
    match p with
    | [] => None
    | h' :: p' =>
        if lpo_head_eqb h h' then Some 0
        else match lpo_prec_index p' h with
             | Some i => Some (S i)
             | None => None
             end
    end.

  (* Is head h greater than head h' in the precedence?  Both must be in
     it, and h's first position must come later (CQL lift: i > j). A
     head that is not in the precedence is greater than no head and
     below no head (CQL throws instead; lpo_compare below gives that
     refusal). *)
  Definition prec_gt (p : lpo_prec) (h h' : hd) : bool :=
    match lpo_prec_index p h, lpo_prec_index p h' with
    | Some i, Some j => Nat.ltb j i
    | _, _ => false
    end.

  (* ---------------------------------------------------------------- *)
  (* The lexicographic path order.                                     *)
  (* ---------------------------------------------------------------- *)

  (* lpo_gt p s t: is s greater than t?  CQL gt_lpo(gt, s, t) =
     gt_lpo1 || gt_lpo2:
     (1) s is not a variable and some immediate argument si of s is
         t or is greater than t (gt_lpo1); or
     (2) neither s nor t is a variable, s is greater than every
         immediate argument of t, and
         - if s and t have the same head: the argument lists have the
           same length and s's arguments are lexicographically greater
           (gt_lpo_lex: the first argument greater, or the first equal
           and the rest lexicographically greater; two empty lists are
           not greater); CQL throws "Anomaly" on two lengths, here the
           answer is "not greater" and lpo_compare refuses;
         - otherwise: s's head is greater in the precedence (gt_lpo2's
           last line, gtX = wrapMinSk (lift prec) on two heads).
     The immediate arguments are those of CQL's args(): the list of a
     function symbol, the one argument of an attribute or foreign key,
     none for the rest (base_term's term_args). *)
  Fixpoint lpo_gt (p : lpo_prec) (s : tm) {struct s} : tm -> bool :=
    fix gt_s (t : tm) {struct t} : bool :=
      (* (1): an argument of s is t or greater than t *)
      let sub :=
        match s with
        | t_sym _ ss => existsb (fun si => teqb si t || lpo_gt p si t) ss
        | t_att _ s0 => teqb s0 t || lpo_gt p s0 t
        | t_fk _ s0 => teqb s0 t || lpo_gt p s0 t
        | _ => false
        end in
      (* (2), first half: s is greater than every argument of t *)
      let above_args :=
        match t with
        | t_sym _ ts => forallb gt_s ts
        | t_att _ t0 => gt_s t0
        | t_fk _ t0 => gt_s t0
        | _ => true
        end in
      (* (2), second half: the heads, then the arguments in order *)
      let heads :=
        match term_head s, term_head t with
        | Some hs, Some ht =>
            if lpo_head_eqb hs ht then
              match s, t with
              | t_sym _ ss, t_sym _ ts =>
                  Nat.eqb (length ss) (length ts) &&
                  (fix lex (xs ys : list tm) {struct xs} : bool :=
                     match xs, ys with
                     | x :: xs', y :: ys' =>
                         lpo_gt p x y || (teqb x y && lex xs' ys')
                     | _, _ => false
                     end) ss ts
              | t_att _ s0, t_att _ t0 => lpo_gt p s0 t0
              | t_fk _ s0, t_fk _ t0 => lpo_gt p s0 t0
              | _, _ => false
              end
            else prec_gt p hs ht
        | _, _ => false
        end in
      sub || (above_args && heads).

  (* ---------------------------------------------------------------- *)
  (* The comparison with CQL's refusals.                               *)
  (* ---------------------------------------------------------------- *)

  (* Every head in a term, in order of a left-to-right walk, repeats
     kept. *)
  Fixpoint lpo_term_heads (t : tm) : list hd :=
    match t with
    | t_var _ => []
    | t_sym f args =>
        h_sym f :: (fix go (ts : list tm) : list hd :=
                      match ts with
                      | [] => []
                      | u :: ts' => lpo_term_heads u ++ go ts'
                      end) args
    | t_att a u => h_att a :: lpo_term_heads u
    | t_fk k u => h_fk k :: lpo_term_heads u
    | t_gen g => [h_gen g]
    | t_sk s => [h_sk s]
    | t_obj o ty => [h_obj o ty]
    end.

  (* Every function symbol in a term with its number of arguments, in
     order of a left-to-right walk, repeats kept. *)
  Fixpoint lpo_sym_arities (t : tm) : list (Sym * nat) :=
    match t with
    | t_sym f args =>
        (f, length args)
          :: (fix go (ts : list tm) : list (Sym * nat) :=
                match ts with
                | [] => []
                | u :: ts' => lpo_sym_arities u ++ go ts'
                end) args
    | t_att _ u => lpo_sym_arities u
    | t_fk _ u => lpo_sym_arities u
    | _ => []
    end.

  (* The first head of the list that is not in the precedence. *)
  Fixpoint lpo_first_unlisted (p : lpo_prec) (hs : list hd) : option hd :=
    match hs with
    | [] => None
    | h :: hs' =>
        match lpo_prec_index p h with
        | None => Some h
        | Some _ => lpo_first_unlisted p hs'
        end
    end.

  (* The first function symbol of the list that occurs in the list with
     a different number of arguments. *)
  Definition lpo_first_arity_clash (l : list (Sym * nat)) : option Sym :=
    let clashes (fn : Sym * nat) :=
      existsb (fun gm => if Sym_eq_dec (fst fn) (fst gm)
                         then negb (Nat.eqb (snd fn) (snd gm)) else false) l in
    match find clashes l with
    | Some (f, _) => Some f
    | None => None
    end.

  (* The answer of the checked comparison. *)
  Inductive lpo_answer : Type :=
  | la_gt (b : bool)          (* the comparison ran: s > t or not *)
  | la_unlisted (h : hd)      (* h occurs in s or t, not in the precedence *)
  | la_arity_clash (f : Sym). (* f occurs with two numbers of arguments *)

  (* Compare s with t, refusing on every input on which CQL could throw
     "Anomaly: please report": a head of s or t that is not in the
     precedence (lift), or one function symbol with two numbers of
     arguments (gt_lpo_lex). The checks look at the whole of both terms
     before comparing, so this refuses some inputs CQL answers. *)
  Definition lpo_compare (p : lpo_prec) (s t : tm) : lpo_answer :=
    match lpo_first_unlisted p (lpo_term_heads s ++ lpo_term_heads t) with
    | Some h => la_unlisted h
    | None =>
        match lpo_first_arity_clash (lpo_sym_arities s ++ lpo_sym_arities t) with
        | Some f => la_arity_clash f
        | None => la_gt (lpo_gt p s t)
        end
    end.

End Lpo.

Arguments lpo_head_eqb {Ty Sym Fk Att Gen Sk Obj} _ _ _ _ _ _ _ _ _.
Arguments lpo_prec_index {Ty Sym Fk Att Gen Sk Obj} _ _ _ _ _ _ _ _ _.
Arguments prec_gt {Ty Sym Fk Att Gen Sk Obj} _ _ _ _ _ _ _ _ _ _.
Arguments lpo_gt {V Ty Sym Fk Att Gen Sk Obj} _ _ _ _ _ _ _ _ _ _ _.
Arguments lpo_term_heads {V Ty Sym Fk Att Gen Sk Obj} _.
Arguments lpo_sym_arities {V Ty Sym Fk Att Gen Sk Obj} _.
Arguments lpo_first_unlisted {Ty Sym Fk Att Gen Sk Obj} _ _ _ _ _ _ _ _ _.
Arguments lpo_first_arity_clash {Sym} _ _.
Arguments la_gt {Ty Sym Fk Att Gen Sk Obj} b.
Arguments la_unlisted {Ty Sym Fk Att Gen Sk Obj} h.
Arguments la_arity_clash {Ty Sym Fk Att Gen Sk Obj} f.
Arguments lpo_compare {V Ty Sym Fk Att Gen Sk Obj} _ _ _ _ _ _ _ _ _ _ _.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_decide_completion_lpo.v). Statements  *)
(* only. Each holds for every precedence p: any list of heads, with    *)
(* repeats or not, listing every head or not.                          *)
(* ------------------------------------------------------------------ *)

(* Strict, part 1: no term is greater than itself. *)
Definition lpo_irreflexive : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (p : lpo_prec Ty Sym Fk Att Gen Sk Obj)
         (t : term V Ty Sym Fk Att Gen Sk Obj),
    lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec p t t = false.

(* Strict, part 2: greater than is transitive. *)
Definition lpo_transitive : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (p : lpo_prec Ty Sym Fk Att Gen Sk Obj)
         (s t u : term V Ty Sym Fk Att Gen Sk Obj),
    lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec p s t = true ->
    lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec p t u = true ->
    lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec p s u = true.

(* Well founded: there is no infinite chain t0 > t1 > t2 >...
   (well_founded R with R u v meaning "u is below v", that is,
   lpo_gt p v u = true). *)
Definition lpo_well_founded : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (p : lpo_prec Ty Sym Fk Att Gen Sk Obj),
    well_founded
      (fun u v : term V Ty Sym Fk Att Gen Sk Obj =>
         lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec p v u = true).

(* Closed under substitution: s > t gives s[sigma] > t[sigma] for every
   substitution sigma, applied with Spec.base_decide_sound.tm_subst. *)
Definition lpo_closed_under_subst : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (p : lpo_prec Ty Sym Fk Att Gen Sk Obj)
         (sigma : V -> term V Ty Sym Fk Att Gen Sk Obj)
         (s t : term V Ty Sym Fk Att Gen Sk Obj),
    lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec p s t = true ->
    lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec p
           (Spec.base_decide_sound.tm_subst sigma s)
           (Spec.base_decide_sound.tm_subst sigma t) = true.

(* Closed under context: s > t gives C[s] > C[t] when one argument
   position of an attribute, a foreign key or a function symbol holds
   s on the left and t on the right, the rest being the same. These
   are the one-layer contexts; every context is a stack of them, so
   closure under every context follows by induction on the context. *)
Definition lpo_closed_under_context : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (p : lpo_prec Ty Sym Fk Att Gen Sk Obj)
         (s t : term V Ty Sym Fk Att Gen Sk Obj),
    lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec p s t = true ->
    (forall a : Att,
        lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
               Sk_eq_dec Obj_eq_dec p (t_att a s) (t_att a t) = true) /\
    (forall k : Fk,
        lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
               Sk_eq_dec Obj_eq_dec p (t_fk k s) (t_fk k t) = true) /\
    (forall (f : Sym) (l1 l2 : list (term V Ty Sym Fk Att Gen Sk Obj)),
        lpo_gt V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
               Sk_eq_dec Obj_eq_dec p
               (t_sym f (l1 ++ s :: l2)) (t_sym f (l1 ++ t :: l2)) = true).
