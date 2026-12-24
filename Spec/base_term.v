(* Piece base-term: the terms of CQL. Seven ways to build a term:
   a variable, a typeside function symbol applied to terms, an attribute
   applied to a term, a foreign key applied to a term, a generator, a
   labelled null, and an external value.
   This file is the datatype only. Nothing here ties a term to a sort or
   to a context; computing the sort of a term is another piece.
   Sources: paper Def. 4.8 `def:term`, Lean
   `AlgDB.Syntax.Term`, CQL `Term.java` and `Head.java`.*)

From Stdlib Require Import List.
Import ListNotations.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

Section BaseTerm.

  (* What a term is built from. Any eight types.
       V    names of variables            (CQL: String)
       Ty   types of the typeside         (used only by an external value)
       Sym  typeside function symbols
       Fk   foreign keys
       Att  attributes
       Gen  generators
       Sk   labelled nulls
       Obj  external values. LEFT OPEN: this file says nothing about what
            an external value is; it only says a term can hold one,
            together with a type. *)
  Variables V Ty Sym Fk Att Gen Sk Obj : Type.

  (* ---------------------------------------------------------------- *)
  (* The datatype.                                                     *)
  (* ---------------------------------------------------------------- *)

  (* One constructor for each of CQL's Term.Var, Term.Sym, Term.Att,
     Term.Fk, Term.Gen, Term.Sk, Term.Obj, holding what that constructor
     is given. *)
  Inductive term : Type :=
  | t_var (x : V)                        (* a variable *)
  | t_sym (f : Sym) (args : list term)   (* f(t1,...,tn), any n, in order *)
  | t_att (a : Att) (arg : term)         (* an attribute of one term *)
  | t_fk  (k : Fk) (arg : term)          (* a foreign key of one term *)
  | t_gen (g : Gen)                      (* a generator *)
  | t_sk  (s : Sk)                       (* a labelled null *)
  | t_obj (o : Obj) (ty : Ty).           (* an external value and its type *)

  (* What stands at the top of a term that is not a variable: CQL's
     Head, with its six cases SYM, FK, ATT, GEN, SK, OBJ. *)
  Inductive head : Type :=
  | h_sym (f : Sym)
  | h_fk  (k : Fk)
  | h_att (a : Att)
  | h_gen (g : Gen)
  | h_sk  (s : Sk)
  | h_obj (o : Obj) (ty : Ty).

  (* ---------------------------------------------------------------- *)
  (* Reading a term.                                                   *)
  (* ---------------------------------------------------------------- *)

  (* Is the term a variable?  CQL: isVar(). *)
  Definition term_is_var (t : term) : bool :=
    match t with
    | t_var _ => true
    | _ => false
    end.

  (* The head of a term. A variable has none.  CQL: f(). *)
  Definition term_head (t : term) : option head :=
    match t with
    | t_var _ => None
    | t_sym f _ => Some (h_sym f)
    | t_att a _ => Some (h_att a)
    | t_fk k _ => Some (h_fk k)
    | t_gen g => Some (h_gen g)
    | t_sk s => Some (h_sk s)
    | t_obj o ty => Some (h_obj o ty)
    end.

  (* The immediate subterms, in order.  CQL: args(): the list for a
     function symbol, the one argument for an attribute or foreign key,
     the empty list for everything else. *)
  Definition term_args (t : term) : list term :=
    match t with
    | t_sym _ args => args
    | t_att _ arg => [arg]
    | t_fk _ arg => [arg]
    | t_var _ | t_gen _ | t_sk _ | t_obj _ _ => []
    end.

  (* Rebuild a term from a head and a list of arguments.  CQL:
     Term.Head(head, args). A function symbol takes the whole list. An
     attribute or foreign key takes the first argument and ignores the
     rest; with no argument there is no term, and the answer is None
     (CQL: args.get(0) fails). A generator, a null and an external value
     ignore the list. *)
  Definition term_of_head (h : head) (args : list term) : option term :=
    match h with
    | h_sym f => Some (t_sym f args)
    | h_att a =>
        match args with
        | arg :: _ => Some (t_att a arg)
        | [] => None
        end
    | h_fk k =>
        match args with
        | arg :: _ => Some (t_fk k arg)
        | [] => None
        end
    | h_gen g => Some (t_gen g)
    | h_sk s => Some (t_sk s)
    | h_obj o ty => Some (t_obj o ty)
    end.

  (* The fold over the seven cases.  CQL: visit(varf, tyf, symf, fkf,
     attf, genf, skf); the seven functions are taken in that order. The
     arguments of a function symbol are folded from left to right and
     their results passed on as a list in the same order. *)
  Fixpoint term_fold (X : Type)
      (varf : V -> X)
      (tyf  : Obj -> Ty -> X)
      (symf : Sym -> list X -> X)
      (fkf  : Fk -> X -> X)
      (attf : Att -> X -> X)
      (genf : Gen -> X)
      (skf  : Sk -> X)
      (t : term) {struct t} : X :=
    match t with
    | t_var x => varf x
    | t_obj o ty => tyf o ty
    | t_fk k arg => fkf k (term_fold X varf tyf symf fkf attf genf skf arg)
    | t_att a arg => attf a (term_fold X varf tyf symf fkf attf genf skf arg)
    | t_gen g => genf g
    | t_sk s => skf s
    | t_sym f args =>
        symf f (map (term_fold X varf tyf symf fkf attf genf skf) args)
    end.

  (* The number of constructors in a term: one for the term itself plus
     the sizes of its immediate subterms. *)
  Fixpoint term_size (t : term) : nat :=
    match t with
    | t_var _ | t_gen _ | t_sk _ | t_obj _ _ => 1
    | t_att _ arg => S (term_size arg)
    | t_fk _ arg => S (term_size arg)
    | t_sym _ args => S (list_sum (map term_size args))
    end.

  (* ---------------------------------------------------------------- *)
  (* Equality of terms. It needs to compare the things a term holds,   *)
  (* nothing else.                                                     *)
  (* ---------------------------------------------------------------- *)

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  (* Comparing two external values is part of what is left open: it is
     passed in, not defined here. *)
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  (* Are two terms the same term?  CQL: equals2. Same case, same thing
     held, and the same subterms; two function-symbol terms need the
     same symbol, the same number of arguments, and equal arguments
     position by position; two external values need the same type and
     the same value. *)
  Fixpoint term_eqb (t u : term) {struct t} : bool :=
    match t, u with
    | t_var x, t_var y => if V_eq_dec x y then true else false
    | t_sym f ts, t_sym g us =>
        if Sym_eq_dec f g then
          (fix args_eqb (xs ys : list term) {struct xs} : bool :=
             match xs, ys with
             | [], [] => true
             | x :: xs', y :: ys' =>
                 if term_eqb x y then args_eqb xs' ys' else false
             | _, _ => false
             end) ts us
        else false
    | t_att a t', t_att b u' =>
        if Att_eq_dec a b then term_eqb t' u' else false
    | t_fk k t', t_fk l u' =>
        if Fk_eq_dec k l then term_eqb t' u' else false
    | t_gen g, t_gen h => if Gen_eq_dec g h then true else false
    | t_sk s, t_sk r => if Sk_eq_dec s r then true else false
    | t_obj o ty, t_obj p ty' =>
        if Ty_eq_dec ty ty' then (if Obj_eq_dec o p then true else false)
        else false
    | _, _ => false
    end.

End BaseTerm.

Arguments term_is_var {V Ty Sym Fk Att Gen Sk Obj} _.
Arguments term_head {V Ty Sym Fk Att Gen Sk Obj} _.
Arguments term_args {V Ty Sym Fk Att Gen Sk Obj} _.
Arguments term_of_head {V Ty Sym Fk Att Gen Sk Obj} _ _.
Arguments term_fold {V Ty Sym Fk Att Gen Sk Obj X} _ _ _ _ _ _ _ _.
Arguments term_size {V Ty Sym Fk Att Gen Sk Obj} _.
Arguments term_eqb {V Ty Sym Fk Att Gen Sk Obj} _ _ _ _ _ _ _ _ _ _.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_term.v). Statements only.             *)
(* ------------------------------------------------------------------ *)

(* term_eqb answers true exactly on equal terms. *)
Definition term_eqb_correct : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (t u : term V Ty Sym Fk Att Gen Sk Obj),
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec t u = true
    <-> t = u.

(* Induction on terms in which the arguments of a function symbol all
   have the property. (The principle Coq generates for `term` says
   nothing about them.) *)
Definition term_induction : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (P : term V Ty Sym Fk Att Gen Sk Obj -> Prop),
    (forall x, P (t_var V Ty Sym Fk Att Gen Sk Obj x)) ->
    (forall f args,
        Forall P args -> P (t_sym V Ty Sym Fk Att Gen Sk Obj f args)) ->
    (forall a arg, P arg -> P (t_att V Ty Sym Fk Att Gen Sk Obj a arg)) ->
    (forall k arg, P arg -> P (t_fk V Ty Sym Fk Att Gen Sk Obj k arg)) ->
    (forall g, P (t_gen V Ty Sym Fk Att Gen Sk Obj g)) ->
    (forall s, P (t_sk V Ty Sym Fk Att Gen Sk Obj s)) ->
    (forall o ty, P (t_obj V Ty Sym Fk Att Gen Sk Obj o ty)) ->
    forall t, P t.

(* A term that is not a variable is its head put back on its arguments. *)
Definition term_of_head_args : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (t : term V Ty Sym Fk Att Gen Sk Obj)
         (h : head Ty Sym Fk Att Gen Sk Obj),
    term_head t = Some h -> term_of_head h (term_args t) = Some t.

(* The variables are exactly the terms without a head. *)
Definition term_head_none_iff_var : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (t : term V Ty Sym Fk Att Gen Sk Obj),
    term_head t = None <-> term_is_var t = true.

(* The size of a term is one more than the sizes of its immediate
   subterms together. *)
Definition term_size_args : Prop :=
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (t : term V Ty Sym Fk Att Gen Sk Obj),
    term_size t = S (list_sum (map term_size (term_args t))).
