(* Piece base-sig: algebraic signature = sorts, and function symbols with
   their argument sorts and result sort.
   Sources: paper Def. 4.2 `def:signature`,
   Lean `AlgDB.Syntax.Signature`, CQL `Collage.tys()` / `Collage.syms()`,
   the first loop of `Collage.validate()`, `Util.mk()` / `NiceMap.put`,
   `exp/Sym.java`, and the constructor of `exp/TyExpRaw.java`.*)

From Stdlib Require Import List.
Import ListNotations.

Section BaseSig.

  (* Sorts and function symbols. Any two types. A value of Sym is a
     function symbol itself, whatever identifies it; it need not be a
     bare name (see sig_of_decls at the end of the file). *)
  Variables Ty Sym : Type.

  (* ---------------------------------------------------------------- *)
  (* The data.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* A signature as written down: the sorts, and entries giving, for a
     function symbol, (argument sorts in order, result sort).
     Same shape as CQL's  Set<Ty> tys()  and
     Map<Sym, Pair<List<Ty>, Ty>> syms(); the entry list is read as the
     sequence of put calls that fills that map. *)
  Record base_sig : Type := Build_base_sig {
    sig_sorts : list Ty;
    sig_syms  : list (Sym * (list Ty * Ty))
  }.

  (* "s is a base sort of S". *)
  Definition sig_has_sort (S : base_sig) (s : Ty) : Prop :=
    In s (sig_sorts S).

  (* "f: (s1,...,sn) -> s' in S": S has an entry for f with these
     argument sorts and this result sort. *)
  Definition sig_has_sym (S : base_sig) (f : Sym) (args : list Ty) (res : Ty)
    : Prop :=
    In (f, (args, res)) (sig_syms S).

  (* The entries es give each symbol at most one (dom, cod): two entries
     for the same symbol are the same entry written again. *)
  Definition syms_agree (es : list (Sym * (list Ty * Ty))) : Prop :=
    forall f d1 d2, In (f, d1) es -> In (f, d2) es -> d1 = d2.

  Definition sig_syms_agree (S : base_sig) : Prop :=
    syms_agree (sig_syms S).

  (* Every sort used by the entry e is among ts. *)
  Definition entry_sorts_in (ts : list Ty) (e : Sym * (list Ty * Ty)) : Prop :=
    In (snd (snd e)) ts /\ forall t, In t (fst (snd e)) -> In t ts.

  (* A written-down signature is a signature when
     (1) each function symbol is assigned one list dom(f) and one sort
         cod(f);
     (2) every sort used by an entry is one of the sorts. *)
  Definition base_sig_wf (S : base_sig) : Prop :=
    sig_syms_agree S
    /\ forall f args res,
         sig_has_sym S f args res ->
         sig_has_sort S res /\ forall t, In t args -> sig_has_sort S t.

  (* What the checker below can complain about. *)
  Inductive sig_error : Type :=
  | sig_sym_conflict (f : Sym) (was now : list Ty * Ty)
      (* f already has the entry `was` and is now given the different `now` *)
  | sig_result_undeclared (f : Sym) (t : Ty)  (* result sort t of f is not a sort *)
  | sig_arg_undeclared    (f : Sym) (t : Ty). (* argument sort t of f is not a sort *)

  Inductive sig_check_result : Type :=
  | sig_ok
  | sig_bad (e : sig_error).

  (* When a complaint is true of S. *)
  Definition sig_error_holds (S : base_sig) (e : sig_error) : Prop :=
    match e with
    | sig_sym_conflict f was now =>
        In (f, was) (sig_syms S) /\ In (f, now) (sig_syms S) /\ was <> now
    | sig_result_undeclared f t =>
        exists args, sig_has_sym S f args t /\ ~ sig_has_sort S t
    | sig_arg_undeclared f t =>
        exists args res,
          sig_has_sym S f args res /\ In t args /\ ~ sig_has_sort S t
    end.

  (* When a complaint is the one the check must return: the first fault,
     in this order.
     (a) Conflicts come before everything else. The conflict reported is
         at the earliest entry that disagrees with an entry before it.
     (b) If there is no conflict: the earliest entry that uses an
         undeclared sort; within it the result sort first, then the
         argument sorts from left to right. *)
  Definition sig_first_fault (S : base_sig) (e : sig_error) : Prop :=
    match e with
    | sig_sym_conflict f was now =>
        exists l1 l2 l3,
          sig_syms S = l1 ++ (f, was) :: l2 ++ (f, now) :: l3
          /\ was <> now
          /\ syms_agree (l1 ++ (f, was) :: l2)
    | sig_result_undeclared f t =>
        sig_syms_agree S
        /\ exists l1 args l3,
             sig_syms S = l1 ++ (f, (args, t)) :: l3
             /\ (forall e', In e' l1 -> entry_sorts_in (sig_sorts S) e')
             /\ ~ sig_has_sort S t
    | sig_arg_undeclared f t =>
        sig_syms_agree S
        /\ exists l1 a1 a2 res l3,
             sig_syms S = l1 ++ (f, (a1 ++ t :: a2, res)) :: l3
             /\ (forall e', In e' l1 -> entry_sorts_in (sig_sorts S) e')
             /\ sig_has_sort S res
             /\ (forall u, In u a1 -> sig_has_sort S u)
             /\ ~ sig_has_sort S t
    end.

  (* ---------------------------------------------------------------- *)
  (* The functions. They need to compare sorts and symbols, nothing    *)
  (* else.                                                             *)
  (* ---------------------------------------------------------------- *)

  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.

  (* Is s among the sorts ts? *)
  Fixpoint sort_mem (s : Ty) (ts : list Ty) : bool :=
    match ts with
    | [] => false
    | t :: ts' => if Ty_eq_dec s t then true else sort_mem s ts'
    end.

  (* Are two lists of sorts the same list? *)
  Fixpoint sorts_eqb (xs ys : list Ty) : bool :=
    match xs, ys with
    | [], [] => true
    | x :: xs', y :: ys' =>
        if Ty_eq_dec x y then sorts_eqb xs' ys' else false
    | _, _ => false
    end.

  (* Are two (argument sorts, result sort) the same? *)
  Definition dom_cod_eqb (d1 d2 : list Ty * Ty) : bool :=
    if Ty_eq_dec (snd d1) (snd d2) then sorts_eqb (fst d1) (fst d2) else false.

  (* First sort of args that is not among ts, if any. *)
  Fixpoint first_undeclared (ts : list Ty) (args : list Ty) : option Ty :=
    match args with
    | [] => None
    | a :: args' =>
        if sort_mem a ts then first_undeclared ts args' else Some a
    end.

  (* The first entry of f in es: (dom f, cod f). None when f has none. *)
  Fixpoint sym_lookup (f : Sym) (es : list (Sym * (list Ty * Ty)))
    : option (list Ty * Ty) :=
    match es with
    | [] => None
    | (g, d) :: es' => if Sym_eq_dec f g then Some d else sym_lookup f es'
    end.

  Definition sig_lookup (S : base_sig) (f : Sym) : option (list Ty * Ty) :=
    sym_lookup f (sig_syms S).

  (* dom(f), cod(f), and the arity n of f. None when f is not a symbol. *)
  Definition sig_dom (S : base_sig) (f : Sym) : option (list Ty) :=
    option_map fst (sig_lookup S f).

  Definition sig_cod (S : base_sig) (f : Sym) : option Ty :=
    option_map snd (sig_lookup S f).

  Definition sig_arity (S : base_sig) (f : Sym) : option nat :=
    option_map (@length Ty) (sig_dom S f).

  (* Step 1 of the check, as NiceMap.put: go through the entries in
     order, remembering in `seen` the first entry of each symbol. An
     entry equal to the remembered one is passed over; a different one
     is a conflict. *)
  Fixpoint first_conflict (seen es : list (Sym * (list Ty * Ty)))
    : option sig_error :=
    match es with
    | [] => None
    | (f, d) :: es' =>
        match sym_lookup f seen with
        | Some d0 =>
            if dom_cod_eqb d0 d then first_conflict seen es'
            else Some (sig_sym_conflict f d0 d)
        | None => first_conflict ((f, d) :: seen) es'
        end
    end.

  (* Step 2 of the check, as the first loop of CQL's validate(): entries
     in order; for each, first the result sort, then the argument sorts
     from left to right. *)
  Fixpoint first_bad_sort (ts : list Ty) (es : list (Sym * (list Ty * Ty)))
    : option sig_error :=
    match es with
    | [] => None
    | (f, (args, res)) :: es' =>
        if sort_mem res ts then
          match first_undeclared ts args with
          | Some t => Some (sig_arg_undeclared f t)
          | None => first_bad_sort ts es'
          end
        else Some (sig_result_undeclared f res)
    end.

  (* The check: step 1, then step 2. The first complaint is returned. *)
  Definition base_sig_check (S : base_sig) : sig_check_result :=
    match first_conflict [] (sig_syms S) with
    | Some e => sig_bad e
    | None =>
        match first_bad_sort (sig_sorts S) (sig_syms S) with
        | Some e => sig_bad e
        | None => sig_ok
        end
    end.

End BaseSig.

Arguments Build_base_sig {Ty Sym} _ _.
Arguments sig_sorts {Ty Sym} _.
Arguments sig_syms {Ty Sym} _.
Arguments sig_has_sort {Ty Sym} _ _.
Arguments sig_has_sym {Ty Sym} _ _ _ _.
Arguments syms_agree {Ty Sym} _.
Arguments sig_syms_agree {Ty Sym} _.
Arguments entry_sorts_in {Ty Sym} _ _.
Arguments base_sig_wf {Ty Sym} _.
Arguments sig_sym_conflict {Ty Sym} _ _ _.
Arguments sig_result_undeclared {Ty Sym} _ _.
Arguments sig_arg_undeclared {Ty Sym} _ _.
Arguments sig_ok {Ty Sym}.
Arguments sig_bad {Ty Sym} _.
Arguments sig_error_holds {Ty Sym} _ _.
Arguments sig_first_fault {Ty Sym} _ _.
Arguments sig_lookup {Ty Sym} _ _ _.
Arguments sig_dom {Ty Sym} _ _ _.
Arguments sig_cod {Ty Sym} _ _ _.
Arguments sig_arity {Ty Sym} _ _ _.
Arguments base_sig_check {Ty Sym} _ _ _.

(* ------------------------------------------------------------------ *)
(* Function symbols as CQL's typeside literal makes them.              *)
(* ------------------------------------------------------------------ *)

(* In a CQL typeside literal a function symbol is its name together with
   its (argument sorts, result sort): Sym.Sym(str, ty). *)
Definition cql_sym (Name Ty : Type) : Type := (Name * (list Ty * Ty))%type.

(* The signature of a list of sorts and a list of declarations
   name: (s1,...,sn) -> s', as the TyExpRaw constructor builds it:
   one put of  Sym.Sym(name, type) |-> type  per declaration, in order. *)
Definition sig_of_decls {Name Ty : Type}
    (sorts : list Ty) (decls : list (Name * (list Ty * Ty)))
  : base_sig Ty (cql_sym Name Ty) :=
  Build_base_sig sorts (map (fun d => (d, snd d)) decls).

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_sig.v). Statements only.              *)
(* ------------------------------------------------------------------ *)

(* The check accepts exactly the well-formed signatures. *)
Definition base_sig_check_correct : Prop :=
  forall (Ty Sym : Type)
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (S : base_sig Ty Sym),
    base_sig_check Ty_eq_dec Sym_eq_dec S = sig_ok <-> base_sig_wf S.

(* A complaint from the check is true of the signature. *)
Definition base_sig_check_error_true : Prop :=
  forall (Ty Sym : Type)
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (S : base_sig Ty Sym) (e : sig_error Ty Sym),
    base_sig_check Ty_eq_dec Sym_eq_dec S = sig_bad e -> sig_error_holds S e.

(* Which complaint: the check returns e exactly when e is the first
   fault of the signature. *)
Definition base_sig_check_first_fault : Prop :=
  forall (Ty Sym : Type)
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (S : base_sig Ty Sym) (e : sig_error Ty Sym),
    base_sig_check Ty_eq_dec Sym_eq_dec S = sig_bad e <-> sig_first_fault S e.

(* When each symbol has one (dom, cod), lookup returns exactly the
   entries: dom and cod are functions of the symbol. *)
Definition base_sig_lookup_correct : Prop :=
  forall (Ty Sym : Type)
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (S : base_sig Ty Sym) (f : Sym) (args : list Ty) (res : Ty),
    sig_syms_agree S ->
    (sig_lookup Sym_eq_dec S f = Some (args, res) <-> sig_has_sym S f args res).

(* With CQL's symbols a conflict cannot happen, whatever is declared:
   the symbol already holds its type. *)
Definition sig_of_decls_agree : Prop :=
  forall (Name Ty : Type)
         (sorts : list Ty) (decls : list (Name * (list Ty * Ty))),
    sig_syms_agree (sig_of_decls sorts decls).
