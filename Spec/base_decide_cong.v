(* Piece base-decide-cong: CQL's congruence decider
   (CongruenceProverUniform), in the common form of a decider
   (Spec.base_decide), built from the theory record of
   Spec.base_decide_free (kb_theory).
   Building refuses a theory that is not well-sorted, and then a theory
   with an equation that has variables ("Congruence closure does not work
   with universal quantification."). Otherwise it collects the terms the
   Java registers, puts them into classes (the congruence closure of the
   equations over those terms), and builds the table of classes. A
   question with variables is refused (cong_nonground_question_msg); a
   ground question is answered by
   comparing classes when both terms were registered, and otherwise by
   comparing normal forms computed through the table, as the Java does.
   Not here: the rest of CQL's wrapper KBtoDP (its first step is
   base_decide's same_term_first), the simplification of the collage,
   external values and `add`, the triviality check, the choice of this
   decider under `auto`, and whether the answers agree with the paper's
   relation (piece base-decide-sound).
   Sources: CQL
   `CongruenceProverUniform.java`, `KBExp.java`, `KBTheory.java`,
   `UnionFind.java`, `Collage.toKB`, `KBExpFactoryNewImpl.java`.*)

From Stdlib Require Import List PeanoNat Bool String.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.
From CqlCoq Require Import Spec.base_decide_free.

(* Coq warns that no "All" scheme is registered for a type nested in
   list. Nothing here uses such a scheme. *)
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
(* Messages.                                                           *)
(* ------------------------------------------------------------------ *)

(* CQL's message when the constructor meets an equation with a
   non-empty context (CongruenceProverUniform constructor). *)
Definition cong_universal_msg : string :=
  "Congruence closure does not work with universal quantification."%string.

(* CQL's message when a question has a non-empty context
   (CongruenceProverUniform.eq). *)
Definition cong_nonground_question_msg : string :=
  "Congruence prover can only be used with ground equations."%string.

(* Our message (not CQL's text) for a theory that is not well-sorted:
   CQL refuses such a theory in KBTheory.validate, run by Collage.toKB
   before this decider is built, or the constructor throws a Java
   exception on it. *)
Definition cong_ill_sorted_theory_msg : string :=
  "the theory is not well-sorted"%string.

(* Our message (not CQL's text) for a ground question whose two terms
   are not well-sorted terms of one sort; on such a question CQL's eq
   throws a Java exception or reads undefined entries. *)
Definition cong_ill_sorted_question_msg : string :=
  "the two terms are not well-sorted terms of one sort"%string.

(* Our message for the closure loop running past its bound. The bound
   is the number of registered terms, which is never too small; the
   message exists so that the function is total without a made-up
   answer. *)
Definition cong_bound_msg : string :=
  "congruence closure did not finish within its bound"%string.

(* ------------------------------------------------------------------ *)
(* A small list helper.                                                *)
(* ------------------------------------------------------------------ *)

(* The first Some that f gives on the elements of l, in order. *)
Fixpoint first_some {A B : Type} (f : A -> option B) (l : list A)
    : option B :=
  match l with
  | [] => None
  | x :: l' =>
      match f x with
      | Some y => Some y
      | None => first_some f l'
      end
  end.

(* ------------------------------------------------------------------ *)
(* Normal forms. CQL's nf returns either a fresh constant standing for *)
(* a class (KBExpFactory.freshConst) or a head applied to normal forms *)
(* (KBExpFactory.KBApp).                                               *)
(* ------------------------------------------------------------------ *)

Inductive cong_nf (Ty Sym Fk Att Gen Sk Obj : Type) : Type :=
| cnf_class (k : nat)
| cnf_app (h : head Ty Sym Fk Att Gen Sk Obj)
          (args : list (cong_nf Ty Sym Fk Att Gen Sk Obj)).

Arguments cnf_class {Ty Sym Fk Att Gen Sk Obj} k.
Arguments cnf_app {Ty Sym Fk Att Gen Sk Obj} h args.

Section CongDecider.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation nf := (cong_nf Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation theory := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation sym_entry := (hd * (list srt * srt))%type.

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
  (* Equality tests.                                                   *)
  (* ---------------------------------------------------------------- *)

  (* Same sort (CQL: Chc.equals): both types and equal, or both
     entities and equal. *)
  Definition srt_eqb (s1 s2 : srt) : bool :=
    match s1, s2 with
    | inl a, inl b => if Ty_eq_dec a b then true else false
    | inr a, inr b => if En_eq_dec a b then true else false
    | _, _ => false
    end.

  (* Same head (CQL: Head.equals2): same case and same thing held; an
     external value compares its value and its type. *)
  Definition head_eqb (h1 h2 : hd) : bool :=
    match h1, h2 with
    | h_sym f, h_sym g => if Sym_eq_dec f g then true else false
    | h_fk k, h_fk l => if Fk_eq_dec k l then true else false
    | h_att a, h_att b => if Att_eq_dec a b then true else false
    | h_gen g, h_gen h => if Gen_eq_dec g h then true else false
    | h_sk s, h_sk r => if Sk_eq_dec s r then true else false
    | h_obj o ty, h_obj p ty' =>
        if Ty_eq_dec ty ty' then (if Obj_eq_dec o p then true else false)
        else false
    | _, _ => false
    end.

  (* Same term: base-term's term_eqb (CQL: equals2). *)
  Definition tm_eqb (t u : tm) : bool :=
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
             Gen_eq_dec Sk_eq_dec Obj_eq_dec t u.

  Fixpoint nat_list_eqb (xs ys : list nat) : bool :=
    match xs, ys with
    | [], [] => true
    | x :: xs', y :: ys' => Nat.eqb x y && nat_list_eqb xs' ys'
    | _, _ => false
    end.

  (* Same normal form (CQL: Term.equals on the terms nf returns). *)
  Fixpoint cong_nf_eqb (x y : nf) {struct x} : bool :=
    match x, y with
    | cnf_class k, cnf_class l => Nat.eqb k l
    | cnf_app h xs, cnf_app g ys =>
        head_eqb h g &&
        (fix args_eqb (xs ys : list nf) {struct xs} : bool :=
           match xs, ys with
           | [], [] => true
           | x' :: xs', y' :: ys' => cong_nf_eqb x' y' && args_eqb xs' ys'
           | _, _ => false
           end) xs ys
    | _, _ => false
    end.

  (* ---------------------------------------------------------------- *)
  (* Looking things up.                                                *)
  (* ---------------------------------------------------------------- *)

  Definition srt_mem (s : srt) (l : list srt) : bool :=
    existsb (srt_eqb s) l.

  (* KBTheory.syms.get(h): the first entry for h. *)
  Fixpoint sym_lookup (h : hd) (l : list sym_entry)
      : option (list srt * srt) :=
    match l with
    | [] => None
    | (h', e) :: l' => if head_eqb h h' then Some e else sym_lookup h l'
    end.

  (* The context's sort for a variable: the first entry for it. *)
  Fixpoint ctx_lookup (x : V) (c : dp_ctx V Ty En) : option srt :=
    match c with
    | [] => None
    | (y, s) :: c' => if V_eq_dec x y then Some s else ctx_lookup x c'
    end.

  (* ---------------------------------------------------------------- *)
  (* The sort of a term against the symbol table (CQL: KBExp.type).    *)
  (* A variable has the sort the context gives it; a term with a head  *)
  (* has the head's result sort when the head is in the table and the  *)
  (* arguments, as many as the table says, have the argument sorts the *)
  (* table says. None otherwise.                                       *)
  (* ---------------------------------------------------------------- *)

  Fixpoint kb_sort (syms : list sym_entry) (c : dp_ctx V Ty En) (t : tm)
      {struct t} : option srt :=
    match t with
    | t_var x => ctx_lookup x c
    | t_sym f args =>
        match sym_lookup (h_sym f) syms with
        | Some (ss, r) =>
            if (fix args_ok (ts : list tm) (ss : list srt) {struct ts}
                    : bool :=
                  match ts, ss with
                  | [], [] => true
                  | u :: ts', s :: ss' =>
                      match kb_sort syms c u with
                      | Some s' => srt_eqb s s' && args_ok ts' ss'
                      | None => false
                      end
                  | _, _ => false
                  end) args ss
            then Some r else None
        | None => None
        end
    | t_att a u =>
        match sym_lookup (h_att a) syms with
        | Some ([s], r) =>
            match kb_sort syms c u with
            | Some s' => if srt_eqb s s' then Some r else None
            | None => None
            end
        | _ => None
        end
    | t_fk k u =>
        match sym_lookup (h_fk k) syms with
        | Some ([s], r) =>
            match kb_sort syms c u with
            | Some s' => if srt_eqb s s' then Some r else None
            | None => None
            end
        | _ => None
        end
    | t_gen g =>
        match sym_lookup (h_gen g) syms with
        | Some ([], r) => Some r
        | _ => None
        end
    | t_sk s =>
        match sym_lookup (h_sk s) syms with
        | Some ([], r) => Some r
        | _ => None
        end
    | t_obj o ty =>
        match sym_lookup (h_obj o ty) syms with
        | Some ([], r) => Some r
        | _ => None
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* What building checks.                                             *)
  (* ---------------------------------------------------------------- *)

  (* The argument count each kind of head gets in Collage.toKB: one for
     an attribute or a foreign key, none for a generator, a labelled
     null or an external value, any for a typeside symbol. *)
  Definition shape_ok (h : hd) (ss : list srt) : bool :=
    match h with
    | h_sym _ => true
    | h_att _ | h_fk _ => Nat.eqb (List.length ss) 1
    | h_gen _ | h_sk _ | h_obj _ _ => Nat.eqb (List.length ss) 0
    end.

  (* KBTheory.validate on one symbol: its result sort and argument
     sorts are declared; and the shape above. *)
  Definition sym_entry_ok (tys : list srt) (e : sym_entry) : bool :=
    let '(h, (ss, r)) := e in
    srt_mem r tys && forallb (fun s => srt_mem s tys) ss && shape_ok h ss.

  (* KBTheory.validate on one equation: the context's sorts are
     declared, and both sides have a sort, the same one. *)
  Definition eq_ok (th : theory) (e : kb_eq V Ty En Sym Fk Att Gen Sk Obj)
      : bool :=
    let '(c, l, r) := e in
    forallb (fun p => srt_mem (snd p) (kb_tys th)) c &&
    match kb_sort (kb_syms th) c l, kb_sort (kb_syms th) c r with
    | Some s1, Some s2 => srt_eqb s1 s2
    | _, _ => false
    end.

  (* The theory is well-sorted. *)
  Definition cong_theory_ok (th : theory) : bool :=
    forallb (sym_entry_ok (kb_tys th)) (kb_syms th) &&
    forallb (eq_ok th) (kb_eqs th).

  (* Every equation has an empty context (CQL: the constructor's test
     !eq.first.isEmpty(); also Collage.isGround). *)
  Definition cong_ground (th : theory) : bool :=
    forallb (fun e : kb_eq V Ty En Sym Fk Att Gen Sk Obj =>
               match fst (fst e) with
               | [] => true
               | _ :: _ => false
               end)
            (kb_eqs th).

  (* ---------------------------------------------------------------- *)
  (* The terms the constructor registers (the keys of `pred`).         *)
  (* ---------------------------------------------------------------- *)

  (* A term and all its subterms (KBExp.allSubExps0 registers these). *)
  Fixpoint subterms (t : tm) : list tm :=
    t :: match t with
         | t_sym _ args =>
             (fix go (ts : list tm) : list tm :=
                match ts with
                | [] => []
                | u :: ts' => subterms u ++ go ts'
                end) args
         | t_att _ u | t_fk _ u => subterms u
         | _ => []
         end.

  (* The symbol table with each head once: its first entry (the entry
     sym_lookup reads). *)
  Fixpoint first_entries (seen : list hd) (l : list sym_entry)
      : list sym_entry :=
    match l with
    | [] => []
    | (h, e) :: l' =>
        if existsb (head_eqb h) seen then first_entries seen l'
        else (h, e) :: first_entries (h :: seen) l'
    end.

  Definition sym_table (th : theory) : list sym_entry :=
    first_entries [] (kb_syms th).

  (* Every symbol with no arguments, as a term (constructor, second
     loop: KBApp(c, [])). *)
  Definition const_terms (tbl : list sym_entry) : list tm :=
    flat_map (fun e : sym_entry =>
                let '(h, (ss, _)) := e in
                match ss with
                | [] =>
                    match @term_of_head V Ty Sym Fk Att Gen Sk Obj h [] with
                    | Some t => [t]
                    | None => []
                    end
                | _ :: _ => []
                end) tbl.

  (* For every symbol c with one argument, of sort s, and every symbol d
     with no arguments and result sort s, the term c(d) and its subterms
     (constructor, fourth loop). *)
  Definition unary_terms (tbl : list sym_entry) : list tm :=
    flat_map (fun e : sym_entry =>
      let '(c, (ss, _)) := e in
      match ss with
      | [s] =>
          flat_map (fun e' : sym_entry =>
            let '(d, (ds, r)) := e' in
            match ds with
            | [] =>
                if srt_eqb r s then
                  match @term_of_head V Ty Sym Fk Att Gen Sk Obj d [] with
                  | Some dt =>
                      match @term_of_head V Ty Sym Fk Att Gen Sk Obj c [dt] with
                      | Some ct => subterms ct
                      | None => []
                      end
                  | None => []
                  end
                else []
            | _ :: _ => []
            end) tbl
      | _ => []
      end) tbl.

  (* Each term once. *)
  Fixpoint nodup_terms (l : list tm) : list tm :=
    match l with
    | [] => []
    | t :: l' =>
        if existsb (tm_eqb t) l' then nodup_terms l' else t :: nodup_terms l'
    end.

  (* All registered terms: the subterms of both sides of every equation
     (first loop), the constants (second loop), the c(d) terms (fourth
     loop). *)
  Definition cong_terms (th : theory) : list tm :=
    nodup_terms
      (flat_map (fun e : kb_eq V Ty En Sym Fk Att Gen Sk Obj =>
                   let '(_, l, r) := e in subterms l ++ subterms r)
                (kb_eqs th)
       ++ const_terms (sym_table th)
       ++ unary_terms (sym_table th)).

  (* Position of a term in a list (UnionFind.iso2 / findNoAdd's lookup;
     None for a term that is not there, CQL's -1). *)
  Fixpoint index_from (t : tm) (l : list tm) (i : nat) : option nat :=
    match l with
    | [] => None
    | u :: l' => if tm_eqb t u then Some i else index_from t l' (S i)
    end.

  Definition index_of (t : tm) (l : list tm) : option nat :=
    index_from t l 0.

  (* ---------------------------------------------------------------- *)
  (* Classes. A partition of the registered terms is a list of class   *)
  (* ids, one per term, in the order of the terms: two terms are in    *)
  (* one class when they have the same id (CQL: UnionFind.connected,   *)
  (* or equal roots from findNoAdd).                                   *)
  (* ---------------------------------------------------------------- *)

  Definition cls (p : list nat) (i : nat) : nat := nth i p i.

  (* Join the classes a and b (CQL: UnionFind.union). *)
  Definition union (p : list nat) (a b : nat) : list nat :=
    map (fun k => if Nat.eqb k b then a else k) p.

  (* A registered term as the Java's merge loop sees it: its head, and
     the positions of its arguments among the registered terms. *)
  Definition node (regs : list tm) (u : tm) : option hd * list (option nat) :=
    (term_head u, map (fun a => index_of a regs) (term_args u)).

  Fixpoint args_same (p : list nat) (xs ys : list (option nat)) : bool :=
    match xs, ys with
    | [], [] => true
    | Some i :: xs', Some j :: ys' =>
        Nat.eqb (cls p i) (cls p j) && args_same p xs' ys'
    | _, _ => false
    end.

  (* Two registered terms are congruent: same head, and arguments in
     the same classes position by position (CQL: merge1's test
     x.f().equals(y.f()) followed by congruent(x, y)). *)
  Definition congruent (p : list nat)
      (n1 n2 : option hd * list (option nat)) : bool :=
    match n1, n2 with
    | (Some h1, a1), (Some h2, a2) => head_eqb h1 h2 && args_same p a1 a2
    | _, _ => false
    end.

  (* Some two congruent terms in different classes, as the two class
     ids; None when there are none. *)
  Definition find_pair (p : list nat)
      (ins : list (nat * (option hd * list (option nat))))
      : option (nat * nat) :=
    first_some (fun x : nat * (option hd * list (option nat)) =>
      let '(i, ni) := x in
      first_some (fun y : nat * (option hd * list (option nat)) =>
        let '(j, nj) := y in
        if negb (Nat.eqb (cls p i) (cls p j)) && congruent p ni nj
        then Some (cls p i, cls p j) else None) ins) ins.

  (* Join congruent classes until none are left. Every join removes a
     class, so `count` = the number of registered terms is enough;
     running past it is reported, not hidden. *)
  Fixpoint close (ins : list (nat * (option hd * list (option nat))))
      (count : nat) (p : list nat) : option (list nat) :=
    match find_pair p ins with
    | None => Some p
    | Some (a, b) =>
        match count with
        | 0 => None
        | S count' => close ins count' (union p a b)
        end
    end.

  (* The equations joined (CQL: doCong's merge1(eq.second, eq.third)
     for each equation). *)
  Definition join_equations (regs : list tm)
      (eqs : list (kb_eq V Ty En Sym Fk Att Gen Sk Obj)) (p : list nat)
      : list nat :=
    fold_left (fun p e =>
                 let '(_, l, r) := e in
                 match index_of l regs, index_of r regs with
                 | Some i, Some j => union p (cls p i) (cls p j)
                 | _, _ => p
                 end) eqs p.

  (* The registered terms and their partition: each term in a class of
     its own, the equations joined, then congruent classes joined until
     none are left. *)
  Definition cong_closure (th : theory) : option (list tm * list nat) :=
    let regs := cong_terms th in
    let ins := combine (seq 0 (List.length regs)) (map (node regs) regs) in
    match close ins (List.length regs)
                (join_equations regs (kb_eqs th) (seq 0 (List.length regs))) with
    | Some p => Some (regs, p)
    | None => None
    end.

  (* ---------------------------------------------------------------- *)
  (* The table g of doCong: for each registered term with head c, the  *)
  (* entry (c, classes of its arguments) |-> its class.                *)
  (* ---------------------------------------------------------------- *)

  Fixpoint all_some (l : list (option nat)) : option (list nat) :=
    match l with
    | [] => Some []
    | Some i :: l' =>
        match all_some l' with
        | Some ks => Some (i :: ks)
        | None => None
        end
    | None :: _ => None
    end.

  Definition cong_table (regs : list tm) (p : list nat)
      : list (hd * list nat * nat) :=
    flat_map (fun x : nat * (option hd * list (option nat)) =>
      let '(i, (oh, args)) := x in
      match oh, all_some args with
      | Some h, Some ks => [(h, map (cls p) ks, cls p i)]
      | _, _ => []
      end) (combine (seq 0 (List.length regs)) (map (node regs) regs)).

  Definition table_lookup (tbl : list (hd * list nat * nat)) (h : hd)
      (ks : list nat) : option nat :=
    first_some (fun x : hd * list nat * nat =>
      let '(h', ks', k) := x in
      if head_eqb h h' && nat_list_eqb ks ks' then Some k else None) tbl.

  (* ---------------------------------------------------------------- *)
  (* Normal forms (CQL: nf). The arguments are put in normal form      *)
  (* first; if they are all classes and the table has the head with    *)
  (* those classes, the answer is that class, otherwise the head       *)
  (* applied to the arguments' normal forms. A variable has none.      *)
  (* ---------------------------------------------------------------- *)

  Fixpoint nf_classes (l : list nf) : option (list nat) :=
    match l with
    | [] => Some []
    | cnf_class k :: l' =>
        match nf_classes l' with
        | Some ks => Some (k :: ks)
        | None => None
        end
    | cnf_app _ _ :: _ => None
    end.

  Definition nf_finish (tbl : list (hd * list nat * nat)) (h : hd)
      (l : list nf) : nf :=
    match nf_classes l with
    | Some ks =>
        match table_lookup tbl h ks with
        | Some k => cnf_class k
        | None => cnf_app h l
        end
    | None => cnf_app h l
    end.

  Fixpoint cong_nf_of (tbl : list (hd * list nat * nat)) (t : tm)
      {struct t} : option nf :=
    match t with
    | t_var _ => None
    | t_sym f args =>
        match (fix go (ts : list tm) : option (list nf) :=
                 match ts with
                 | [] => Some []
                 | u :: ts' =>
                     match cong_nf_of tbl u, go ts' with
                     | Some x, Some xs => Some (x :: xs)
                     | _, _ => None
                     end
                 end) args with
        | Some l => Some (nf_finish tbl (h_sym f) l)
        | None => None
        end
    | t_att a u =>
        match cong_nf_of tbl u with
        | Some x => Some (nf_finish tbl (h_att a) [x])
        | None => None
        end
    | t_fk k u =>
        match cong_nf_of tbl u with
        | Some x => Some (nf_finish tbl (h_fk k) [x])
        | None => None
        end
    | t_gen g => Some (nf_finish tbl (h_gen g) [])
    | t_sk s => Some (nf_finish tbl (h_sk s) [])
    | t_obj o ty => Some (nf_finish tbl (h_obj o ty) [])
    end.

  (* ---------------------------------------------------------------- *)
  (* The question (CQL: CongruenceProverUniform.eq).                   *)
  (* ---------------------------------------------------------------- *)

  Definition cong_question (th : theory) (regs : list tm) (p : list nat)
      : question_fn V Ty En Sym Fk Att Gen Sk Obj :=
    fun c lhs rhs =>
      match c with
      | _ :: _ => d_undecided (dr_cannot cong_nonground_question_msg)
      | [] =>
          match kb_sort (kb_syms th) [] lhs, kb_sort (kb_syms th) [] rhs with
          | Some s1, Some s2 =>
              if srt_eqb s1 s2 then
                match index_of lhs regs, index_of rhs regs with
                | Some i, Some j =>
                    if Nat.eqb (cls p i) (cls p j) then d_equal
                    else d_not_equal
                | _, _ =>
                    match cong_nf_of (cong_table regs p) lhs,
                          cong_nf_of (cong_table regs p) rhs with
                    | Some x, Some y =>
                        if cong_nf_eqb x y then d_equal else d_not_equal
                    | _, _ =>
                        d_undecided (dr_cannot cong_ill_sorted_question_msg)
                    end
                end
              else d_undecided (dr_cannot cong_ill_sorted_question_msg)
          | _, _ => d_undecided (dr_cannot cong_ill_sorted_question_msg)
          end
      end.

  (* ---------------------------------------------------------------- *)
  (* The decider. The step limit is not read: everything above stops.  *)
  (* ---------------------------------------------------------------- *)

  Definition cong_decider
      : decider V Ty En Sym Fk Att Gen Sk Obj theory :=
    fun _ th =>
      if negb (cong_theory_ok th) then
        built_refused (dr_cannot cong_ill_sorted_theory_msg)
      else if negb (cong_ground th) then
        built_refused (dr_cannot cong_universal_msg)
      else
        match cong_closure th with
        | Some (regs, p) => built_ok (cong_question th regs p)
        | None => built_refused (dr_cannot cong_bound_msg)
        end.

End CongDecider.

Arguments srt_eqb {Ty En} Ty_eq_dec En_eq_dec s1 s2.
Arguments kb_sort {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec syms c t.
Arguments cong_theory_ok {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th.
Arguments cong_ground {V Ty En Sym Fk Att Gen Sk Obj} th.
Arguments cong_terms {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th.
Arguments cong_closure {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th.
Arguments cong_question {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec th regs p _ _ _.
Arguments cong_decider {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec _ th.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_decide_cong.v). Statements only.      *)
(* ------------------------------------------------------------------ *)

(* Building refuses exactly when the theory is not well-sorted or has
   an equation with variables. In particular the closure loop never
   runs past its bound. *)
Definition cong_refuses_iff : Prop :=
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
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj),
    (exists why,
       cong_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th
       = built_refused why)
    <-> (cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                        Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th = false
         \/ cong_ground th = false).

(* A well-sorted theory with an equation that has variables is refused
   with CQL's message. *)
Definition cong_refuses_universal : Prop :=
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
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj),
    cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                   Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th = true ->
    cong_ground th = false ->
    cong_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th
    = built_refused (dr_cannot cong_universal_msg).

(* Once built, a question with a non-empty context is refused with
   CQL's message. *)
Definition cong_question_nonground : Prop :=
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
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    cong_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th
    = built_ok q ->
    c <> [] ->
    q c lhs rhs = d_undecided (dr_cannot cong_nonground_question_msg).

(* Once built, a ground question whose two terms are well-sorted terms
   of one sort is decided: "equal" or "not equal", never "did not
   decide". *)
Definition cong_built_decides : Prop :=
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
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj) (s : Ty + En),
    cong_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th
    = built_ok q ->
    kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
            Sk_eq_dec Obj_eq_dec En_eq_dec (kb_syms th) [] lhs = Some s ->
    kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
            Sk_eq_dec Obj_eq_dec En_eq_dec (kb_syms th) [] rhs = Some s ->
    answer_decided (q [] lhs rhs) = true.

(* Once built, a ground question whose two terms are not well-sorted
   terms of one sort is refused, with our message. *)
Definition cong_question_ill_sorted : Prop :=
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
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    cong_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th
    = built_ok q ->
    ~ (exists s : Ty + En,
         kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                 Sk_eq_dec Obj_eq_dec En_eq_dec (kb_syms th) [] lhs = Some s /\
         kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                 Sk_eq_dec Obj_eq_dec En_eq_dec (kb_syms th) [] rhs = Some s) ->
    q [] lhs rhs = d_undecided (dr_cannot cong_ill_sorted_question_msg).

(* Once built, the two sides of every equation are "equal". *)
Definition cong_equations_equal : Prop :=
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
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (l r : term V Ty Sym Fk Att Gen Sk Obj),
    cong_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th
    = built_ok q ->
    In (c, l, r) (kb_eqs th) ->
    q [] l r = d_equal.

(* Once built, a well-sorted ground term is "equal" to itself. *)
Definition cong_refl : Prop :=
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
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (t : term V Ty Sym Fk Att Gen Sk Obj) (s : Ty + En),
    cong_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th
    = built_ok q ->
    kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
            Sk_eq_dec Obj_eq_dec En_eq_dec (kb_syms th) [] t = Some s ->
    q [] t t = d_equal.

(* Once built, the answer does not depend on the order of the two
   terms. *)
Definition cong_symmetric : Prop :=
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
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    cong_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th
    = built_ok q ->
    q c lhs rhs = q c rhs lhs.

(* The answer does not depend on the step limit. *)
Definition cong_ignores_fuel : Prop :=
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
         (fuel fuel' : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (c : dp_ctx V Ty En) (lhs rhs : term V Ty Sym Fk Att Gen Sk Obj),
    decide (cong_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                         Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec) fuel th c lhs rhs
    = decide (cong_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                           Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec) fuel' th c lhs rhs.
