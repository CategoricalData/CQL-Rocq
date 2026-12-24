(* Piece base-trivial-check: CQL's triviality check (CqlProver.java,
   the block guarded by doTrivialityCheck, run once CQL's prover `dpkb` has
   been built from a typeside's or a schema's collage).
   For each sort that has a closed term (KBTheory.inhabGen), CQL's
   prover is asked whether two fresh variables of that sort are equal.
   The sorts it answers "equal" for are the trivial sorts; if there is
   one, the typeside or schema is refused ("Trivial sorts detected").
   If any question throws, the whole check refuses ("Error in
   triviality check:..."). The check runs only when the entry point
   asks for it (typeside and schema, not instance), the option
   triviality_check_best_effort is true (its default) and CQL's prover
   says it supports the check.
   Not here: building or choosing CQL's prover (`auto`, reorientation),
   simplifying the collage before CQL's prover is built, the typeside's
   dont_validate_unsafe (which skips CQL's prover entirely), and
   validation of the collage or theory.
   Sources: CQL CqlProver.java, KBTheory.inhabGen, DPKB.java,
   Collage.toKB, CqlOptions, supportsTrivialityCheck of CQL's provers;
   paper Def. 4.16; Lean `Provable`.*)

From Stdlib Require Import List String Ascii Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_decide_free.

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
(* When the check runs.                                                *)
(* ------------------------------------------------------------------ *)

(* The three ways CQL builds CQL's prover (CqlProver.createTypeSide,
   createSchema, createInstance). Each passes its own value of
   doTrivialityCheck to the constructor. *)
Inductive prover_entry : Type :=
| pe_typeside
| pe_schema
| pe_instance.

(* doTrivialityCheck: true for a typeside and a schema, false for an
   instance. *)
Definition entry_does_check (e : prover_entry) : bool :=
  match e with
  | pe_typeside => true
  | pe_schema => true
  | pe_instance => false
  end.

(* The default of the option triviality_check_best_effort
   (CqlOptions: `case triviality_check_best_effort -> true;`). *)
Definition triviality_check_default : bool := true.

(* ------------------------------------------------------------------ *)
(* CQL's messages.                                                     *)
(* ------------------------------------------------------------------ *)

Definition triv_newline : string := String (ascii_of_nat 10) EmptyString.

(* "Error in triviality check: " + e.getMessage()
   + "\nConsider setting the option triviality_check_best_effort = false" *)
Definition triv_error_prefix : string :=
  "Error in triviality check: "%string.

Definition triv_error_suffix : string :=
  String.append triv_newline
    "Consider setting the option triviality_check_best_effort = false"%string.

Definition triv_error_text (msg : string) : string :=
  String.append triv_error_prefix (String.append msg triv_error_suffix).

(* "Trivial sorts detected: " + Util.map(trivial, Chc::toStringMash).
   The list is printed as Java prints a list: "[" elements separated by
   ", " "]". Each sort is printed by `show` (toStringMash: the type's or
   the entity's own name). *)
Definition trivial_sorts_prefix : string :=
  "Trivial sorts detected: "%string.

Definition trivial_sorts_text {Ty En : Type} (show : Ty + En -> string)
    (ss : list (Ty + En)) : string :=
  String.append trivial_sorts_prefix
    (String.append "["%string
       (String.append (String.concat ", "%string (map show ss)) "]"%string)).

(* ------------------------------------------------------------------ *)
(* The result of the check.                                            *)
(* ------------------------------------------------------------------ *)

(* What the check says.
     triv_ok          the check passes, or it does not run
                      (CQL: no exception from this block)
     triv_trivial ss  CQL's prover answered "equal" for each sort in ss,
                      and ss is not empty
                      (CQL: "Trivial sorts detected: " + ss)
     triv_error why   a question was not decided; `why` is
                      CQL's prover's reason
                      (CQL: "Error in triviality check: " + message)
     triv_not_fresh   the two variable names passed in are not two
                      different names absent from the theory's
                      equations, so the question would not be CQL's
                      question; nothing was asked *)
Inductive triv_result (Ty En : Type) : Type :=
| triv_ok
| triv_trivial (ss : list (Ty + En))
| triv_error (why : decide_reason)
| triv_not_fresh.

Arguments triv_ok {Ty En}.
Arguments triv_trivial {Ty En} ss.
Arguments triv_error {Ty En} why.
Arguments triv_not_fresh {Ty En}.

(* ------------------------------------------------------------------ *)
(* The check.                                                          *)
(* ------------------------------------------------------------------ *)

Section TrivialityCheck.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation sym_entry := (hd * (list srt * srt))%type.
  Local Abbreviation theory := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).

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
  Definition triv_srt_eqb (s1 s2 : srt) : bool :=
    match s1, s2 with
    | inl a, inl b => if Ty_eq_dec a b then true else false
    | inr a, inr b => if En_eq_dec a b then true else false
    | _, _ => false
    end.

  Definition triv_srt_mem (s : srt) (l : list srt) : bool :=
    existsb (triv_srt_eqb s) l.

  (* Same head: same case and same thing held; an external value
     compares its value and its type. *)
  Definition triv_head_eqb (h1 h2 : hd) : bool :=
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

  (* ---------------------------------------------------------------- *)
  (* The sorts that are asked about: KBTheory.inhabGen.                *)
  (* ---------------------------------------------------------------- *)

  (* The symbol table as a map: each head once, with its first entry
     (the list is read as the sequence of entries filling CQL's map;
     the first entry of a key counts, as everywhere in this project). *)
  Fixpoint syms_first_from (seen : list hd) (l : list sym_entry)
      : list sym_entry :=
    match l with
    | [] => []
    | e :: l' =>
        if existsb (triv_head_eqb (fst e)) seen
        then syms_first_from seen l'
        else e :: syms_first_from (fst e :: seen) l'
    end.

  Definition syms_first (l : list sym_entry) : list sym_entry :=
    syms_first_from [] l.

  (* One pass of inhabGen1: go through the symbols in order; a symbol
     whose argument sorts are all already in the set adds its result
     sort. The set grows during the pass, as CQL's `ret.add` does. The
     boolean says whether anything was added (CQL: `changed`). *)
  Fixpoint inhab_pass (es : list sym_entry) (inh : list srt)
      : list srt * bool :=
    match es with
    | [] => (inh, false)
    | (_, (args, r)) :: es' =>
        if forallb (fun t => triv_srt_mem t inh) args
        then
          if triv_srt_mem r inh
          then inhab_pass es' inh
          else let (inh', _) := inhab_pass es' (inh ++ [r]) in (inh', true)
        else inhab_pass es' inh
    end.

  (* inhabGen: repeat passes while a pass adds something. Each pass that
     adds something adds a result sort of a symbol, so after at most as
     many changing passes as there are symbols a pass adds nothing; the
     bound `n` given by inhab_sorts is one more than that. *)
  Fixpoint inhab_iter (n : nat) (es : list sym_entry) (inh : list srt)
      : list srt :=
    match n with
    | O => inh
    | S n' =>
        let (inh', changed) := inhab_pass es inh in
        if changed then inhab_iter n' es inh' else inh'
    end.

  (* KBTheory.inhabGen(): start from the empty set. *)
  Definition inhab_sorts (syms : list sym_entry) : list srt :=
    let es := syms_first syms in
    inhab_iter (S (List.length es)) es [].

  (* What inhabGen computes, said as a rule: a sort has a closed term
     when some symbol (in the map's sense) has it as result sort and
     every argument sort of that symbol has a closed term. *)
  Inductive sort_inhabited (syms : list sym_entry) : srt -> Prop :=
  | si_sym (h : hd) (args : list srt) (r : srt) :
      In (h, (args, r)) (syms_first syms) ->
      (forall a, In a args -> sort_inhabited syms a) ->
      sort_inhabited syms r.

  (* ---------------------------------------------------------------- *)
  (* The two fresh variables.                                          *)
  (* ---------------------------------------------------------------- *)

  (* The variables of a term, left to right. *)
  Definition term_vars (t : tm) : list V :=
    @term_fold V Ty Sym Fk Att Gen Sk Obj (list V)
      (fun v => [v])
      (fun _ _ => [])
      (fun _ ls => List.concat ls)
      (fun _ l => l)
      (fun _ l => l)
      (fun _ => [])
      (fun _ => [])
      t.

  (* Every variable an equation of the theory mentions: its context's
     variables and the variables of both sides. *)
  Definition kb_eq_vars (e : kb_eq V Ty En Sym Fk Att Gen Sk Obj)
      : list V :=
    match e with
    | (c, l, r) => map fst c ++ term_vars l ++ term_vars r
    end.

  Definition theory_vars (th : theory) : list V :=
    flat_map kb_eq_vars (kb_eqs th).

  Definition v_mem (v : V) (l : list V) : bool :=
    existsb (fun w => if V_eq_dec v w then true else false) l.

  (* CQL takes two new names (Util.uniqueName, random UUIDs). What the
     check needs of them: they differ, and no equation of the theory
     mentions either. *)
  Definition fresh_pair_ok (x y : V) (th : theory) : bool :=
    (if V_eq_dec x y then false else true)
    && negb (v_mem x (theory_vars th))
    && negb (v_mem y (theory_vars th)).

  (* ---------------------------------------------------------------- *)
  (* The question for one sort, and the loop.                          *)
  (* ---------------------------------------------------------------- *)

  (* m.put(x, sort); m.put(y, sort);  dpkb.eq(m, KBVar(x), KBVar(y)) *)
  Definition triv_ctx (x y : V) (s : srt) : dp_ctx V Ty En :=
    [(x, s); (y, s)].

  Definition triv_ask (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
      (x y : V) (s : srt) : decide_answer :=
    q (triv_ctx x y s) (t_var x) (t_var y).

  (* The loop over the sorts: "equal" adds the sort to the trivial
     list, "not equal" goes on, "did not decide" stops the loop with
     CQL's prover's reason (CQL: the exception leaves the loop and is caught
     outside it). The trivial sorts are kept in the order asked. *)
  Fixpoint triv_scan (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
      (x y : V) (ss : list srt) : decide_reason + list srt :=
    match ss with
    | [] => inr []
    | s :: ss' =>
        match triv_ask q x y s with
        | d_equal =>
            match triv_scan q x y ss' with
            | inl why => inl why
            | inr ts => inr (s :: ts)
            end
        | d_not_equal => triv_scan q x y ss'
        | d_undecided why => inl why
        end
    end.

  (* The check.
       e         which entry point built CQL's prover (doTrivialityCheck)
       opt       the value of triviality_check_best_effort
       supports  supportsTrivialityCheck() of CQL's prover, once built
       th        the theory CQL's prover was built from (dpkb.kb)
       q         the question CQL's prover answers (dpkb.eq)
       x y       the two fresh variable names *)
  Definition triviality_check (e : prover_entry) (opt supports : bool)
      (th : theory) (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
      (x y : V) : triv_result Ty En :=
    if entry_does_check e && opt && supports then
      if fresh_pair_ok x y th then
        match triv_scan q x y (inhab_sorts (kb_syms th)) with
        | inl why => triv_error why
        | inr [] => triv_ok
        | inr ts => triv_trivial ts
        end
      else triv_not_fresh
    else triv_ok.

End TrivialityCheck.

Arguments triv_srt_eqb {Ty En} Ty_eq_dec En_eq_dec s1 s2.
Arguments triv_srt_mem {Ty En} Ty_eq_dec En_eq_dec s l.
Arguments triv_head_eqb {Ty Sym Fk Att Gen Sk Obj}
  Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
  Obj_eq_dec h1 h2.
Arguments syms_first_from {Ty En Sym Fk Att Gen Sk Obj}
  Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
  Obj_eq_dec seen l.
Arguments syms_first {Ty En Sym Fk Att Gen Sk Obj}
  Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
  Obj_eq_dec l.
Arguments inhab_pass {Ty En Sym Fk Att Gen Sk Obj}
  Ty_eq_dec En_eq_dec es inh.
Arguments inhab_iter {Ty En Sym Fk Att Gen Sk Obj}
  Ty_eq_dec En_eq_dec n es inh.
Arguments inhab_sorts {Ty En Sym Fk Att Gen Sk Obj}
  Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
  Obj_eq_dec En_eq_dec syms.
Arguments sort_inhabited {Ty En Sym Fk Att Gen Sk Obj}
  Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
  Obj_eq_dec syms _.
Arguments term_vars {V Ty Sym Fk Att Gen Sk Obj} t.
Arguments kb_eq_vars {V Ty En Sym Fk Att Gen Sk Obj} e.
Arguments theory_vars {V Ty En Sym Fk Att Gen Sk Obj} th.
Arguments v_mem {V} V_eq_dec v l.
Arguments fresh_pair_ok {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec x y th.
Arguments triv_ctx {V Ty En} x y s.
Arguments triv_ask {V Ty En Sym Fk Att Gen Sk Obj} q x y s.
Arguments triv_scan {V Ty En Sym Fk Att Gen Sk Obj} q x y ss.
Arguments triviality_check {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec e opt supports th q x y.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_trivial_check.v). Statements only.    *)
(* ------------------------------------------------------------------ *)

(* The sorts asked about are exactly the sorts with a closed term, in
   the sense of the rule sort_inhabited (what KBTheory.inhabGen's
   repeated passes compute). *)
Definition inhab_sorts_iff : Prop :=
  forall (Ty En Sym Fk Att Gen Sk Obj : Type)
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (syms : list (head Ty Sym Fk Att Gen Sk Obj
                       * (list (Ty + En) * (Ty + En))))
         (s : Ty + En),
    In s (inhab_sorts Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec syms)
    <-> sort_inhabited Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                       Gen_eq_dec Sk_eq_dec Obj_eq_dec syms s.

(* When the entry point does not ask for the check (an instance), or
   the option is off, or CQL's prover does not support the check, the
   check passes without asking anything. *)
Definition triv_skipped_ok : Prop :=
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
         (e : prover_entry) (opt supports : bool)
         (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) (x y : V),
    entry_does_check e && opt && supports = false ->
    triviality_check V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                     Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     e opt supports th q x y
    = triv_ok.

(* When the check runs, it refuses to ask exactly when the two names
   are not fresh. *)
Definition triv_not_fresh_iff : Prop :=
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
         (e : prover_entry) (opt supports : bool)
         (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) (x y : V),
    entry_does_check e && opt && supports = true ->
    (triviality_check V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                      e opt supports th q x y
     = triv_not_fresh
     <-> fresh_pair_ok V_eq_dec x y th = false).

(* A refusal as trivial names a non-empty list of sorts; these are
   exactly the asked sorts CQL's prover answered "equal" for, and every
   asked sort got a decided answer. *)
Definition triv_trivial_spec : Prop :=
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
         (e : prover_entry) (opt supports : bool)
         (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) (x y : V)
         (ss : list (Ty + En)),
    triviality_check V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                     Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     e opt supports th q x y
    = triv_trivial ss ->
    let inh := inhab_sorts Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                           Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                           (kb_syms th) in
    ss <> []
    /\ (forall s, In s ss <-> (In s inh /\ triv_ask q x y s = d_equal))
    /\ (forall s, In s inh -> answer_decided (triv_ask q x y s) = true).

(* A refusal as an error carries the reason of some asked sort's
   undecided answer. *)
Definition triv_error_spec : Prop :=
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
         (e : prover_entry) (opt supports : bool)
         (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) (x y : V)
         (why : decide_reason),
    triviality_check V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                     Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     e opt supports th q x y
    = triv_error why ->
    exists s,
      In s (inhab_sorts Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                        Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                        (kb_syms th))
      /\ triv_ask q x y s = d_undecided why.

(* When the check runs with fresh names, it passes exactly when the
   CQL's prover answers "not equal" for every asked sort. *)
Definition triv_ok_iff : Prop :=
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
         (e : prover_entry) (opt supports : bool)
         (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) (x y : V),
    entry_does_check e && opt && supports = true ->
    fresh_pair_ok V_eq_dec x y th = true ->
    (triviality_check V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                      e opt supports th q x y
     = triv_ok
     <-> forall s,
           In s (inhab_sorts Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                             Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                             (kb_syms th)) ->
           triv_ask q x y s = d_not_equal).

(* When the check runs with fresh names and every asked sort gets a
   decided answer, one "equal" answer is enough for a refusal as
   trivial. *)
Definition triv_equal_refuses : Prop :=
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
         (e : prover_entry) (opt supports : bool)
         (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) (x y : V)
         (s : Ty + En),
    let inh := inhab_sorts Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                           Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                           (kb_syms th) in
    entry_does_check e && opt && supports = true ->
    fresh_pair_ok V_eq_dec x y th = true ->
    (forall s', In s' inh -> answer_decided (triv_ask q x y s') = true) ->
    In s inh ->
    triv_ask q x y s = d_equal ->
    exists ss,
      triviality_check V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                       Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                       e opt supports th q x y
      = triv_trivial ss.

(* When the check runs with fresh names, one undecided answer is
   enough for a refusal as an error (whatever the other sorts get). *)
Definition triv_undecided_refuses : Prop :=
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
         (e : prover_entry) (opt supports : bool)
         (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) (x y : V)
         (s : Ty + En) (why0 : decide_reason),
    entry_does_check e && opt && supports = true ->
    fresh_pair_ok V_eq_dec x y th = true ->
    In s (inhab_sorts Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                      (kb_syms th)) ->
    triv_ask q x y s = d_undecided why0 ->
    exists why,
      triviality_check V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                       Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                       e opt supports th q x y
      = triv_error why.

(* With the free decider's question (two different variables are never
   the same term), the check always passes. *)
Definition triv_free_ok : Prop :=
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
         (e : prover_entry) (opt supports : bool)
         (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (x y : V),
    fresh_pair_ok V_eq_dec x y th = true ->
    triviality_check V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                     Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     e opt supports th
                     (free_question V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                                    Att_eq_dec Gen_eq_dec Sk_eq_dec
                                    Obj_eq_dec)
                     x y
    = triv_ok.
