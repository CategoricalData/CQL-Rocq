(* Piece base-talg: the type algebra of an instance after entity-side
   saturation, before any simplification, as CQL builds it
   (TalgSimplifier.talg_h0, with transX; InitialAlgebra.att and sk with
   talg_reduction = 0).
   It is a finite presentation:
     - its generators: every labelled null of the collage, and one
       generator x.att for every saturated row x and every attribute
       att leaving x's entity, each with its type;
     - its equations: the ground equations of the collage whose left
       side has type type, and the schema equations whose sort is a
       type, instantiated at every row of their entity, each rewritten
       onto the generators; an equation whose two sides are the same
       term is dropped.
   The value of attribute att at row x is the generator x.att itself;
   the value of a labelled null is the null itself.
   The work either gives the presentation or stops and says why; it
   never returns a presentation it has not finished.
   Not here: removing nulls an equation defines (TalgSimplifier.Step,
   talg_reduction > 0), the consistency check, entity-side saturation
   (base_saturate.v), external (Java) types and functions (js.reduce),
   and any claim that this presentation presents the paper's I o i_T.
   Sources: paper Def 6.2, Examples 6.3/6.4, Def 6.13, 10-impl.tex;
   Lean Instance.typeAlg, AlgPresentation; CQL TalgSimplifier.java,
   InitialAlgebra.java, Algebra.java, Term.java, Collage.java,
   Schema.java, Chc.java.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_saturate.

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

(* ------------------------------------------------------------------ *)
(* Generators and terms of the type algebra.                           *)
(* ------------------------------------------------------------------ *)

(* A generator: a labelled null (inl s), or the value of attribute att
   at row x (inr (x, att)).  CQL: Chc<Sk, Pair<Integer, Att>>, rows
   being InitialAlgebra's Integer ids (here the row ids of
   base_saturate.v). *)
Definition talg_gen (Sk Att : Type) : Type := (Sk + (nat * Att))%type.

(* A term of the type algebra: a term with no foreign keys, attributes
   or generators of the instance, whose labelled nulls are the
   generators above.  CQL: Term<Ty, Void, Sym, Void, Void, Void,
   Chc<Sk, Pair<X, Att>>>. *)
Definition talg_term (V Ty Sym Sk Att Obj : Type) : Type :=
  term V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att) Obj.

(* The type algebra as a presentation.  CQL: TAlg, fields sks and eqs.
     talg_sks  generator |-> its type, in our chosen order (CQL's sks is a
               THashMap with no order; each key once: see talg_of)
     talg_eqs  the equations (left, right), in our chosen order (CQL walks
               rows in a TIntHashSet; a list: its LinkedList keeps duplicates) *)
Record talg (V Ty Sym Sk Att Obj : Type) : Type := mk_talg {
  talg_sks : list (talg_gen Sk Att * Ty);
  talg_eqs : list (talg_term V Ty Sym Sk Att Obj
                   * talg_term V Ty Sym Sk Att Obj)
}.

Arguments mk_talg {V Ty Sym Sk Att Obj} _ _.
Arguments talg_sks {V Ty Sym Sk Att Obj} _.
Arguments talg_eqs {V Ty Sym Sk Att Obj} _.

(* Equality on a type with no values: there is nothing to compare. *)
Definition empty_set_eq_dec (x y : Empty_set) : {x = y} + {x <> y} :=
  match x with end.

Section Talg.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  (* Equality on everything a type-algebra term can hold, and on what
     the tables are looked up by.  CQL: equals on these as map keys
     (Chc, Pair, Integer, Att), String.equals on variable names
     (Term.subst), and Term equality, structural through hash-consing
     (equals2), which compares symbols, types and external values. *)
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation tgen := (talg_gen Sk Att).
  Local Abbreviation ceq := (col_eq V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation sch := (schema V Ty En Sym Fk Att Obj).
  Local Abbreviation tables := (sat_tables V Ty En Sym Fk Att Gen Sk Obj).

  (* Equality of generators: same side, same null, or same row and same
     attribute.  CQL: Chc.equals and Pair.equals. *)
  Definition talg_gen_eq_dec (x y : tgen) : {x = y} + {x <> y}.
  Proof.
    decide equality;
      first [ apply Sk_eq_dec
            | decide equality; first [ apply Att_eq_dec | apply Nat.eq_dec ] ].
  Defined.

  (* Are two type-algebra terms the same term?  CQL: l.equals(r), by
     identity of hash-consed terms, i.e. equals2. *)
  Definition talg_term_eqb (t u : ttm) : bool :=
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec empty_set_eq_dec empty_set_eq_dec
             empty_set_eq_dec talg_gen_eq_dec Obj_eq_dec t u.

  (* ---------------------------------------------------------------- *)
  (* Why the type algebra could not be built.                          *)
  (* ---------------------------------------------------------------- *)

  (* ta_sat why          saturation stopped (base_saturate.v); only from
                         talg_inst
     ta_variable e       hasTypeType met a variable on the left side of
                         the ground collage equation e (CQL:
                         "Encountered variable... in hasTypeType")
     ta_entity_term t    transX met t, a generator or a foreign key,
                         where a term of type sort was expected (CQL:
                         "Anomaly: please report" in transX)
     ta_no_row t         t, the argument of an attribute, has no row in
                         the tables: it is not built from generators and
                         foreign keys, or a generator or foreign key in
                         it has no row (CQL: asArgForAtt or nf throws,
                         or gen gives no row)
     ta_no_repr x        row x has no representative (CQL: repr gives
                         null) *)
  Inductive talg_stop : Type :=
  | ta_sat (why : sat_stop V Ty En Sym Fk Att Gen Sk Obj)
  | ta_variable (e : ceq)
  | ta_entity_term (t : tm)
  | ta_no_row (t : tm)
  | ta_no_repr (x : nat).

  (* A computation that gives an A or stops with a reason. *)
  Inductive ta_run (A : Type) : Type :=
  | ta_ok (a : A)
  | ta_stop (why : talg_stop).

  Arguments ta_ok {A} a.
  Arguments ta_stop {A} why.

  (* ---------------------------------------------------------------- *)
  (* From instance terms to type-algebra terms.                        *)
  (* ---------------------------------------------------------------- *)

  (* The row of an entity term.  CQL: Algebra.nf. A generator: its row
     (gen, here the row saturation recorded for it). A foreign key: the
     row the foreign key sends the row of its argument to (fk). Anything
     else: no row (CQL throws). *)
  Fixpoint talg_nf (T : tables) (t : tm) : option nat :=
    match t with
    | t_gen g => sat_gen Fk_eq_dec Gen_eq_dec T g
    | t_fk k arg =>
        match talg_nf T arg with
        | Some x => sat_fk Fk_eq_dec T k x
        | None => None
        end
    | _ => None
    end.

  (* CQL: TalgSimplifier.transX. An external value and a variable stay
     as they are; a function symbol is kept, its arguments translated
     left to right; a labelled null s becomes the generator inl s; an
     attribute att of an entity term becomes the generator
     inr (row of that term, att). A generator or a foreign key here is
     an error. *)
  Fixpoint trans_x (T : tables) (t : tm) {struct t} : ta_run ttm :=
    match t with
    | t_obj o ty => ta_ok (t_obj o ty)
    | t_var v => ta_ok (t_var v)
    | t_sk s => ta_ok (t_sk (inl s))
    | t_att a arg =>
        match talg_nf T arg with
        | Some x => ta_ok (t_sk (inr (x, a)))
        | None => ta_stop (ta_no_row arg)
        end
    | t_sym f args =>
        let fix go (ts : list tm) : ta_run (list ttm) :=
          match ts with
          | [] => ta_ok []
          | u :: us =>
              match trans_x T u with
              | ta_stop w => ta_stop w
              | ta_ok u' =>
                  match go us with
                  | ta_stop w => ta_stop w
                  | ta_ok us' => ta_ok (u' :: us')
                  end
              end
          end in
        match go args with
        | ta_stop w => ta_stop w
        | ta_ok args' => ta_ok (t_sym f args')
        end
    | t_gen _ | t_fk _ _ => ta_stop (ta_entity_term t)
    end.

  (* Replace the variable v by r.  CQL: Term.subst with a one-entry map
     (Collections.singletonMap). Other variables stay. *)
  Fixpoint subst1 (v : V) (r : tm) (t : tm) {struct t} : tm :=
    match t with
    | t_var y => if V_eq_dec y v then r else t_var y
    | t_sym f args => t_sym f (map (subst1 v r) args)
    | t_att a arg => t_att a (subst1 v r arg)
    | t_fk k arg => t_fk k (subst1 v r arg)
    | t_gen _ | t_sk _ | t_obj _ _ => t
    end.

  (* Translate both sides, the left first; keep the equation unless the
     two translations are the same term.  CQL: the two transX calls and
     `if (!l.equals(r)) in.eqsNoDefns().add(...)`. *)
  Definition trans_eq (T : tables) (l r : tm)
      : ta_run (list (ttm * ttm)) :=
    match trans_x T l with
    | ta_stop w => ta_stop w
    | ta_ok l' =>
        match trans_x T r with
        | ta_stop w => ta_stop w
        | ta_ok r' => if talg_term_eqb l' r' then ta_ok [] else ta_ok [(l', r')]
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The generators.  CQL: the first part of talg_h0.                  *)
  (* ---------------------------------------------------------------- *)

  (* The attributes leaving en, each with its type, in the order of the
     schema's attributes.  CQL: sch.attsFrom(en), with
     sch.atts.get(att).second. *)
  Definition atts_from (sc : sch) (en : En) : list (Att * Ty) :=
    map (fun p => (fst p, snd (snd p)))
        (filter (fun p => if En_eq_dec (fst (snd p)) en then true else false)
                (first_keys Att_eq_dec (sch_atts sc))).

  (* Every labelled null of the collage, in the order of col.sks(); then,
     for every entity of the schema in order, every row of it (oldest
     first; our order, CQL's TIntHashSet order may differ) and every attribute leaving it, the generator x.att. *)
  Definition talg_gens (sc : sch) (C : col) (T : tables) : list (tgen * Ty) :=
    map (fun p => (inl (fst p), snd p)) (first_keys Sk_eq_dec (col_sks C))
    ++ flat_map
         (fun en =>
            flat_map
              (fun x => map (fun p => (inr (x, fst p), snd p)) (atts_from sc en))
              (sat_en En_eq_dec T en))
         (sch_ens sc).

  (* ---------------------------------------------------------------- *)
  (* The equations.  CQL: the two equation loops of talg_h0.           *)
  (* ---------------------------------------------------------------- *)

  (* The ground equations of the collage (col.eqsAsPairs(): those with
     the empty context, in order) whose left side has type type, each
     translated. A left side holding a variable where hasTypeType looks
     stops the work. *)
  Fixpoint talg_col_eqs (T : tables) (es : list ceq)
      : ta_run (list (ttm * ttm)) :=
    match es with
    | [] => ta_ok []
    | e :: es' =>
        match ceq_ctx e with
        | _ :: _ => talg_col_eqs T es'
        | [] =>
            match has_type_type (ceq_lhs e) with
            | None => ta_stop (ta_variable e)
            | Some false => talg_col_eqs T es'
            | Some true =>
                match trans_eq T (ceq_lhs e) (ceq_rhs e) with
                | ta_stop w => ta_stop w
                | ta_ok k =>
                    match talg_col_eqs T es' with
                    | ta_stop w => ta_stop w
                    | ta_ok r => ta_ok (k ++ r)
                    end
                end
            end
        end
    end.

  (* One schema equation  forall (v: en). lhs = rhs  whose left side
     has a type as its sort, instantiated at each row x of en (oldest
     first; our order, CQL's may differ): v replaced by the representative of x, then translated. *)
  Definition talg_sch_eq (T : tables) (e : sch_eq V Ty En Sym Fk Att Obj)
      : ta_run (list (ttm * ttm)) :=
    let fix go (xs : list nat) : ta_run (list (ttm * ttm)) :=
      match xs with
      | [] => ta_ok []
      | x :: xs' =>
          match sat_repr T x with
          | None => ta_stop (ta_no_repr x)
          | Some q =>
              match trans_eq T (subst1 (sch_eq_var e) q (col_sch_lift (sch_eq_lhs e)))
                               (subst1 (sch_eq_var e) q (col_sch_lift (sch_eq_rhs e))) with
              | ta_stop w => ta_stop w
              | ta_ok k =>
                  match go xs' with
                  | ta_stop w => ta_stop w
                  | ta_ok r => ta_ok (k ++ r)
                  end
              end
          end
      end in
    go (sat_en En_eq_dec T (sch_eq_en e)).

  (* The schema equations in order. Those whose left side has an entity
     as its sort (sch_side_is_entity, as in base_saturate.v) are skipped
     (CQL: `if (!sch.type(eq.first, eq.second).left) continue;`). *)
  Fixpoint talg_sch_eqs (T : tables) (es : list (sch_eq V Ty En Sym Fk Att Obj))
      : ta_run (list (ttm * ttm)) :=
    match es with
    | [] => ta_ok []
    | e :: es' =>
        if sch_side_is_entity (sch_eq_lhs e) then talg_sch_eqs T es'
        else
          match talg_sch_eq T e with
          | ta_stop w => ta_stop w
          | ta_ok k =>
              match talg_sch_eqs T es' with
              | ta_stop w => ta_stop w
              | ta_ok r => ta_ok (k ++ r)
              end
          end
    end.

  (* ---------------------------------------------------------------- *)
  (* The type algebra.                                                 *)
  (* ---------------------------------------------------------------- *)

  (* The type algebra of the instance with schema sc and collage C,
     whose entity side saturated to the tables T.  CQL: talg_h0(in, it,
     colsks) with it = col.eqsAsPairs() and colsks = col.sks(), which is
     TalgSimplifier's result when talg_reduction = 0. *)
  Definition talg_of (sc : sch) (C : col) (T : tables)
      : ta_run (talg V Ty Sym Sk Att Obj) :=
    match talg_col_eqs T (col_eqs C) with
    | ta_stop w => ta_stop w
    | ta_ok e1 =>
        match talg_sch_eqs T (sch_eqs sc) with
        | ta_stop w => ta_stop w
        | ta_ok e2 => ta_ok (mk_talg (talg_gens sc C T) (e1 ++ e2))
        end
    end.

  (* Saturate an instance presentation, then build its type algebra.
     CQL: InitialAlgebra's constructor, `while (saturate1(col));` then
     `new TalgSimplifier<>(this, col.eqsAsPairs().iterator(), col.sks(),
...)`. *)
  Definition talg_inst
      (d : decider V Ty En Sym Fk Att Gen Sk Obj col)
      (fuel : nat) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      : ta_run (talg V Ty Sym Sk Att Obj) :=
    match saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel I with
    | run_stop w => ta_stop (ta_sat w)
    | run_ok T => talg_of (inst_sch I) (inst_collage I) T
    end.

  (* ---------------------------------------------------------------- *)
  (* Values.  CQL: att(att, x) and sk(sk), i.e. reprT0, with an empty  *)
  (* substitution (talg_reduction = 0): the generator itself.          *)
  (* ---------------------------------------------------------------- *)

  (* Is y a generator of A? *)
  Fixpoint talg_gen_mem (y : tgen) (l : list (tgen * Ty)) : bool :=
    match l with
    | [] => false
    | (z, _) :: l' => if talg_gen_eq_dec y z then true else talg_gen_mem y l'
    end.

  (* The value of attribute a at row x: the generator x.a. None when
     x.a is not a generator of A (no such row, or a does not leave its
     entity). *)
  Definition talg_att_value (A : talg V Ty Sym Sk Att Obj) (x : nat) (a : Att)
      : option ttm :=
    if talg_gen_mem (inr (x, a)) (talg_sks A) then Some (t_sk (inr (x, a)))
    else None.

  (* The value of labelled null s: s itself. None when s is not a
     generator of A. *)
  Definition talg_sk_value (A : talg V Ty Sym Sk Att Obj) (s : Sk)
      : option ttm :=
    if talg_gen_mem (inl s) (talg_sks A) then Some (t_sk (inl s)) else None.

End Talg.

Arguments talg_gen_eq_dec {Att Sk} Att_eq_dec Sk_eq_dec x y.
Arguments talg_term_eqb {V Ty Sym Att Sk Obj} V_eq_dec Ty_eq_dec Sym_eq_dec
  Att_eq_dec Sk_eq_dec Obj_eq_dec t u.
Arguments talg_stop V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments ta_sat {V Ty En Sym Fk Att Gen Sk Obj} why.
Arguments ta_variable {V Ty En Sym Fk Att Gen Sk Obj} e.
Arguments ta_entity_term {V Ty En Sym Fk Att Gen Sk Obj} t.
Arguments ta_no_row {V Ty En Sym Fk Att Gen Sk Obj} t.
Arguments ta_no_repr {V Ty En Sym Fk Att Gen Sk Obj} x.
Arguments ta_run V Ty En Sym Fk Att Gen Sk Obj A : clear implicits.
Arguments ta_ok {V Ty En Sym Fk Att Gen Sk Obj A} a.
Arguments ta_stop {V Ty En Sym Fk Att Gen Sk Obj A} why.
Arguments talg_nf {V Ty En Sym Fk Att Gen Sk Obj} Fk_eq_dec Gen_eq_dec T t.
Arguments trans_x {V Ty En Sym Fk Att Gen Sk Obj} Fk_eq_dec Gen_eq_dec T t.
Arguments subst1 {V Ty Sym Fk Att Gen Sk Obj} V_eq_dec v r t.
Arguments trans_eq {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec Ty_eq_dec
  Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T l r.
Arguments atts_from {V Ty En Sym Fk Att Obj} En_eq_dec Att_eq_dec sc en.
Arguments talg_gens {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec Att_eq_dec
  Sk_eq_dec sc C T.
Arguments talg_col_eqs {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec Ty_eq_dec
  Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T es.
Arguments talg_sch_eq {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec Ty_eq_dec
  En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  T e.
Arguments talg_sch_eqs {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec Ty_eq_dec
  En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  T es.
Arguments talg_of {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec Ty_eq_dec
  En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  sc C T.
Arguments talg_inst {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec Ty_eq_dec
  En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  d fuel I.
Arguments talg_gen_mem {Ty Att Sk} Att_eq_dec Sk_eq_dec y l.
Arguments talg_att_value {V Ty Sym Att Sk Obj} Att_eq_dec Sk_eq_dec A x a.
Arguments talg_sk_value {V Ty Sym Att Sk Obj} Att_eq_dec Sk_eq_dec A s.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_talg.v). Statements only.             *)
(* ------------------------------------------------------------------ *)

(* Every labelled null of the collage is a generator, with its type. *)
Definition talg_of_null_gens : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (sc : schema V Ty En Sym Fk Att Obj)
         (C : collage V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (A : talg V Ty Sym Sk Att Obj) (s : Sk) (ty : Ty),
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
            Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = ta_ok A ->
    In (s, ty) (first_keys Sk_eq_dec (col_sks C)) ->
    In (inl s, ty) (talg_sks A).

(* For every entity of the schema, every row of it and every attribute
   att: en -> ty leaving it, x.att is a generator of type ty. *)
Definition talg_of_att_gens : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (sc : schema V Ty En Sym Fk Att Obj)
         (C : collage V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (A : talg V Ty Sym Sk Att Obj)
         (en : En) (x : nat) (att : Att) (ty : Ty),
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
            Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = ta_ok A ->
    In en (sch_ens sc) ->
    In x (sat_en En_eq_dec T en) ->
    In (att, (en, ty)) (first_keys Att_eq_dec (sch_atts sc)) ->
    In (inr (x, att), ty) (talg_sks A).

(* No equation of the type algebra has two identical sides. *)
Definition talg_of_eqs_nontrivial : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (sc : schema V Ty En Sym Fk Att Obj)
         (C : collage V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (A : talg V Ty Sym Sk Att Obj)
         (l r : talg_term V Ty Sym Sk Att Obj),
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
            Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = ta_ok A ->
    In (l, r) (talg_eqs A) ->
    l <> r.

(* The value of attribute att at row x is the generator x.att, exactly
   when x.att is a generator. *)
Definition talg_att_value_spec : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (A : talg V Ty Sym Sk Att Obj) (x : nat) (att : Att)
         (t : talg_term V Ty Sym Sk Att Obj),
    talg_att_value Att_eq_dec Sk_eq_dec A x att = Some t
    <-> t = @t_sk V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att) Obj
                  (inr (x, att))
        /\ exists ty, In (inr (x, att), ty) (talg_sks A).
