(* Piece eval-trans: Eval on transforms.
   Given a query Q from a schema S to a schema T (rel_query.v) and a
   transform h: I1 -> I2 of S-instances (base_transform.v), compute the
   transform eval_Q(h): eval_Q(I1) -> eval_Q(I2) of T-instances the way
   CQL's EvalTransform does:
     - source and target: eval_Q(I1) and eval_Q(I2), as eval_inst.v
       computes them (CQL: src = new EvalInstance<>(Q, h.src(), options),
       dst = new EvalInstance<>(Q, h.dst(), options));
     - a generator of eval_Q(I1) is a row of it; its image is the row of
       eval_Q(I2) made by sending each cell of the row through h
       (CQL: gens = Term.Gen(gen1.map(fn)), with
       fn = (z, t) -> z.left ? Chc.inLeft(h.repr(t.l, z.l))
: Chc.inRight(h.trans(z.r))):
         a cell holding a row x of I1 becomes the row of I2 that h sends
         x to: I1's representative of x, translated by h, then
         normalised in I2's tables (CQL: Transform.repr =
         dst().algebra().nf(trans0(src().algebra().repr(en, x))));
         a cell holding a term becomes that term translated by h, with
         no normalising (CQL: Transform.trans);
     - a labelled null of eval_Q(I1) is a generator y of I1's type
       algebra (CQL: EvalAlgebra.talg0 = I.algebra().talg(),
       SaturatedInstance sks = alg.talg().sks); its image is I1's
       representative of y, translated by h, then read in I2's algebra
       (CQL: sks = h.dst().algebra().intoY(h.reprT(sk1)).convert(),
       Transform.reprT = trans(src().reprT(Term.Sk(y)))).
   Then the result is checked as CQL's constructor ends,
   validate(false) (eval_trans_checked):
     - every image of a row must be a row of eval_Q(I2) of the same
       target entity, and every image of a labelled null must have the
       null's type, as terms of eval_Q(I2) (CQL: dst().type; the
       first_bad_gen_entry / first_bad_sk_entry of
       base_transform_shape.v);
     - every equation of eval_Q(I1)'s presentation (CQL:
       Instance.eqs over EvalAlgebra: for each row, its foreign keys
       and its attributes; then the type algebra's equations;
       eval_inst_eqs here) must translate to an equation of one sort
       that eval_Q(I2)'s decider (CQL: EvalInstance.eq; eval_inst.v
       eval_question, wrapped as eval_inst_dp here) answers "equal":
       so foreign keys commute with the images and attribute values
       are kept (the tf_eqs_check of base_transform_check.v,
       switch off).
   eval_trans assumes h has already passed the checks of a transform
   literal (base-transform-shape, base-transform-check), as every h
   that reaches CQL's eval has: the shape checks always (CQL:
   validate lines 57-127 run whatever dontValidateEqs is), the
   equation check unless dont_validate_unsafe is set. In particular
   every generator and labelled null of I1 has an image. When one has
   none anyway, eval_trans stops with ets_missing.
   Every lookup that can fail gives an error value, never a made-up
   answer. Nothing here loops: all recursion is structural and every
   loop is over a finite list. The places a run may not finish are
   the questions an instance's decider does not decide: a WHERE
   question while eval_Q(I1) or eval_Q(I2) is built (eval_inst.v
   es_undecided), and an equation of the check (tce_undecided); the
   decider's own step limit bounds each, and the run stops and says so.
   Not here: refusing h on the wrong schema (eval-trans-check); the
   checks of h itself as a transform literal (base-transform-shape,
   base-transform-check); refusing an instance on the wrong schema
   (eval-inst-check); how eval_Q(I) is built (eval-inst); type-sorted
   FROM variables (eval-tydom); the functor laws (eval-functor);
   options.
   Sources: paper defGamma; Lean Gamma; CQL
   TransExpEval, EvalTransform, Transform.repr / trans0 / trans / reprT
   / validate, Algebra.nf / reprT / intoY, Instance.type / eqs,
   Row.map, EvalInstance, EvalAlgebra, SaturatedInstance.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_instance Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.base_transform_shape Spec.base_transform_check Spec.rel_query
  Spec.eval_inst.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Why there is no answer.                                             *)
(* ------------------------------------------------------------------ *)

(* Type arguments: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S
   (Q's source, the schema of h's instances); En2, Fk2, Att2 those of T
   (Q's target); Gen1, Sk1 the generators and labelled nulls of I1's
   presentation (h's source); Gen2, Sk2 those of I2's (h's target).

   ets_src why       a step on I1's side stopped, as eval_inst.v names
                     it: building eval_Q(I1) (CQL: new EvalInstance(Q,
                     h.src())), I1's representative of a row (CQL:
                     src().algebra().repr), or I1's representative of a
                     type-algebra generator (CQL: src().reprT)
   ets_dst why       a step on I2's side stopped, as eval_inst.v names
                     it: building eval_Q(I2) (CQL: new EvalInstance(Q,
                     h.dst())), I2's row of a translated representative
                     (CQL: dst().algebra().nf throws), or reading a
                     translated value in I2's algebra (CQL:
                     h.dst().algebra().intoY throws)
   ets_missing m     a generator or labelled null of I1 met while
                     translating has no image under h (CQL: h's
                     gens().apply / sks().apply give null)
   ets_bad_repr t    trans0 met t, a part of a row's representative that
                     is neither a generator nor a foreign key (CQL:
                     "Anomaly: please report" in Transform.trans0) *)
Inductive eval_trans_stop
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type) : Type :=
| ets_src (why : Spec.eval_inst.eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   Gen1 Sk1 Obj)
| ets_dst (why : Spec.eval_inst.eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   Gen2 Sk2 Obj)
| ets_missing (m : Spec.base_transform.tf_missing Gen1 Sk1)
| ets_bad_repr (t : Spec.base_term.term V Ty Sym Fk1 Att1 Gen1 Sk1 Obj).

(* A computation that gives an A or stops with a reason. *)
Inductive eval_trans_run
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A : Type) : Type :=
| etr_ok (a : A)
| etr_stop (why : eval_trans_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen1 Sk1 Gen2 Sk2 Obj).

Arguments ets_src {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} why.
Arguments ets_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} why.
Arguments ets_missing {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} m.
Arguments ets_bad_repr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} t.
Arguments etr_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A} a.
Arguments etr_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A} why.

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* eto_src    eval_Q(I1), as eval_inst.v computes it.
              CQL: EvalTransform.src
   eto_dst    eval_Q(I2).  CQL: EvalTransform.dst
   eto_gens   generator (row) of eval_Q(I1) |-> its image, a row of the
              shape of eval_Q(I2)'s rows, for every row of eto_src in
              the order of its entities and rows (evo_ens; a row listed
              twice there is listed twice here, with the same image).
              CQL: EvalTransform.gens, whose value is Term.Gen of the
              row: the row is kept, not the Term.Gen around it
   eto_sks    labelled null of eval_Q(I1) (a generator of I1's type
              algebra) |-> its image, a term of eval_Q(I2)'s
              presentation, for every labelled null in the order of
              evo_talg eto_src.  CQL: EvalTransform.sks *)
Record eval_trans_out (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    : Type) : Type :=
  mk_eval_trans_out {
  eto_src  : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
               Gen1 Sk1 Obj;
  eto_dst  : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
               Gen2 Sk2 Obj;
  eto_gens : list (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen1 Sk1 Obj
                   * Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj);
  eto_sks  : list (Spec.base_talg.talg_gen Sk1 Att1
                   * Spec.base_term.term V Ty Sym Fk2 Att2
                       (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj)
                       (Spec.base_talg.talg_gen Sk2 Att1) Obj)
}.

Arguments mk_eval_trans_out
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _ _ _ _.
Arguments eto_src {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments eto_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments eto_gens {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments eto_sks {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _.

(* ------------------------------------------------------------------ *)
(* Deciding equality of rows.  The checks look generators up    *)
(* in lists and need {x = y} + {x <> y} on the generators of           *)
(* eval_Q(I), which are rows. Equal here exactly when CQL's            *)
(* Row.equals says so (eval_inst.v eval_row_eqb): same entity, same     *)
(* variables and cells in the same order, a cell compared by Chc.equals *)
(* and Term.equals.                                                     *)
(* ------------------------------------------------------------------ *)

Section RowEqDec.

  Variables V Ty En2 Sym Fk Att Gen Sk Obj : Type.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation tm := (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj).

  (* Equality of terms, decided: the same cases as base_term.v's
     term_eqb (CQL: Term.equals), with the proof kept. Transparent
     (Defined), so it computes. *)
  Fixpoint et_term_eq_dec (t u : tm) {struct t} : {t = u} + {t <> u}.
  Proof.
    refine (match t as t0, u as u0 return {t0 = u0} + {t0 <> u0} with
      | Spec.base_term.t_var x, Spec.base_term.t_var y =>
          match V_eq_dec x y with left e => left _ | right n => right _ end
      | Spec.base_term.t_sym f ts, Spec.base_term.t_sym g us =>
          match Sym_eq_dec f g with
          | right n => right _
          | left e =>
              match (fix go (xs ys : list tm) {struct xs}
                       : {xs = ys} + {xs <> ys} :=
                       match xs as xs0, ys as ys0
                             return {xs0 = ys0} + {xs0 <> ys0} with
                       | [], [] => left eq_refl
                       | x :: xs', y :: ys' =>
                           match et_term_eq_dec x y with
                           | right n => right _
                           | left e1 =>
                               match go xs' ys' with
                               | left e2 => left _
                               | right n => right _
                               end
                           end
                       | [], _ :: _ => right _
                       | _ :: _, [] => right _
                       end) ts us with
              | left e2 => left _
              | right n => right _
              end
          end
      | Spec.base_term.t_att a t', Spec.base_term.t_att b u' =>
          match Att_eq_dec a b with
          | right n => right _
          | left e =>
              match et_term_eq_dec t' u' with
              | left e2 => left _
              | right n => right _
              end
          end
      | Spec.base_term.t_fk k t', Spec.base_term.t_fk l u' =>
          match Fk_eq_dec k l with
          | right n => right _
          | left e =>
              match et_term_eq_dec t' u' with
              | left e2 => left _
              | right n => right _
              end
          end
      | Spec.base_term.t_gen g, Spec.base_term.t_gen h =>
          match Gen_eq_dec g h with left e => left _ | right n => right _ end
      | Spec.base_term.t_sk s, Spec.base_term.t_sk r =>
          match Sk_eq_dec s r with left e => left _ | right n => right _ end
      | Spec.base_term.t_obj o ty, Spec.base_term.t_obj p ty' =>
          match Ty_eq_dec ty ty' with
          | right n => right _
          | left e =>
              match Obj_eq_dec o p with
              | left e2 => left _
              | right n => right _
              end
          end
      | _, _ => right _
      end);
      try (subst; reflexivity); congruence.
  Defined.

  (* A cell: a row id of I, or a term. *)
  Definition et_cell_eq_dec
      (c d : Spec.eval_inst.eval_cell V Ty Sym Fk Att Gen Sk Obj)
      : {c = d} + {c <> d}.
  Proof.
    unfold Spec.eval_inst.eval_cell.
    decide equality; first [ apply Nat.eq_dec | apply et_term_eq_dec ].
  Defined.

  (* A row: its entity and its list of (variable, cell). *)
  Definition et_row_eq_dec
      (r s : Spec.eval_inst.eval_row V Ty En2 Sym Fk Att Gen Sk Obj)
      : {r = s} + {r <> s}.
  Proof.
    decide equality;
      first [ apply En2_eq_dec
            | apply List.list_eq_dec; intros p q; decide equality;
              first [ apply et_cell_eq_dec | apply V_eq_dec ] ].
  Defined.

End RowEqDec.

Arguments et_term_eq_dec {V Ty Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
  Obj_eq_dec t u.
Arguments et_cell_eq_dec {V Ty Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
  Obj_eq_dec c d.
Arguments et_row_eq_dec {V Ty En2 Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec r s.

(* ------------------------------------------------------------------ *)
(* eval_Q(I) as an instance presentation, as Transform.validate reads  *)
(* it: its generators, labelled nulls and equations (CQL: gens(),      *)
(* sks(), Instance.eqs over EvalAlgebra), and its decider (CQL:        *)
(* EvalInstance.dp() = itself, EvalInstance.eq).                       *)
(* ------------------------------------------------------------------ *)

Section EvalPres.

  (* As in eval_inst.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of
     S; En2, Fk2, Att2 those of T; Gen, Sk the generators and labelled
     nulls of I's presentation. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation qry :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tables :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ta := (Spec.base_talg.talg V Ty Sym Sk Att1 Obj).
  Local Abbreviation ttm := (Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation qfn :=
    (Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation row := (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Sk Att1).
  Local Abbreviation rtm := (Spec.base_term.term V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation ieq :=
    (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation eo :=
    (Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  Local Abbreviation row_dec :=
    (et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ygen_dec :=
    (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec).

  (* The generators of eval_Q(I): each row, with its target entity, in
     the order of T's entities and their rows (evo_ens).  CQL:
     SaturatedInstance.gens, built `for (En en: alg.schema().ens) for
     (X y: alg.en(en)) known.putIfAbsent(y, en)`; a row listed twice
     is listed twice here, with the same entity, and read by its first
     entry. *)
  Definition eval_inst_gens (o : eo) : list (row * En2) :=
    List.concat (map (fun p => map (fun r => (r, fst p)) (snd (snd p)))
                     (Spec.eval_inst.evo_ens o)).

  (* The presentation of eval_Q(I) on T with the equations eqs: T,
     the generators above, the labelled nulls of I's type algebra
     (CQL: SaturatedInstance sks = alg.talg().sks, EvalAlgebra.talg0 =
     I.algebra().talg()). *)
  Definition eval_inst_pres (Q : qry) (o : eo) (eqs : list ieq)
      : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 row ygen Obj :=
    Spec.base_instance.Build_inst_pres (Spec.rel_query.q_dst Q)
      (eval_inst_gens o) (Spec.base_talg.talg_sks (Spec.eval_inst.evo_talg o))
      eqs.

  (* EvalAlgebra's reprT on a value of the type algebra (CQL:
     Algebra.reprT with EvalAlgebra.reprT_prot(y) = Chc.inLeft(y)): a
     generator y is the labelled null y; a typeside symbol is kept, its
     arguments done left to right; an external value stays. A
     variable: CQL throws ("Please report, reprT on " + y), here the
     variable is returned (inr). (js.reduce, used only with Java
     types, is not here.) *)
  Fixpoint eval_reprT (y : ttm) {struct y} : rtm + ttm :=
    match y with
    | Spec.base_term.t_sk g => inl (Spec.base_term.t_sk g)
    | Spec.base_term.t_sym f args =>
        let fix go (ts : list ttm) : list rtm + ttm :=
          match ts with
          | [] => inl []
          | u :: us =>
              match eval_reprT u with
              | inr b => inr b
              | inl u' =>
                  match go us with
                  | inr b => inr b
                  | inl us' => inl (u' :: us')
                  end
              end
          end in
        match go args with
        | inr b => inr b
        | inl args' => inl (Spec.base_term.t_sym f args')
        end
    | Spec.base_term.t_obj o ty => inl (Spec.base_term.t_obj o ty)
    | Spec.base_term.t_var _ => inr y
    | Spec.base_term.t_att a _ => match a with end
    | Spec.base_term.t_fk k _ => match k with end
    | Spec.base_term.t_gen g => match g with end
    end.

  (* CQL: `if (!lhs.equals(rhs)) f.accept(lhs, rhs)`: the equation
     l = r is listed unless its two sides are the same term. *)
  Definition eval_keep (l r : rtm) : list ieq :=
    if Spec.base_term.term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
         Att2_eq_dec row_dec ygen_dec Obj_eq_dec l r
    then [] else [Spec.base_instance.Build_inst_eq l r].

  (* Apply f to each element in order; the first failure is passed on. *)
  Fixpoint eval_sum_map {A B : Type} (f : A -> B + ttm) (l : list A)
      : list B + ttm :=
    match l with
    | [] => inl []
    | a :: l' =>
        match f a with
        | inr b => inr b
        | inl x =>
            match eval_sum_map f l' with
            | inr b => inr b
            | inl xs => inl (x :: xs)
            end
        end
    end.

  (* The equations of one row x (CQL: the body of `for (X x:
     algebra().en(en))`, with q = repr(en, x) = Term.Gen(x)): first,
     for each foreign key k out of x's entity in T's order, k(x) = the
     row k sends x to (CQL: lhs = Term.Fk(fk, q), rhs = repr(en2,
     algebra().fk(fk, x)) = Term.Gen of that row); then, for each
     attribute a out of x's entity in T's order, a(x) = EvalAlgebra's
     reprT of x's value of a (CQL: lhs = Term.Att(att, q), rhs =
     algebra().reprT(algebra().att(att, x))). pf and pa are the
     entries of evo_fks and evo_atts for x. *)
  Definition eval_row_eqs (pf : row * list (Fk2 * row))
      (pa : row * list (Att2 * ttm)) : list ieq + ttm :=
    let fk_eqs :=
      List.concat (map (fun kr =>
          eval_keep (Spec.base_term.t_fk (fst kr) (Spec.base_term.t_gen (fst pf)))
                    (Spec.base_term.t_gen (snd kr)))
        (snd pf)) in
    match eval_sum_map (fun av =>
            match eval_reprT (snd av) with
            | inr b => inr b
            | inl v =>
                inl (eval_keep (Spec.base_term.t_att (fst av)
                                  (Spec.base_term.t_gen (fst pa))) v)
            end) (snd pa) with
    | inr b => inr b
    | inl att_eqs => inl (fk_eqs ++ List.concat att_eqs)
    end.

  (* The equations of eval_Q(I)'s presentation, in CQL's order.  CQL:
     Instance.eqs over EvalAlgebra:
       1. for each generator g: repr(en, gen(g)) = Term.Gen(g); with
          EvalAlgebra's gen = identity and repr = Term.Gen both sides
          are Term.Gen(g), so nothing is listed;
       2. for each row, in the order of evo_ens, its equations
          (eval_row_eqs);
       3. for each equation (a, b) of the type algebra (talg().allEqs(),
          I's type algebra), reprT a = reprT b (a first), listed unless
          the two sides are the same term;
       4. for each labelled null k: reprT(sk(k)) = Term.Sk(k); with
          EvalAlgebra's sk(k) = Term.Sk(k) and reprT_prot = inLeft both
          sides are Term.Sk(k), so nothing is listed.
     inr y: EvalAlgebra's reprT met the variable y (CQL throws). *)
  Definition eval_inst_eqs (o : eo) : list ieq + ttm :=
    match eval_sum_map (fun p => eval_row_eqs (fst p) (snd p))
            (combine (Spec.eval_inst.evo_fks o) (Spec.eval_inst.evo_atts o)) with
    | inr b => inr b
    | inl g2 =>
        match eval_sum_map (fun ab =>
                match eval_reprT (fst ab) with
                | inr b => inr b
                | inl a =>
                    match eval_reprT (snd ab) with
                    | inr b => inr b
                    | inl b' => inl (eval_keep a b')
                    end
                end) (Spec.base_talg.talg_eqs (Spec.eval_inst.evo_talg o)) with
        | inr b => inr b
        | inl g3 => inl (List.concat g2 ++ List.concat g3)
        end
    end.

  (* The decider of eval_Q(I), as the checks take it (a `built`
     value of base_decide.v): eval_inst.v's question function for
     eval_Q(I), never refused when built.  CQL: EvalInstance.dp()
     returns the instance itself, whose eq is EvalInstance.eq. *)
  Definition eval_inst_dp (Q : qry) (T : tables) (A : ta) (q : qfn)
      : Spec.base_decide.built V Ty En2 Sym Fk2 Att2 row ygen Obj :=
    Spec.base_decide.built_ok
      (Spec.eval_inst.eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q).

End EvalPres.

Arguments eval_inst_gens {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} o.
Arguments eval_inst_pres {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} Q o eqs.
Arguments eval_reprT {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} y.
Arguments eval_keep {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
  Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec l r.
Arguments eval_sum_map {V Ty Sym Att1 Sk Obj A B} f l.
Arguments eval_row_eqs {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
  Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec pf pa.
Arguments eval_inst_eqs {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
  Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o.
Arguments eval_inst_dp {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
  Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q.

(* ------------------------------------------------------------------ *)
(* What eval on a transform answers, checks included.                  *)
(* ------------------------------------------------------------------ *)

(* Cls: what an external type is given as its class of values (as in
   base_term_type.v; LEFT OPEN there).

   eta_ok o          eval_Q(h) was built and passed the check
   eta_stop why      building eval_Q(h) stopped (eval_trans)
   eta_bad_value y   listing the equations of eval_Q(I1) met the
                     variable y in a value of I1's type algebra (CQL:
                     "Please report, reprT on" in Algebra.reprT)
   eta_shape err     an image of a row is not a row of eval_Q(I2) of
                     the right entity, or an image of a labelled null
                     is not of the null's type (CQL: validate, lines
                     62-104; base_transform_shape.v's error)
   eta_eqs err       an equation of eval_Q(I1) does not translate to
                     one eval_Q(I2)'s decider answers "equal", or its
                     sides have different sorts (CQL: validate, lines
                     109-173; base_transform_check.v's error) *)
Inductive eval_trans_answer
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type) : Type :=
| eta_ok (o : eval_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj)
| eta_stop (why : eval_trans_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen1 Sk1 Gen2 Sk2 Obj)
| eta_bad_value (y : Spec.base_talg.talg_term V Ty Sym Sk1 Att1 Obj)
| eta_shape (err : Spec.base_transform_shape.tf_shape_error V Ty En2 Sym Fk2 Att2
                     (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen1 Sk1 Obj)
                     (Spec.base_talg.talg_gen Sk1 Att1)
                     (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj)
                     (Spec.base_talg.talg_gen Sk2 Att1) Obj Cls)
| eta_eqs (err : Spec.base_transform_check.tfc_error V Ty En2 Sym Fk2 Att2
                   (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen1 Sk1 Obj)
                   (Spec.base_talg.talg_gen Sk1 Att1)
                   (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj)
                   (Spec.base_talg.talg_gen Sk2 Att1) Obj Cls).

Arguments eta_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} o.
Arguments eta_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} why.
Arguments eta_bad_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} y.
Arguments eta_shape {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} err.
Arguments eta_eqs {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} err.

Section EvalTrans.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.

  (* CQL compares all of these with equals (map keys, Term.equals). *)
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation run A :=
    (eval_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A).
  Local Abbreviation qry :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  (* h: I1 -> I2, a transform of S-instances. *)
  Local Abbreviation tr :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation tables1 :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj).
  Local Abbreviation tables2 :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation ta1 := (Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj).
  Local Abbreviation ta2 := (Spec.base_talg.talg V Ty Sym Sk2 Att1 Obj).
  Local Abbreviation ttm2 := (Spec.base_talg.talg_term V Ty Sym Sk2 Att1 Obj).
  Local Abbreviation qfn1 :=
    (Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj).
  Local Abbreviation qfn2 :=
    (Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation tmI1 := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen1 Sk1 Obj).
  Local Abbreviation tmI2 := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation cell1 := (Spec.eval_inst.eval_cell V Ty Sym Fk1 Att1 Gen1 Sk1 Obj).
  Local Abbreviation cell2 := (Spec.eval_inst.eval_cell V Ty Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation row1 := (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen1 Sk1 Obj).
  Local Abbreviation row2 := (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation ygen1 := (Spec.base_talg.talg_gen Sk1 Att1).
  Local Abbreviation ygen2 := (Spec.base_talg.talg_gen Sk2 Att1).
  (* A term of eval_Q(I2)'s presentation: the images of nulls live here. *)
  Local Abbreviation rtm2 := (Spec.base_term.term V Ty Sym Fk2 Att2 row2 ygen2 Obj).
  Local Abbreviation out :=
    (eval_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).

  (* ---------------------------------------------------------------- *)
  (* Plumbing.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* Go on with the value, or pass the reason on unchanged. *)
  Definition et_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | etr_ok a => f a
    | etr_stop w => etr_stop w
    end.

  (* A step on I1's side (eval_inst.v's run type, with I1's generators
     and nulls): its stop becomes ets_src. *)
  Definition et_of_src {A : Type}
      (r : Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen1 Sk1 Obj A) : run A :=
    match r with
    | Spec.eval_inst.ev_ok a => etr_ok a
    | Spec.eval_inst.ev_stop w => etr_stop (ets_src w)
    end.

  (* The same on I2's side: its stop becomes ets_dst. *)
  Definition et_of_dst {A : Type}
      (r : Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen2 Sk2 Obj A) : run A :=
    match r with
    | Spec.eval_inst.ev_ok a => etr_ok a
    | Spec.eval_inst.ev_stop w => etr_stop (ets_dst w)
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint et_map {A B : Type} (f : A -> run B) (l : list A) : run (list B) :=
    match l with
    | [] => etr_ok []
    | a :: l' =>
        match f a with
        | etr_stop w => etr_stop w
        | etr_ok b =>
            match et_map f l' with
            | etr_stop w => etr_stop w
            | etr_ok bs => etr_ok (b :: bs)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The image of one cell of a row.  CQL: the function fn of          *)
  (* EvalTransform.gens, Transform.repr, trans0 and trans.             *)
  (* ---------------------------------------------------------------- *)

  (* CQL: Transform.trans0, on I1's representative of a row: a foreign
     key is kept and applied to the translation of its argument; a
     generator g is h's image of g (gens().apply). Anything else: CQL
     throws "Anomaly: please report". *)
  Fixpoint et_trans0 (h : tr) (t : tmI1) {struct t} : run tmI2 :=
    match t with
    | Spec.base_term.t_fk k arg =>
        et_bind (et_trans0 h arg) (fun a => etr_ok (Spec.base_term.t_fk k a))
    | Spec.base_term.t_gen g =>
        match Spec.base_transform.tf_gen_img Gen1_eq_dec h g with
        | Some u => etr_ok u
        | None => etr_stop (ets_missing (Spec.base_transform.tfm_gen g))
        end
    | _ => etr_stop (ets_bad_repr t)
    end.

  (* The row of I2 that h sends the row x of I1 to.  CQL:
     Transform.repr: `a = src().algebra().repr(en1, x1); b = trans0(a);
     return dst().algebra().nf(b);`. The entity argument of repr is not
     used (base_saturate's sat_repr looks a row up by its id alone). *)
  Definition et_repr (h : tr) (T1 : tables1) (T2 : tables2) (x : nat)
      : run nat :=
    match Spec.base_saturate.sat_repr T1 x with
    | None => etr_stop (ets_src (Spec.eval_inst.es_no_repr x))
    | Some a =>
        et_bind (et_trans0 h a) (fun b =>
          match Spec.base_talg.talg_nf Fk1_eq_dec Gen2_eq_dec T2 b with
          | Some x' => etr_ok x'
          | None => etr_stop (ets_dst (Spec.eval_inst.es_no_row_of b))
          end)
    end.

  (* The image of one cell.  CQL: fn = (z, t) -> z.left ?
     Chc.inLeft(h.repr(t.l, z.l)): Chc.inRight(h.trans(z.r)).
     A row of I1 (inl x) becomes a row of I2 (et_repr); a term over S
     (inr t) becomes h's translation of t (base_transform.v tf_apply,
     CQL Transform.trans), with no normal form taken. *)
  Definition et_cell (h : tr) (T1 : tables1) (T2 : tables2) (c : cell1)
      : run cell2 :=
    match c with
    | inl x => et_bind (et_repr h T1 T2 x) (fun x' => etr_ok (inl x'))
    | inr t =>
        match Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h t with
        | inl u => etr_ok (inr u)
        | inr m => etr_stop (ets_missing m)
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The image of a generator (row).  CQL: EvalTransform.gens,         *)
  (* Row.map.                                                          *)
  (* ---------------------------------------------------------------- *)

  (* The image of the row r of eval_Q(I1): the same target entity, the
     same FROM variables in the same order, each cell replaced by its
     image (et_cell). CQL: gens = Term.Gen(gen1.map(fn)), and Row.map,
     `new Row<>(tail.map(f), v, f.apply(x, t), en2, t)`, which maps the
     tail (the older cells) before the head: the cells are done oldest
     first, so the stop reported is the one of the oldest failing cell.
     er_cells holds the most recent cell first, hence the two rev. *)
  Definition eval_trans_gen (h : tr) (T1 : tables1) (T2 : tables2) (r : row1)
      : run (row1 * row2) :=
    et_bind (et_map (fun p => et_bind (et_cell h T1 T2 (snd p))
                                      (fun c => etr_ok (fst p, c)))
                    (rev (Spec.eval_inst.er_cells r)))
      (fun cs => etr_ok (r, Spec.eval_inst.mk_eval_row
                              (Spec.eval_inst.er_en r) (rev cs))).

  (* ---------------------------------------------------------------- *)
  (* The image of a labelled null.  CQL: EvalTransform.sks,            *)
  (* Transform.reprT, Algebra.intoY, convert.                          *)
  (* ---------------------------------------------------------------- *)

  (* CQL: `.convert()`, a cast: a term of I2's type algebra read as a
     term of eval_Q(I2)'s presentation, whose labelled nulls are the
     type algebra's generators. Every part is kept as it is (a
     variable too); a type-algebra term has no foreign keys,
     attributes or generators. *)
  Fixpoint et_convert (y : ttm2) {struct y} : rtm2 :=
    match y with
    | Spec.base_term.t_var v => Spec.base_term.t_var v
    | Spec.base_term.t_sym f args =>
        let fix go (ts : list ttm2) : list rtm2 :=
          match ts with
          | [] => []
          | u :: us => et_convert u :: go us
          end in
        Spec.base_term.t_sym f (go args)
    | Spec.base_term.t_sk g => Spec.base_term.t_sk g
    | Spec.base_term.t_obj o ty => Spec.base_term.t_obj o ty
    | Spec.base_term.t_att a _ => match a with end
    | Spec.base_term.t_fk k _ => match k with end
    | Spec.base_term.t_gen g => match g with end
    end.

  (* The image of the labelled null y of eval_Q(I1) (p = (y, its type),
     an entry of the type algebra's labelled nulls; y is a generator of
     I1's type algebra): I1's representative of y (eval_inst.v
     ev_reprT, CQL src().reprT(Term.Sk(y))), translated by h
     (base_transform.v tf_apply, CQL Transform.trans), read in I2's
     algebra (eval_inst.v ev_intoY with I2's tables and type algebra,
     CQL h.dst().algebra().intoY), then cast (et_convert).
     CQL: EvalTransform.sks,
     `h.dst().algebra().intoY(h.reprT(sk1)).convert()`. *)
  Definition eval_trans_sk (h : tr) (T1 : tables1) (T2 : tables2) (A2 : ta2)
      (p : ygen1 * Ty) : run (ygen1 * rtm2) :=
    let y := fst p in
    et_bind (et_of_src (Spec.eval_inst.ev_reprT V Ty Sym En1 Fk1 Att1
                          En2 Fk2 Att2 Gen1 Sk1 Obj T1
                          (Spec.base_term.t_sk y)))
      (fun a =>
         match Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h a with
         | inr m => etr_stop (ets_missing m)
         | inl b =>
             et_bind (et_of_dst (Spec.eval_inst.ev_intoY V Ty Sym En1 Fk1
                                   Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
                                   Fk1_eq_dec Att1_eq_dec Gen2_eq_dec
                                   Sk2_eq_dec T2 A2 b))
               (fun v => etr_ok (y, et_convert v))
         end).

  (* ---------------------------------------------------------------- *)
  (* Eval on a transform.                                              *)
  (* ---------------------------------------------------------------- *)

  (* Eval of Q on h: I1 -> I2, where T1, A1, q1 are the saturated
     tables, type algebra and decider of h's source and T2, A2, q2
     those of h's target (as eval_inst.v takes them). Order, as CQL's
     constructor: build eval_Q(I1), then eval_Q(I2); then the image of
     every generator (row) of eval_Q(I1), in the order of its entities
     and rows, then the image of every labelled null of eval_Q(I1), in
     the order of its type algebra's nulls. The first step that fails
     is reported. *)
  Definition eval_trans (Q : qry) (h : tr)
      (T1 : tables1) (A1 : ta1) (q1 : qfn1)
      (T2 : tables2) (A2 : ta2) (q2 : qfn2) : run out :=
    et_bind (et_of_src (Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1
                          En2 Fk2 Att2 Gen1 Sk1 Obj
                          V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                          En2_eq_dec Fk2_eq_dec Att2_eq_dec
                          Gen1_eq_dec Sk1_eq_dec Q T1 A1 q1))
      (fun o1 =>
    et_bind (et_of_dst (Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1
                          En2 Fk2 Att2 Gen2 Sk2 Obj
                          V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                          En2_eq_dec Fk2_eq_dec Att2_eq_dec
                          Gen2_eq_dec Sk2_eq_dec Q T2 A2 q2))
      (fun o2 =>
    let rows1 := List.concat (map (fun p => snd (snd p))
                                  (Spec.eval_inst.evo_ens o1)) in
    et_bind (et_map (eval_trans_gen h T1 T2) rows1)
      (fun gs =>
    et_bind (et_map (eval_trans_sk h T1 T2 A2)
                    (Spec.base_talg.talg_sks (Spec.eval_inst.evo_talg o1)))
      (fun ss =>
       etr_ok (mk_eval_trans_out o1 o2 gs ss))))).

  (* ---------------------------------------------------------------- *)
  (* The check at the end of CQL's constructor: validate(false).       *)
  (* ---------------------------------------------------------------- *)

  (* What an external type is given as its class of values, and the
     test of a value against a class (as base_term_type.v takes them;
     CQL: Instance.type uses schema().typeSide.js.java_tys). *)
  Variable Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Local Abbreviation ieq1 :=
    (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2 row1 ygen1 Obj).
  Local Abbreviation ttm1 := (Spec.base_talg.talg_term V Ty Sym Sk1 Att1 Obj).
  Local Abbreviation ans :=
    (eval_trans_answer V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls).

  Local Abbreviation row1_dec :=
    (et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec).
  Local Abbreviation row2_dec :=
    (et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec).
  Local Abbreviation ygen1_dec :=
    (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk1_eq_dec).
  Local Abbreviation ygen2_dec :=
    (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk2_eq_dec).

  (* eval_Q(h) as a transform of presentations, the way validate reads
     it: source eval_Q(I1) with the equations eqs1 (Instance.eqs);
     target eval_Q(I2), whose equations validate never reads (it reads
     dst() only through dst().type and dst().dp()), so none are listed;
     the image of a row r is the term Gen(r') of its image row r'
     (CQL: gens maps to Term.Gen(...)); the images of nulls as built. *)
  Definition eval_trans_tf (Q : qry) (o : out) (eqs1 : list ieq1)
      : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
          row1 ygen1 row2 ygen2 Obj :=
    Spec.base_transform.Build_transform
      (eval_inst_pres Q (eto_src o) eqs1)
      (eval_inst_pres Q (eto_dst o) [])
      (map (fun p => (fst p, Spec.base_term.t_gen (snd p))) (eto_gens o))
      (eto_sks o).

  (* Eval on a transform, whole: build eval_Q(h) (eval_trans), then
     check it as CQL's EvalTransform constructor does last
     (validate(false), EvalTransform.java:99):
       1. every image of a row is a row of eval_Q(I2) whose entity is
          the source row's entity; every image of a null has the null's
          type (first_bad_gen_entry, first_bad_sk_entry: CQL's
          dst().type(...) and the comparison with the source's sort);
          these read the generators and nulls of the two sides and the
          images, not the equations, so they run on eval_trans_tf with
          no equations listed;
       2. every row and every null has an image
          (first_gen_without_image, first_sk_without_image; never
          fires here, as every image list is built from the source's
          own list);
       3. list the equations of eval_Q(I1) (Instance.eqs, walked by
          CQL at validate lines 110-111); a variable met by reprT
          refuses (eta_bad_value);
       4. each equation of eval_Q(I1), translated by the images, has
          one sort and eval_Q(I2)'s decider answers "equal"
          (tf_eqs_check with the switch off: passes 1 and 2).
     The first complaint is returned. *)
  Definition eval_trans_checked (Q : qry) (h : tr)
      (T1 : tables1) (A1 : ta1) (q1 : qfn1)
      (T2 : tables2) (A2 : ta2) (q2 : qfn2) : ans :=
    match eval_trans Q h T1 A1 q1 T2 A2 q2 with
    | etr_stop why => eta_stop why
    | etr_ok o =>
    let F := eval_trans_tf Q o [] in
    match Spec.base_transform_shape.first_bad_gen_entry java_tys obj_test
            V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
            row1_dec row2_dec ygen2_dec F
            (Spec.base_transform.tf_gens F) with
    | Some err => eta_shape err
    | None =>
    match Spec.base_transform_shape.first_bad_sk_entry java_tys obj_test
            V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
            ygen1_dec row2_dec ygen2_dec F
            (Spec.base_transform.tf_sks F) with
    | Some err => eta_shape err
    | None =>
    match Spec.base_transform_shape.first_gen_without_image row1_dec F
            (Spec.base_instance.inst_gens (Spec.base_transform.tf_src F)) with
    | Some err => eta_shape err
    | None =>
    match Spec.base_transform_shape.first_sk_without_image ygen1_dec F
            (Spec.base_instance.inst_sks (Spec.base_transform.tf_src F)) with
    | Some err => eta_shape err
    | None =>
    match eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
            En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
            (eto_src o) with
    | inr y => eta_bad_value y
    | inl eqs1 =>
    match Spec.base_transform_check.tf_eqs_check java_tys obj_test
            V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
            row1_dec ygen1_dec row2_dec ygen2_dec false
            (eval_inst_dp V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
               En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
               Obj_eq_dec Q T2 A2 q2)
            (eval_trans_tf Q o eqs1) with
    | Spec.base_transform_check.tfc_bad err => eta_eqs err
    | Spec.base_transform_check.tfc_ok => eta_ok o
    | Spec.base_transform_check.tfc_types_only => eta_ok o
    end end end end end end end.

End EvalTrans.

Arguments et_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A B} r f.
Arguments et_of_src {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A} r.
Arguments et_of_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A} r.
Arguments et_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A B} f l.
