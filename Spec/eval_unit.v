(* Piece eval-unit: the unit of co-eval and eval (CQL: unit_query Q J).
   Given a query Q: S -> T (rel_query.v) and an instance J on T, the
   transform from J to eval Q (coeval Q J), computed the way CQL's
   CoEvalEvalUnitTransform constructor does it. J is passed in as its
   presentation JP, its saturated tables JT (base_saturate.v), its raw
   type algebra JA (base_talg.v) and its talg_reduction jreduction.
     0. J's own simplification R:= base_talg_simplify.v's
        talg_simplify JA jreduction (the type algebra that remains,
        ts_talg R, and the definitions of the generators removed,
        ts_defs R); its first round walks JA's equations in the order
        of JA's list, so J's equation order is the one JA was built
        with, the caller's (CQL: InitialAlgebra's TalgSimplifier, which
        J.algebra() reads for a literal instance);
     1. coeval Q J, as eval_coeval_simp.v's coeval_tables_simp
        computes it from JS = inst_sch JP, JT, JA and R: J's labelled
        nulls and type equations those of ts_talg R, J's attribute
        values the raw values with R's definitions applied (CQL: J =
        new CoEvalInstance<>(Q, I, options), which reads I.algebra());
     2. eval Q (coeval Q J), as eval_inst_simp.v's eval_inst_simp
        computes it on the co-eval's tables and the simplification of
        its type algebra (cv_out_simp), with a decider for the co-eval
        passed in by the caller; its presentation as eval_trans.v's
        eval_inst_pres and eval_inst_eqs give it, so its labelled nulls
        are those that remain after the co-eval's simplification
        (CQL: K = new EvalInstance<>(Q, J, options));
     3. the image of each generator g of J, of entity e: the row of e
        in eval Q (coeval Q J) whose cell for each FROM variable v of
        e's block, taken in that row's plan order, is the row of the
        co-eval generator (v, x, e), x being g's row in J (CQL: gens,
        Row.mkRow(K.order(en2),...)); for a type-sorted v the cell is
        the co-eval's representative of its labelled null (v, x, e)
        (CQL: J.reprT(Term.Sk(...)));
     4. the image of each labelled null s of J: J's value of s read
        through R (its definition when the simplification removed s,
        s itself when it remains; CQL: I.algebra().sk(sk)), its
        type-algebra generators y renamed to the labelled nulls
        inl (inr y) of eval Q (coeval Q J) (CQL: sks, trans0, the line
        marked with a TODO);
     5. as CQL's validate reads each image (dst().type), the image of
        a generator must be a generator (row) of eval Q (coeval Q J)
        and every labelled null in the image of a labelled null must be
        one of its labelled nulls; otherwise the run stops and says
        which (CQL: "... has no associated type").
   The first step that fails is reported; every lookup that can fail
   gives an error value, never a made-up answer. Nothing here loops;
   the places a run may not finish are those of coeval_tables_simp
   (saturation's step limit `fuel`) and the WHERE questions of
   eval_inst_simp (the caller's decider's own limit); each says so.
   Scope: queries the eval_inst accepts. A block with a
   type-sorted FROM variable is refused in step 2 (es_type_var of
   eval_inst.v's ev_ens; the case is the piece eval-tydom), so the
   type-sorted branch of step 3 is not reached.
   Not here: building JT and JA from JP (base_saturate.v, base_talg.v;
   that they are JP's is the caller's input relation, as in
   eval_coeval.v), and so the choice of J's equation order;
   refusing J on the wrong schema, Q.dst = J.schema (eval-unit-check;
   coeval_tables_simp runs its own two tests); the rest of
   Transform.validate, i.e. the sort comparisons and the check that
   J's equations hold after translation (eval-adjoint); the claim that
   this is the unit of the adjunction (eval-adjoint); CQL's join
   reordering (the plan order is eval_inst's declared FROM order);
   options other than those coeval_tables_simp takes and J's
   talg_reduction; printing.
   Sources: CQL CombinatorParser unitq,
   TransExpCoEvalEvalUnit, CoEvalEvalUnitTransform, Row, Chc, Triple,
   Algebra.reprT, Transform.validate, Instance.type, Term.type,
   EvalInstance, EvalAlgebra, SaturatedInstance, CoEvalInstance,
   InitialAlgebra, TalgSimplifier; paper Prop. LambdaGammaadj; Lean
   P8_6; eval_inst_simp.v, base_talg_simplify.v, eval_coeval.v;
   eval_coeval_simp.v, addendum B.*)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_transform Spec.base_diverge_guard Spec.base_schema
  Spec.rel_query Spec.sigma_check Spec.eval_inst Spec.eval_coeval_pres
  Spec.eval_coeval Spec.eval_trans Spec.base_talg_simplify
  Spec.eval_inst_simp Spec.eval_coeval_simp.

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
(* Why there is no unit.                                               *)
(* ------------------------------------------------------------------ *)

(* Type arguments: TE IM OK OV NM RT OX the parts of schema expressions
   (as eval_coeval.v takes them); V, Ty, Sym, Obj shared; En1, Fk1, Att1
   those of S (Q's source, the co-eval's schema); En2, Fk2, Att2 those
   of T (Q's target, J's schema and the schema of eval Q (coeval Q J));
   Gen, Sk the generators and labelled nulls of J's presentation.

   eus_input_simp why  simplifying J's type algebra JA stopped
                       (base_talg_simplify.v talg_simplify: a
                       contradiction among J's type equations; CQL:
                       TalgSimplifier, "Contradictions: ")
   eus_coeval why      building coeval Q J stopped (eval_coeval.v's
                       stops, as eval_coeval_simp.v gives them)
   eus_eval why        building eval Q (coeval Q J) stopped
                       (eval_inst_simp.v), or the co-eval's
                       representative of a type-sorted cell could not
                       be read (eval_inst.v ev_reprT)
   eus_eval_value y    listing the equations of eval Q (coeval Q J)
                       met the variable y in a value of the co-eval's
                       type algebra (CQL: "Please report, reprT on" in
                       Algebra.reprT, run by K's validate)
   eus_no_gen_row g    the generator g of J has no row in J's tables
                       (CQL: I.algebra().gen(gen))
   eus_no_block e      Q has no block for J's entity e (CQL:
                       Q.ens.get(en2))
   eus_no_plan e       eval Q (coeval Q J) has no plan for e (CQL:
                       K.order(en2))
   eus_no_copy_row c   the generator c = (v, x, e) of coeval Q J has no
                       row in its tables (CQL: J.algebra().gen(...))
   eus_no_sk_value s   J's simplification R has no value for the
                       labelled null s: s is neither defined nor left
                       (s is not a generator of JA)
                       (CQL: I.algebra().sk(sk))
   eus_sk_variable s   J's value of s holds a variable (CQL trans0:
                       "Anomaly: please report")
   eus_gen_not_in_dst g r
                       the image r of the generator g is not a
                       generator of eval Q (coeval Q J) (CQL: validate,
                       dst().type throws)
   eus_sk_not_in_dst s y
                       the image of the labelled null s holds the
                       labelled null y, which eval Q (coeval Q J) does
                       not have (CQL: validate, dst().type: "the
                       labelled null... has no associated type") *)
Inductive eval_unit_stop
    (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| eus_input_simp
    (why : Spec.base_talg_simplify.ts_stop V Ty Sym Sk Att2 Obj)
| eus_coeval
    (why : Spec.eval_coeval.coeval_tables_stop TE IM OK OV NM RT OX V Ty Sym
             En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj)
| eus_eval
    (why : Spec.eval_inst.eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             (Spec.eval_coeval_pres.ce_gen V En2)
             (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
| eus_eval_value
    (y : Spec.base_talg.talg_term V Ty Sym
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1 Obj)
| eus_no_gen_row (g : Gen)
| eus_no_block (e : En2)
| eus_no_plan (e : En2)
| eus_no_copy_row (c : Spec.eval_coeval_pres.ce_gen V En2)
| eus_no_sk_value (s : Sk)
| eus_sk_variable (s : Sk)
| eus_gen_not_in_dst (g : Gen)
    (r : Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
           (Spec.eval_coeval_pres.ce_gen V En2)
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
| eus_sk_not_in_dst (s : Sk)
    (y : Spec.base_talg.talg_gen (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1).

(* A computation that gives an A or stops with a reason. *)
Inductive eval_unit_run
    (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A : Type)
  : Type :=
| eur_ok (a : A)
| eur_stop (why : eval_unit_stop TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1
                    En2 Fk2 Att2 Gen Sk Obj).

Arguments eus_input_simp {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} why.
Arguments eus_coeval {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} why.
Arguments eus_eval {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} why.
Arguments eus_eval_value {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} y.
Arguments eus_no_gen_row {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} g.
Arguments eus_no_block {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} e.
Arguments eus_no_plan {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} e.
Arguments eus_no_copy_row {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} c.
Arguments eus_no_sk_value {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} s.
Arguments eus_sk_variable {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} s.
Arguments eus_gen_not_in_dst {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} g r.
Arguments eus_sk_not_in_dst {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} s y.
Arguments eur_ok {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} a.
Arguments eur_stop {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} why.

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* euo_jsimp   J's own simplification R (talg_simplify JA jreduction).
               CQL: the TalgSimplifier of I's InitialAlgebra
   euo_coeval  coeval Q J, as eval_coeval_simp.v hands it back.
               CQL: CoEvalEvalUnitTransform.J
   euo_eval    eval Q (coeval Q J), as eval_inst_simp.v hands it back.
               CQL: CoEvalEvalUnitTransform.K
   euo_tf      the unit: source J's presentation; target the
               presentation of eval Q (coeval Q J) (eval_trans.v
               eval_inst_pres, with the equations eval_inst_eqs lists);
               generator g |-> Gen(its row), for each generator of J
               in the order of J's presentation, each once; labelled
               null s |-> its image, for each labelled null of J in
               that order, each once.  CQL: src() = I, dst() = K,
               gens, sks *)
Record eval_unit_out (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type := mk_eval_unit_out {
  euo_jsimp :
    Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj;
  euo_coeval :
    Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj;
  euo_eval :
    Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      (Spec.eval_coeval_pres.ce_gen V En2)
      (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj;
  euo_tf :
    Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen Sk
      (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1
         (Spec.eval_coeval_pres.ce_gen V En2)
         (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
      (Spec.base_talg.talg_gen (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Att1)
      Obj
}.

Arguments mk_eval_unit_out {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _ _.
Arguments euo_jsimp {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments euo_coeval {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments euo_eval {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments euo_tf {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.

(* The entries of l whose key has no earlier entry, in order (CQL
   walks a map's keys, each once; base_instance.v reads such lists by
   the first entry of a key). *)
Fixpoint eu_firsts {A B : Type} (A_eq_dec : forall x y : A, {x = y} + {x <> y})
    (seen : list A) (l : list (A * B)) : list (A * B) :=
  match l with
  | [] => []
  | (a, b) :: l' =>
      if in_dec A_eq_dec a seen then eu_firsts A_eq_dec seen l'
      else (a, b) :: eu_firsts A_eq_dec (a :: seen) l'
  end.

Section EvalUnit.

  Variables TE IM OK OV NM RT OX : Type.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.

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
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation run A :=
    (eval_unit_run TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
       Gen Sk Obj A).
  Local Abbreviation SRX := (Spec.sigma_check.sch_rx TE IM OK OV NM RT OX).
  Local Abbreviation QRY :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  (* J: its presentation, its tables, its raw type algebra and the
     simplification of it, on T. *)
  Local Abbreviation pres2 :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation tables2 :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ttm2 := (Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj).
  Local Abbreviation ta2 := (Spec.base_talg.talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation simp2 :=
    (Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj).
  (* coeval Q J, on S: its generators and labelled nulls. *)
  Local Abbreviation G := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation K := (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2).
  Local Abbreviation col1 := (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation dec1 :=
    (Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 G K Obj col1).
  Local Abbreviation tables1 :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation qfn1 :=
    (Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 G K Obj).
  (* eval Q (coeval Q J), on T: rows, labelled nulls, terms. *)
  Local Abbreviation cell := (Spec.eval_inst.eval_cell V Ty Sym Fk1 Att1 G K Obj).
  Local Abbreviation row := (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 G K Obj).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen K Att1).
  Local Abbreviation rtm := (Spec.base_term.term V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation eo :=
    (Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G K Obj).
  Local Abbreviation out :=
    (eval_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  Local Abbreviation G_eq_dec :=
    (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  Local Abbreviation K_eq_dec :=
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec).
  Local Abbreviation ygen_eq_dec :=
    (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec K_eq_dec).
  Local Abbreviation row_eq_dec :=
    (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec G_eq_dec K_eq_dec Obj_eq_dec).

  (* ---------------------------------------------------------------- *)
  (* Plumbing.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* Go on with the value, or pass the reason on unchanged. *)
  Definition eu_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | eur_ok a => f a
    | eur_stop w => eur_stop w
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint eu_map {A B : Type} (f : A -> run B) (l : list A) : run (list B) :=
    match l with
    | [] => eur_ok []
    | a :: l' =>
        match f a with
        | eur_stop w => eur_stop w
        | eur_ok b =>
            match eu_map f l' with
            | eur_stop w => eur_stop w
            | eur_ok bs => eur_ok (b :: bs)
            end
        end
    end.

  (* A step of eval_inst.v on the co-eval: its stop becomes eus_eval. *)
  Definition eu_of_eval {A : Type}
      (r : Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G K Obj A)
      : run A :=
    match r with
    | Spec.eval_inst.ev_ok a => eur_ok a
    | Spec.eval_inst.ev_stop w => eur_stop (eus_eval w)
    end.

  (* ---------------------------------------------------------------- *)
  (* The image of a generator.  CQL: gens.                             *)
  (* ---------------------------------------------------------------- *)

  (* The cell of the FROM variable v in the image of a generator whose
     row in J is x and whose entity is e; `from` is the FROM clause of
     e's block.  CQL: `if (Q.ens.get(en2).gens.containsKey(v))
     tuple.put(v, Chc.inLeft(J.algebra().gen(new Triple<>(v, x, en2))))
     else tuple.put(v, Chc.inRight(J.reprT(Term.Sk(Chc.inLeft(
     Chc.inLeft(new Triple<>(v, x, en2)))))))`, J being the co-eval:
       entity-sorted v: the row of the co-eval generator (v, x, e) in
         the co-eval's tables CT (inl);
       otherwise: the co-eval's representative (eval_inst.v ev_reprT)
         of its type-algebra generator inl (v, x, e), i.e. of its
         labelled null (v, x, e) (inr). *)
  Definition eu_cell (CT : tables1)
      (from : list (V * (En1 + Ty))) (x : nat) (e : En2) (v : V)
      : run (V * cell) :=
    match Spec.base_term_type.assoc_lookup V_eq_dec v from with
    | Some (inl _) =>
        match Spec.base_saturate.sat_gen Fk1_eq_dec G_eq_dec CT (v, x, e) with
        | Some y => eur_ok (v, inl y)
        | None => eur_stop (eus_no_copy_row (v, x, e))
        end
    | _ =>
        eu_bind
          (eu_of_eval (Spec.eval_inst.ev_reprT V Ty Sym En1 Fk1 Att1
                         En2 Fk2 Att2 G K Obj CT
                         (Spec.base_term.t_sk (inl (inl (v, x, e) : K)))))
          (fun t => eur_ok (v, inr t))
    end.

  (* The image of the generator g of J, of entity e (an entry of J's
     presentation), as a row of eval Q (coeval Q J): the cells of the
     plan of e (eval_inst.v evo_ens, CQL K.order(en2)) in that order,
     put into a row the way Row.mkRow does it (each new variable on top
     of the row so far, so the last variable is the head: hence rev).
     Then the row must be a generator of eval Q (coeval Q J) (CQL:
     validate's dst().type on Term.Gen of it). *)
  Definition eu_gen_img (JT : tables2) (CT : tables1) (Q : QRY) (o : eo)
      (p : Gen * En2) : run (Gen * rtm) :=
    let g := fst p in
    let e := snd p in
    match Spec.base_saturate.sat_gen Fk2_eq_dec Gen_eq_dec JT g with
    | None => eur_stop (eus_no_gen_row g)
    | Some x =>
    match Spec.rel_query.q_block_of En2_eq_dec Q e with
    | None => eur_stop (eus_no_block e)
    | Some b =>
    match Spec.base_term_type.assoc_lookup En2_eq_dec e
            (Spec.eval_inst.evo_ens o) with
    | None => eur_stop (eus_no_plan e)
    | Some (plan, _) =>
        eu_bind (eu_map (eu_cell CT (Spec.rel_query.qb_from b) x e) plan)
          (fun cs =>
             let r := Spec.eval_inst.mk_eval_row e (rev cs) in
             match Spec.base_term_type.assoc_lookup row_eq_dec r
                     (Spec.eval_trans.eval_inst_gens o) with
             | None => eur_stop (eus_gen_not_in_dst g r)
             | Some _ => eur_ok (g, Spec.base_term.t_gen r)
             end)
    end end end.

  (* ---------------------------------------------------------------- *)
  (* The image of a labelled null.  CQL: sks, trans0.                  *)
  (* ---------------------------------------------------------------- *)

  (* CQL trans0 on a value of J's type algebra: a generator y becomes
     the labelled null inl (inr y) of eval Q (coeval Q J) (Term.Sk(
     Chc.inLeft(Chc.inRight(y))): the co-eval's labelled null inr y,
     as a generator of the co-eval's type algebra); a typeside symbol
     is kept, its arguments done left to right; an external value
     stays (asObj). A variable: CQL throws ("Anomaly: please report"),
     here None. *)
  Fixpoint eu_trans0 (t : ttm2) {struct t} : option rtm :=
    match t with
    | Spec.base_term.t_sk y => Some (Spec.base_term.t_sk (inl (inr y : K)))
    | Spec.base_term.t_sym f args =>
        let fix go (ts : list ttm2) : option (list rtm) :=
          match ts with
          | [] => Some []
          | u :: us =>
              match eu_trans0 u with
              | None => None
              | Some u' =>
                  match go us with
                  | None => None
                  | Some us' => Some (u' :: us')
                  end
              end
          end in
        match go args with
        | None => None
        | Some args' => Some (Spec.base_term.t_sym f args')
        end
    | Spec.base_term.t_obj o ty => Some (Spec.base_term.t_obj o ty)
    | Spec.base_term.t_var _ => None
    | Spec.base_term.t_att a _ => match a with end
    | Spec.base_term.t_fk k _ => match k with end
    | Spec.base_term.t_gen g => match g with end
    end.

  (* The labelled nulls of a term, left to right. *)
  Fixpoint eu_term_sks (t : rtm) {struct t} : list ygen :=
    match t with
    | Spec.base_term.t_sk y => [y]
    | Spec.base_term.t_sym _ args =>
        let fix go (ts : list rtm) : list ygen :=
          match ts with
          | [] => []
          | u :: us => eu_term_sks u ++ go us
          end in
        go args
    | Spec.base_term.t_att _ u => eu_term_sks u
    | Spec.base_term.t_fk _ u => eu_term_sks u
    | _ => []
    end.

  (* The image of the labelled null s of J (an entry of J's
     presentation): J's value of s read through J's simplification R
     (CQL: I.algebra().sk(sk), for a literal instance
     InitialAlgebra.reprT0 = talg.simpl(Term.Sk(inLeft(sk)));
     base_talg_simplify.v's ts_sk_value: its definition when s was
     removed, s when it remains), through trans0. Then every labelled
     null in it must be a labelled null of eval Q (coeval Q J), whose
     labelled nulls are those of the type algebra that remains after
     the co-eval's simplification (CQL: validate's dst().type on the
     image, K.sks() = alg.talg().sks = J.algebra().talg().sks; the
     first one missing is reported). *)
  Definition eu_sk_img (R : simp2) (o : eo) (p : Sk * Ty) : run (Sk * rtm) :=
    let s := fst p in
    match Spec.base_talg_simplify.ts_sk_value Att2_eq_dec Sk_eq_dec R s with
    | None => eur_stop (eus_no_sk_value s)
    | Some v =>
        match eu_trans0 v with
        | None => eur_stop (eus_sk_variable s)
        | Some t =>
            let have := map fst (Spec.base_talg.talg_sks (Spec.eval_inst.evo_talg o)) in
            match find (fun y => if in_dec ygen_eq_dec y have then false else true)
                       (eu_term_sks t) with
            | Some y => eur_stop (eus_sk_not_in_dst s y)
            | None => eur_ok (s, t)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The unit.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* The unit of Q at J: J -> eval Q (coeval Q J).
       o d fuel order reduction require fast XJ XQ
                  what eval_coeval_simp.v's coeval_tables_simp takes
                  besides J and Q, in its order (options, the co-eval's
                  saturation decider, the step limit, the order of the
                  co-eval's equations, the co-eval's talg_reduction,
                  the consistency options, the two schema expressions
                  of its typing test)
       JP JT JA   J: its presentation on T, its tables (base_saturate.v)
                  and its raw type algebra (base_talg.v), its
                  equations in the order J's equations were taken;
                  JS:= inst_sch JP is the schema passed to
                  coeval_tables_simp
       jreduction J's talg_reduction, for J's own simplification
       Q          the query
       q          the decider eval_inst_simp asks on coeval Q J
                  (a caller argument: no piece builds it from the
                  co-eval's output). In CQL it is the co-eval
                  instance's InitialAlgebra.eq: an entity decider on
                  the saturated entity collage and a type decider on
                  the type algebra, as Spec.eval_coeval_trans.coeval_dp
                  builds them; a decider built on cv_out_col alone
                  lacks the types and refuses any WHERE
     Steps, as CQL's constructor, the first that stops reported:
       0. J's simplification R:= talg_simplify JA jreduction;
       1. coeval Q J (coeval_tables_simp on JS JT JA R);
       2. eval Q on it (eval_inst_simp, on the co-eval's tables and
          the simplification of its type algebra, cv_out_simp), and
          the equations of its presentation (eval_trans.v
          eval_inst_eqs; CQL: K's validate);
       3. the image of each generator of J, in the order of JP, each
          generator once (eu_gen_img);
       4. the image of each labelled null of J, in the order of JP,
          each null once (eu_sk_img, reading J's values through R). *)
  Definition eval_unit (o : Spec.base_diverge_guard.diverge_opts) (d : dec1)
      (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
      (XJ XQ : SRX) (JP : pres2) (JT : tables2) (JA : ta2) (jreduction : Z)
      (Q : QRY) (q : qfn1) : run out :=
    match Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
            Att2_eq_dec Sk_eq_dec Obj_eq_dec JA jreduction with
    | Spec.base_talg_simplify.ts_fail w => eur_stop (eus_input_simp w)
    | Spec.base_talg_simplify.ts_ok R =>
    match Spec.eval_coeval_simp.coeval_tables_simp TE_eq_dec IM_eq_dec
            OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec
            Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
            Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec o d fuel order
            reduction require fast XJ XQ (Spec.base_instance.inst_sch JP) JT
            JA R Q with
    | Spec.eval_coeval.cv_stop w => eur_stop (eus_coeval w)
    | Spec.eval_coeval.cv_ok C =>
        let CT := Spec.eval_coeval.cv_out_tables C in
        let CR := Spec.eval_coeval.cv_out_simp C in
        eu_bind (eu_of_eval (Spec.eval_inst_simp.eval_inst_simp V Ty Sym En1
                               Fk1 Att1 En2 Fk2 Att2 G K Obj
                               V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                               En2_eq_dec Fk2_eq_dec Att2_eq_dec
                               G_eq_dec K_eq_dec Q CT CR q))
          (fun ev =>
        match Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                G_eq_dec K_eq_dec Obj_eq_dec ev with
        | inr y => eur_stop (eus_eval_value y)
        | inl eqs =>
            eu_bind (eu_map (eu_gen_img JT CT Q ev)
                       (eu_firsts Gen_eq_dec [] (Spec.base_instance.inst_gens JP)))
              (fun gs =>
            eu_bind (eu_map (eu_sk_img R ev)
                       (eu_firsts Sk_eq_dec [] (Spec.base_instance.inst_sks JP)))
              (fun ss =>
               eur_ok (mk_eval_unit_out R C ev
                         (Spec.base_transform.Build_transform JP
                            (Spec.eval_trans.eval_inst_pres Q ev eqs) gs ss))))
        end)
    end end.

End EvalUnit.

Arguments eu_bind {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B} r f.
Arguments eu_map {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B} f l.
Arguments eu_of_eval {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} r.
Arguments eval_unit
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  o d fuel order reduction require fast XJ XQ JP JT JA jreduction Q q.
