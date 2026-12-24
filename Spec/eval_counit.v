(* Piece eval-counit: the counit of co-eval -| eval.
   Given a query Q: S -> T (rel_query.v) and an instance I on S, given
   as its presentation IP, the tables entity-side saturation made for
   it (base_saturate.v), its type algebra (base_talg.v) and its decider
   (base_decide.v), compute the transform  coeval_Q(eval_Q(I)) -> I  the
   way CQL's CoEvalEvalCoUnitTransform does:
     - J = eval_Q(I): eval_inst of eval_inst.v on I's tables, type
       algebra and decider (CQL: J = new EvalInstance<>(Q, I, options));
     - J passed to co-eval: eval's answer read as the tables and the
       type algebra co-eval takes for its instance on T. J's row ids are
       the positions of eval's rows, in eval's order; a row equal
       (eval_row_eqb, CQL Row.equals) to an earlier one has the earlier
       one's id. J's type algebra is I's, its nulls tagged inl (CQL:
       EvalAlgebra.talg0 = I.algebra().talg());
     - K = coeval_Q(J), as CQL's CoEvalInstance builds it (CQL: K = new
       CoEvalInstance<>(Q, J, options)): the test Q.dst equals
       J.schema(), J.schema() being Q.dst; K's presentation, built from
       the parts of eval_coeval_pres.v, except that J's value of
       an attribute at a row is eval's value term itself (CQL:
       J.algebra().att(att, j), EvalAlgebra.att), not a generator of J's
       type algebra; then the same steps as coeval_tables of
       eval_coeval.v after its presentation (collage in the order
       `order`, divergence pre-check, saturation, type algebra,
       simplification, consistency check). K's presentation is the
       source of the transform;
     - the target is I itself (CQL: dst() returns I);
     - a generator (v, j, t) of K goes to I's representative of the row
       of I held in row j's cell for v; a cell holding a term is refused
       (CQL line 103: "Not supported - please report");
     - a labelled null inr y of K, y one of I's type-algebra generators,
       goes to I.reprT(y) (CQL: I.reprT(Term.Sk(y.r)));
     - a labelled null inl (v, j, t) of K goes to the term in row j's
       cell for v; a cell holding a row of I is refused (CQL line 114:
       Util.anomaly()).
   Scope: queries the eval_inst accepts. A block with a
   type-sorted FROM variable (CQLEX/Compose.cql line 180) is refused by
   eval_inst (es_type_var) and so here (ecu_eval); that case is out of
   scope until piece eval-tydom covers it.
   Defined only where every step finishes: when eval stops, co-eval's
   saturation runs out of steps, or any lookup fails, the answer is
   that stop, tagged with its step; no table and no image is made up.
   eval_coeval.v is used as drafted (its answer types, coeval_collage,
   coeval_size).
   Not here: the wrong-schema refusal of the counit expression
   (eval-counit-check); the check CQL runs at the end of the
   constructor, validate; the claim that the answer is a transform and
   is the counit of the adjunction (eval-adjoint); how eval is built
   (eval-inst); the parts of co-eval's presentation and of its tables
   that are reused here (eval-coeval-pres, eval-coeval); computing I's
   tables, type algebra and decider from IP.
   Sources: CQL TransExpCoEvalEvalCoUnit,
   CoEvalEvalCoUnitTransform, EvalInstance, Row, CoEvalInstance,
   Algebra.repr / reprT; paper Lambda_M -| Gamma_M; Lean adjunction.*)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform Spec.rel_query
  Spec.eval_inst.
From CqlCoq Require Spec.base_term_type Spec.base_map_comp
  Spec.base_talg_simplify Spec.base_consistency
  Spec.eval_coeval_pres Spec.eval_coeval.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.

(* ------------------------------------------------------------------ *)
(* Why there is no answer.                                             *)
(* ------------------------------------------------------------------ *)

(* Type arguments: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S
   (Q's source, I's schema); En2, Fk2, Att2 those of T (Q's target);
   Gen, Sk the generators and labelled nulls of I's presentation.
   r, r' are rows of eval_Q(I) (eval_inst.v eval_row); j is a row id
   of J; g is a generator (v, j, t) of K; s a labelled null of K.

   ecu_eval w          eval_Q(I) stopped, for the reason w of
                       eval_inst.v (a block with a type-sorted FROM
                       variable is es_type_var: out of scope)
                       (CQL: new EvalInstance<>(Q, I, options))
   ecu_no_fks r        eval's answer has no foreign-key entry for r
   ecu_fk_target r k r'
                       eval sends r along k to r', which is not one of
                       eval's rows (CQL: J.algebra().fk(k, r) is r',
                       a row that J.algebra().en does not list)
   ecu_no_atts r       eval's answer has no attribute entry for r
   ecu_no_att_value r a
                       eval's attribute entry for r has no value for
                       the attribute a of T
                       (CQL: J.algebra().att(a, r))
   ecu_no_row j        j is not the id of a row of J
   ecu_coeval w        coeval_Q(J) stopped, for the reason w of
                       eval_coeval.v (Q.dst not equal to J.schema(),
                       a lookup of the presentation, the equation
                       order, divergence pre-check, saturation out of
                       steps / refused / undecided, type algebra,
                       simplification, consistency) (CQL: new
                       CoEvalInstance<>(Q, J, options)). The expression
                       test cv_type_refused is never given: the counit
                       compares no schema expressions
   ecu_no_cell v r     r has no cell for v (CQL: Row.get,
                       Util.anomaly())
   ecu_gen_cell_term g the generator g = (v, j, t): j's cell for v is
                       a term, not a row of I (CQL line 103: throw new
                       RuntimeException("Not supported - please
                       report"))
   ecu_sk_cell_row g   the labelled null inl g, g = (v, j, t): j's cell
                       for v is a row of I, not a term (CQL line 114:
                       Util.anomaly())
   ecu_no_repr g x     the generator g: I's tables give no
                       representative of the row x of I
                       (CQL: I.algebra().repr(t, x))
   ecu_reprT s w       the labelled null s: I.reprT stopped with the
                       reason w of eval_inst.v (ev_reprT)
   ecu_sk_att s        the labelled null s of K is inr (inr (x, a)), a
                       value x.a of J's type algebra; J's type algebra
                       has no such generator (it is I's), so K has no
                       such null. The type of K's nulls (ce_sk of
                       eval_coeval_pres.v) has room for it. *)
Inductive eval_counit_stop
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type) : Type :=
| ecu_eval (w : eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
| ecu_no_fks (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
| ecu_fk_target (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (k : Fk2)
                (r' : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
| ecu_no_atts (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
| ecu_no_att_value (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (a : Att2)
| ecu_no_row (j : nat)
| ecu_coeval
    (w : Spec.eval_coeval.coeval_tables_stop unit unit unit unit unit unit unit
           V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (talg_gen Sk Att1) Obj)
| ecu_no_cell (v : V) (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
| ecu_gen_cell_term (g : Spec.eval_coeval_pres.ce_gen V En2)
| ecu_sk_cell_row (g : Spec.eval_coeval_pres.ce_gen V En2)
| ecu_no_repr (g : Spec.eval_coeval_pres.ce_gen V En2) (x : nat)
| ecu_reprT
    (s : Spec.eval_coeval_pres.ce_sk V En2 (talg_gen Sk Att1) Att2)
    (w : eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
| ecu_sk_att
    (s : Spec.eval_coeval_pres.ce_sk V En2 (talg_gen Sk Att1) Att2).

(* A computation that gives an A or stops with a reason. *)
Inductive eval_counit_run
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A : Type) : Type :=
| ecr_ok (a : A)
| ecr_stop (why : eval_counit_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen Sk Obj).

Arguments ecu_eval {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
Arguments ecu_no_fks {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r.
Arguments ecu_fk_target {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r k r'.
Arguments ecu_no_atts {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r.
Arguments ecu_no_att_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r a.
Arguments ecu_no_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} j.
Arguments ecu_coeval {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
Arguments ecu_no_cell {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} v r.
Arguments ecu_gen_cell_term {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} g.
Arguments ecu_sk_cell_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} g.
Arguments ecu_no_repr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} g x.
Arguments ecu_reprT {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} s w.
Arguments ecu_sk_att {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} s.
Arguments ecr_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} a.
Arguments ecr_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} why.

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* eco_eval    eval_Q(I) as eval_inst.v computes it (rows by target
               entity, foreign keys, attributes, type algebra).
               CQL: the field J
   eco_jt      J's tables as co-eval reads them: row ids, each row's
               entity and representative, foreign keys
   eco_ja      J's type algebra as co-eval reads it: I's
   eco_coeval  coeval_Q(J) as tables (presentation, collage, entity
               side, type algebra, simplified type algebra), in the
               record of eval_coeval.v.
               CQL: the field K, src()
   eco_trans   the counit: tf_src is eco_coeval's presentation, tf_dst
               is I's presentation, tf_gens the image of every
               generator of tf_src in its order, tf_sks the image of
               every labelled null of tf_src in its order.
               CQL: gens(), sks(), src(), dst() *)
Record eval_counit_out (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type := mk_eval_counit_out {
  eco_eval : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj;
  eco_jt : sat_tables V Ty En2 Sym Fk2 Att2
             (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
             (talg_gen Sk Att1) Obj;
  eco_ja : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj;
  eco_coeval : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (talg_gen Sk Att1) Obj;
  eco_trans : transform V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 (talg_gen Sk Att1) Att2)
                Gen Sk Obj
}.

Arguments mk_eval_counit_out {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  _ _ _ _ _.
Arguments eco_eval {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments eco_jt {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments eco_ja {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments eco_coeval {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments eco_trans {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.

Section EvalCounit.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  (* CQL compares all of these with equals (map keys, Row.equals,
     Term.equals); eval_inst and co-eval need them. *)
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
    (eval_counit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A).
  Local Abbreviation qry := (query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  (* I: its presentation, tables, type algebra, decider; its terms. *)
  Local Abbreviation presI := (inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tablesI := (sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation taI := (talg V Ty Sym Sk Att1 Obj).
  Local Abbreviation qfnI := (question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ttmI := (talg_term V Ty Sym Sk Att1 Obj).
  (* J = eval_Q(I): its rows, its nulls (I's type-algebra generators),
     its tables and type algebra as co-eval takes them. *)
  Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ygen := (talg_gen Sk Att1).
  Local Abbreviation evout :=
    (eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation tablesJ := (sat_tables V Ty En2 Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation tmJ := (term V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation taJ := (talg V Ty Sym ygen Att2 Obj).
  Local Abbreviation ttmJ := (talg_term V Ty Sym ygen Att2 Obj).
  (* K = coeval_Q(J): its generators and labelled nulls. *)
  Local Abbreviation G := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation K := (Spec.eval_coeval_pres.ce_sk V En2 ygen Att2).
  Local Abbreviation presK := (inst_pres V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation eqK := (inst_eq V Ty Sym Fk1 Att1 G K Obj).
  Local Abbreviation cerr :=
    (Spec.eval_coeval_pres.coeval_error V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation colK := (collage V Ty En1 Sym Fk1 Att1 G K Obj).
  Local Abbreviation decK := (decider V Ty En1 Sym Fk1 Att1 G K Obj colK).
  Local Abbreviation cvout :=
    (Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2 Att2 ygen Obj).
  Local Abbreviation out :=
    (eval_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  (* ---------------------------------------------------------------- *)
  (* Plumbing.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* Go on with the value, or pass the reason on unchanged. *)
  Definition ecu_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | ecr_ok a => f a
    | ecr_stop w => ecr_stop w
    end.

  (* The value, or stop with the reason given. *)
  Definition ecu_of_option {A : Type} (o : option A)
      (w : eval_counit_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      : run A :=
    match o with
    | Some a => ecr_ok a
    | None => ecr_stop w
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint ecu_map {A B : Type} (f : A -> run B) (l : list A) : run (list B) :=
    match l with
    | [] => ecr_ok []
    | a :: l' =>
        match f a with
        | ecr_stop w => ecr_stop w
        | ecr_ok b =>
            match ecu_map f l' with
            | ecr_stop w => ecr_stop w
            | ecr_ok bs => ecr_ok (b :: bs)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* J's rows and their ids.                                           *)
  (* ---------------------------------------------------------------- *)

  (* Equal rows.  CQL: Row.equals (eval_inst.v eval_row_eqb). *)
  Definition ecu_row_eqb (r s : row) : bool :=
    eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec r s.

  (* eval's rows, target entity by target entity in the order of T's
     entities, each entity's rows in eval's order (the list eval_inst
     itself walks for foreign keys and attributes).
     CQL: J.algebra().en(t) for each t. *)
  Definition ecu_rows (E : evout) : list row :=
    List.concat (map (fun p => snd (snd p)) (evo_ens E)).

  (* The position, counted from i, of the first row of l equal to r. *)
  Fixpoint ecu_index (r : row) (l : list row) (i : nat) : option nat :=
    match l with
    | [] => None
    | s :: l' => if ecu_row_eqb r s then Some i else ecu_index r l' (S i)
    end.

  (* The id of the row r of J: the position of the first of eval's rows
     equal to r (CQL keys J's rows by Row.equals, so equal rows are one
     row). None when r is not equal to any of eval's rows. *)
  Definition ecu_row_id (E : evout) (r : row) : option nat :=
    ecu_index r (ecu_rows E) 0.

  (* J's rows with their ids, in eval's order: the row at position i is
     kept when i is its id (a row equal to an earlier one is not kept
     again). *)
  Fixpoint ecu_number (all : list row) (l : list row) (i : nat)
      : list (nat * row) :=
    match l with
    | [] => []
    | r :: l' =>
        match ecu_index r all 0 with
        | Some j => if Nat.eqb i j then (i, r) :: ecu_number all l' (S i)
                    else ecu_number all l' (S i)
        | None => ecu_number all l' (S i)
        end
    end.

  Definition ecu_numbered (E : evout) : list (nat * row) :=
    ecu_number (ecu_rows E) (ecu_rows E) 0.

  (* The row of J with id j. *)
  Definition ecu_row_of (E : evout) (j : nat) : run row :=
    ecu_of_option
      (Spec.base_saturate.key_lookup Nat.eq_dec j (ecu_numbered E))
      (ecu_no_row j).

  (* The entry for r in one of eval's per-row lists (foreign keys or
     attributes): the first entry whose row is equal to r. *)
  Fixpoint ecu_entry {X : Type} (r : row) (l : list (row * X)) : option X :=
    match l with
    | [] => None
    | (s, x) :: l' => if ecu_row_eqb r s then Some x else ecu_entry r l'
    end.

  (* ---------------------------------------------------------------- *)
  (* J as co-eval takes it.                                            *)
  (* ---------------------------------------------------------------- *)

  (* J's tables.
       sat_rows  each kept row r with id j: (j, (r's target entity,
                 the generator r)); CQL: EvalInstance gens() are the
                 rows themselves, each its own representative
       sat_fks   each kept row r with id j: eval's foreign keys of r,
                 each target row given by its id
                 (CQL: J.algebra().fk(k, r))
       sat_nfs   each kept row r with id j: (the generator r, j)
     A foreign-key target that is not one of eval's rows, or a row with
     no foreign-key entry, stops the run. *)
  Definition ecu_j_tables (E : evout) : run tablesJ :=
    let num := ecu_numbered E in
    ecu_bind
      (ecu_map (fun p =>
         let j := fst p in
         let r := snd p in
         ecu_bind (ecu_of_option (ecu_entry r (evo_fks E)) (ecu_no_fks r))
           (fun ks =>
         ecu_bind
           (ecu_map (fun kr =>
              ecu_bind (ecu_of_option (ecu_row_id E (snd kr))
                                      (ecu_fk_target r (fst kr) (snd kr)))
                (fun j' => ecr_ok (fst kr, j')))
              ks)
           (fun ks' => ecr_ok (j, ks'))))
         num)
      (fun fks =>
         ecr_ok (mk_sat_tables
                   (map (fun p => (fst p, (er_en (snd p), t_gen (snd p) : tmJ)))
                        num)
                   fks
                   (map (fun p => (t_gen (snd p) : tmJ, fst p)) num))).

  (* A term of I's type algebra as one of J's: I's generator y is J's
     null y, tagged inl.  (CQL: EvalAlgebra's type algebra is I's.) *)
  Definition ecu_lift (y : ttmI) : ttmJ :=
    Spec.eval_coeval_pres.ce_term_map
      (fun e : Empty_set => e) (fun e : Empty_set => e)
      (fun e : Empty_set => e)
      (fun g : ygen => (inl g : talg_gen ygen Att2)) y.

  (* eval's value of the attribute a at the row of J with id x.
     CQL: J.algebra().att(a, x) (EvalAlgebra.att). *)
  Definition ecu_att_value (E : evout) (x : nat) (a : Att2) : run ttmI :=
    ecu_bind (ecu_row_of E x) (fun r =>
    ecu_bind (ecu_of_option (ecu_entry r (evo_atts E)) (ecu_no_atts r))
      (fun vs =>
    ecu_of_option (Spec.base_term_type.assoc_lookup Att2_eq_dec a vs)
                  (ecu_no_att_value r a))).

  (* J's type algebra: I's.
       talg_sks  I's type-algebra generators y, tagged inl, with their
                 types (CQL: J.algebra().talg().sks, I's)
       talg_eqs  I's type-algebra equations, lifted (CQL:
                 J.algebra().talg().allEqs(), I's)
     It has no generator inr (x, a): J's attribute values are eval's
     value terms, read by ecu_att_value. *)
  Definition ecu_j_talg (E : evout) : taJ :=
    let IA := evo_talg E in
    mk_talg
      (map (fun p => (inl (fst p) : talg_gen ygen Att2, snd p)) (talg_sks IA))
      (map (fun e => (ecu_lift (fst e), ecu_lift (snd e))) (talg_eqs IA)).

  (* ---------------------------------------------------------------- *)
  (* K's presentation (CQL CoEvalInstance constructor, lines 78-259).  *)
  (* ---------------------------------------------------------------- *)

  (* Equality on J's labelled nulls (I's type-algebra generators), on
     K's generators and on K's labelled nulls. *)
  Local Abbreviation ygen_eq_dec := (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec).
  Local Abbreviation G_eq_dec :=
    (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  Local Abbreviation K_eq_dec :=
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec ygen_eq_dec
       Att2_eq_dec).

  (* An error of a part of eval_coeval_pres.v, as a stop of
     co-eval (eval_coeval.v cv_pres). *)
  Definition ecu_pres_part {A : Type} (r : A + cerr) : run A :=
    match r with
    | inl a => ecr_ok a
    | inr e => ecr_stop (ecu_coeval (Spec.eval_coeval.cv_pres e))
    end.

  (* For each entity t of J's schema (Q's target) in order and each row
     j of J at t (J's order), f t j; answers joined in that order.  CQL:
     `for (En2 t: J.schema().ens) for (X j: J.algebra().en(t))`
     (as eval_coeval_pres.v ce_per_row). *)
  Definition ecu_k_per_row {B : Type} (Q : qry) (JT : tablesJ)
      (f : En2 -> nat -> run (list B)) : run (list B) :=
    ecu_bind
      (ecu_map (fun t =>
         ecu_bind (ecu_map (fun j => f t j) (sat_en En2_eq_dec JT t))
           (fun ls => ecr_ok (List.concat ls)))
         (sch_ens (q_dst Q)))
      (fun ls => ecr_ok (List.concat ls)).

  (* The attribute att of t, at row j of J:
       eval's value of att at j (I's nulls y as K's nulls inr (inl y))
         = Q's return term for att, copied to (_, j, t);
     left out when the two sides are the same term.
     The return term is looked up before J's value, as in CQL.
     CQL lines 228-255:
       rhs = Q.atts.get(att).l.mapGenSk(x -> new Triple<>(x, j, t),
               x -> Chc.inLeft(new Triple<>(x, j, t)));
       lhs = J.algebra().att(att, j).map(..., Chc::inRight);
       if (!isRefl(a)) col.eqs().add(a);
     J.algebra().att is EvalAlgebra.att, eval's value term. This is
     eval_coeval_pres.v ce_att_eqs with that term in place of a
     generator of J's type algebra. *)
  Definition ecu_k_att_eqs (E : evout) (Q : qry) (t : En2) (j : nat)
      (att : Att2) : run (list eqK) :=
    match q_att_of Att2_eq_dec Q att with
    | None => ecr_stop (ecu_coeval (Spec.eval_coeval.cv_pres
                                      (Spec.eval_coeval_pres.ce_no_return att)))
    | Some r =>
        ecu_bind (ecu_att_value E j att) (fun v =>
          ecr_ok (Spec.eval_coeval_pres.ce_eq_if V Ty Sym Fk1 Att1 En2 Att2
                    ygen Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                    Att1_eq_dec En2_eq_dec Att2_eq_dec ygen_eq_dec Obj_eq_dec
                    (Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2
                       ygen Obj (ecu_lift v))
                    (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En2 Att2
                       ygen Obj j t r)))
    end.

  (* The equations at row j of t, in CQL's order (eval_coeval_pres.v
     ce_row_eqs): the block's WHERE equations; each foreign key leaving
     t, in the order of Q's target (ce_fk_eqs on J's tables);
     each attribute leaving t, in the order of Q's target
     (ecu_k_att_eqs). CQL lines 117-255. *)
  Definition ecu_k_row_eqs (E : evout) (JT : tablesJ) (Q : qry) (t : En2)
      (j : nat) : run (list eqK) :=
    ecu_bind (ecu_pres_part (Spec.eval_coeval_pres.ce_block V Ty Sym En1 Fk1
                               Att1 En2 Fk2 Att2 Obj En2_eq_dec Q t)) (fun b =>
    ecu_bind
      (ecu_map (fun p =>
         ecu_pres_part (Spec.eval_coeval_pres.ce_fk_eqs V Ty Sym En1 Fk1 Att1
                          En2 Fk2 Att2 row ygen Obj V_eq_dec Ty_eq_dec
                          Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                          Fk2_eq_dec Att2_eq_dec ygen_eq_dec Obj_eq_dec
                          JT Q t j (fst p) (snd p)))
         (fks_from En2_eq_dec Fk2_eq_dec (q_dst Q) t)) (fun fes =>
    ecu_bind
      (ecu_map (fun p => ecu_k_att_eqs E Q t j (fst p))
         (atts_from En2_eq_dec Att2_eq_dec (q_dst Q) t)) (fun aes =>
    ecr_ok (Spec.eval_coeval_pres.ce_where_eqs V Ty Sym En1 Fk1 Att1 En2
              Att2 ygen Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Att2_eq_dec ygen_eq_dec Obj_eq_dec b t j
            ++ List.concat fes ++ List.concat aes)))).

  (* K's presentation over Q's source, in the steps and order of
     eval_coeval_pres.v coeval_pres (J's schema being Q's target):
       1. generators (v, j, t), row by row (ce_row_gens);
       2. labelled nulls: J's type-algebra generators inr y (ce_talg_sks), then the copies inl (v, j, t), row by row
          (ce_row_sks);
       3. equations: J's type-algebra equations (ce_talg_eqs),
          then row by row the WHERE, foreign-key and attribute
          equations (ecu_k_row_eqs).
     The first failure is reported. *)
  Definition ecu_k_pres (E : evout) (JT : tablesJ) (JA : taJ) (Q : qry)
      : run presK :=
    ecu_bind (ecu_pres_part
      (Spec.eval_coeval_pres.ce_per_row V Ty Sym Fk1 Att1 En2 Fk2 Att2 row
         ygen Obj En2_eq_dec (q_dst Q) JT
         (Spec.eval_coeval_pres.ce_row_gens V Ty Sym En1 Fk1 Att1 En2 Fk2
            Att2 Obj En2_eq_dec Q))) (fun gs =>
    ecu_bind (ecu_pres_part
      (Spec.eval_coeval_pres.ce_per_row V Ty Sym Fk1 Att1 En2 Fk2 Att2 row
         ygen Obj En2_eq_dec (q_dst Q) JT
         (Spec.eval_coeval_pres.ce_row_sks V Ty Sym En1 Fk1 Att1 En2 Fk2
            Att2 ygen Obj En2_eq_dec Q))) (fun ss =>
    ecu_bind (ecu_k_per_row Q JT (ecu_k_row_eqs E JT Q)) (fun es =>
    ecr_ok (Build_inst_pres (q_src Q) gs
              (Spec.eval_coeval_pres.ce_talg_sks V Ty Sym En2 Att2 ygen Obj JA
               ++ ss)
              (Spec.eval_coeval_pres.ce_talg_eqs V Ty Sym Fk1 Att1 En2 Att2
                 ygen Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec En2_eq_dec Att2_eq_dec ygen_eq_dec Obj_eq_dec JA
               ++ es))))).

  (* ---------------------------------------------------------------- *)
  (* The images.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* The cell for v of the row of J with id j.  CQL:
     gen.second.get(gen.first) (Row.get). *)
  Definition ecu_cell (E : evout) (v : V) (j : nat)
      : run (eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj) :=
    ecu_bind (ecu_row_of E j) (fun r =>
      ecu_of_option (Spec.base_term_type.assoc_lookup V_eq_dec v (er_cells r))
                    (ecu_no_cell v r)).

  (* I.reprT of a term of I's type algebra (eval_inst.v ev_reprT). *)
  Definition ecu_reprT_of (IT : tablesI) (s : K) (y : ttmI) : run tmI :=
    match ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj IT y with
    | ev_ok t => ecr_ok t
    | ev_stop w => ecr_stop (ecu_reprT s w)
    end.

  (* The image of the generator g = (v, j, t) of K (p = (g, its entity
     in S), an entry of K's presentation's generators): the row x of I
     in j's cell for v gives I's representative of x; a term in the cell
     is refused.
     CQL: gens = (gen, t) -> { x = gen.second.get(gen.first);
       if (x.left) return I.algebra().repr(t, x.l);
       throw new RuntimeException("Not supported - please report"); }
     The entity t is not read by sat_repr, nor here. *)
  Definition ecu_gen_img (IT : tablesI) (E : evout) (p : G * En1)
      : run (G * tmI) :=
    let g := fst p in
    match g with
    | (v, j, _) =>
        ecu_bind (ecu_cell E v j) (fun c =>
          match c with
          | inl x =>
              ecu_bind (ecu_of_option (sat_repr IT x) (ecu_no_repr g x))
                (fun t => ecr_ok (g, t))
          | inr _ => ecr_stop (ecu_gen_cell_term g)
          end)
    end.

  (* The image of the labelled null s of K (p = (s, its type), an entry
     of K's presentation's labelled nulls):
       inr (inl y)       y one of I's type-algebra generators: I.reprT(y)
                         (CQL: if (!y.left) return I.reprT(Term.Sk(y.r)))
       inr (inr (x, a))  refused (ecu_sk_att): J's type algebra is I's
                         and has no generator x.a, so K has no such null
       inl (v, j, t)     the term in j's cell for v; a row of I in the
                         cell is refused (CQL: z = y.l.second.get(
                         y.l.first); if (!z.left) return z.r; return
                         Util.anomaly())
     The type is not read. *)
  Definition ecu_sk_img (IT : tablesI) (E : evout) (p : K * Ty)
      : run (K * tmI) :=
    let s := fst p in
    match s with
    | inr (inl y) =>
        ecu_bind (ecu_reprT_of IT s (t_sk y)) (fun t => ecr_ok (s, t))
    | inr (inr _) => ecr_stop (ecu_sk_att s)
    | inl g =>
        match g with
        | (v, j, _) =>
            ecu_bind (ecu_cell E v j) (fun c =>
              match c with
              | inr z => ecr_ok (s, z)
              | inl _ => ecr_stop (ecu_sk_cell_row g)
              end)
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The counit.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* co-eval on J, after K's presentation P: the steps of
     eval_coeval.v coeval_tables after its presentation, in its order
     and with its stops (CQL CoEvalInstance lines 260-321):
       the collage of P, P's equations in the order `order`
       (coeval_collage); the divergence pre-check and entity-side
       saturation over Q's source (saturate_guarded); the type algebra
       (talg_of); its simplification with `reduction` rounds
       (talg_simplify); the require_consistency check behind CQL's size
       guard (consistency_check_sized, on coeval_size). *)
  Definition ecu_k_tables (o : diverge_opts) (d : decK) (fuel : nat)
      (order : list nat) (reduction : Z) (require fast : bool)
      (Q : qry) (P : presK) : run cvout :=
    match Spec.eval_coeval.coeval_collage order P with
    | None => ecr_stop (ecu_coeval (Spec.eval_coeval.cv_bad_order order))
    | Some C =>
        let S := q_src Q in
        match saturate_guarded En1_eq_dec Fk1_eq_dec G_eq_dec o d fuel S C with
        | gr_may_diverge fk => ecr_stop (ecu_coeval (Spec.eval_coeval.cv_diverge fk))
        | gr_run (run_stop w) => ecr_stop (ecu_coeval (Spec.eval_coeval.cv_sat w))
        | gr_run (run_ok T) =>
            match talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
                    Att1_eq_dec G_eq_dec K_eq_dec Obj_eq_dec S C T with
            | ta_stop w => ecr_stop (ecu_coeval (Spec.eval_coeval.cv_talg w))
            | ta_ok A =>
                match Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec
                        Sym_eq_dec Att1_eq_dec K_eq_dec Obj_eq_dec A reduction with
                | Spec.base_talg_simplify.ts_fail w =>
                    ecr_stop (ecu_coeval (Spec.eval_coeval.cv_simp w))
                | Spec.base_talg_simplify.ts_ok R =>
                    match Spec.base_consistency.consistency_check_sized
                            V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
                            K_eq_dec Obj_eq_dec
                            (Spec.eval_coeval.coeval_size En1_eq_dec S T)
                            require fast (sch_ts S)
                            (Spec.base_talg_simplify.ts_talg R) with
                    | Spec.base_consistency.cons_refused A' =>
                        ecr_stop (ecu_coeval (Spec.eval_coeval.cv_inconsistent A'))
                    | Spec.base_consistency.cons_accepted =>
                        ecr_ok (Spec.eval_coeval.mk_coeval_tables_out P C T A R)
                    end
                end
            end
        end
    end.

  (* co-eval on J.  CQL builds K = new CoEvalInstance<>(Q, J, options)
     directly, so no schema expression is compared (that test belongs
     to InstExpCoEval.type, which the counit does not run). The
     constructor's test `Q.dst.equals(J.schema())` is run, J.schema()
     being Q.dst (CQL: EvalInstance.schema() returns Q.dst), with
     Schema.equals (base_map_comp.v sch_equalsb), as eval_coeval_check.v
     runs it. Then K's presentation, then ecu_k_tables. *)
  Definition ecu_run_coeval (o : diverge_opts) (d : decK) (fuel : nat)
      (order : list nat) (reduction : Z) (require fast : bool)
      (Q : qry) (E : evout) (JT : tablesJ) (JA : taJ) : run cvout :=
    if Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec (q_dst Q) (q_dst Q)
    then
      ecu_bind (ecu_k_pres E JT JA Q)
        (ecu_k_tables o d fuel order reduction require fast Q)
    else
      ecr_stop (ecu_coeval (Spec.eval_coeval.cv_eval_refused (q_dst Q) (q_dst Q))).

  (* The counit  coeval_Q(eval_Q(I)) -> I.
       o, d, fuel, order, reduction, require, fast
             co-eval's options, entity-side decider over S, step limit
             and equation order, as eval_coeval.v coeval_tables takes
             them (CQL:
             new CqlOptions(options, env.defaults), passed to
             new CoEvalInstance<>(Q, J, options));
       Q     the query S -> T;
       IP    I's presentation, the target of the transform;
       IT    I's saturated tables, IA its type algebra, iq its decider
             (CQL: I.algebra(), I.dp()); the caller passes those
             computed from IP.
     Order, as CQL's constructor: J = eval_Q(I); J as tables and type
     algebra; K = coeval_Q(J); then the image of every generator of K
     in its presentation's order; then the image of every labelled null
     of K in its presentation's order. The first step that stops is
     reported. *)
  Definition eval_counit (o : diverge_opts) (d : decK) (fuel : nat)
      (order : list nat) (reduction : Z) (require fast : bool)
      (Q : qry) (IP : presI) (IT : tablesI) (IA : taI) (iq : qfnI) : run out :=
    match eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
            V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
            Att2_eq_dec Gen_eq_dec Sk_eq_dec Q IT IA iq with
    | ev_stop w => ecr_stop (ecu_eval w)
    | ev_ok E =>
    ecu_bind (ecu_j_tables E) (fun JT =>
    let JA := ecu_j_talg E in
    ecu_bind (ecu_run_coeval o d fuel order reduction require fast Q E JT JA)
      (fun KO =>
    let P := Spec.eval_coeval.cv_out_pres KO in
    ecu_bind (ecu_map (ecu_gen_img IT E) (inst_gens P)) (fun gs =>
    ecu_bind (ecu_map (ecu_sk_img IT E) (inst_sks P)) (fun ss =>
    ecr_ok (mk_eval_counit_out E JT JA KO (Build_transform P IP gs ss))))))
    end.

End EvalCounit.

Arguments ecu_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B} _ _.
Arguments ecu_of_option {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} _ _.
Arguments ecu_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B} _ _.
Arguments ecu_numbered V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec E : assert.
Arguments ecu_j_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec E : assert.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/eval_counit.v). Statements only.           *)
(* ------------------------------------------------------------------ *)

(* A finished answer is built from the finished steps and has the right
   ends: its eval_Q(I) is eval_inst's answer on IT, IA, iq; J's tables
   and type algebra are those read from it; K's presentation is
   ecu_k_pres on them, and K is ecu_run_coeval's answer on them with the
   same options, decider and step limit; the transform runs from K's
   presentation to IP; its generator keys are,
   in order, the generators of K's presentation, and its null keys are,
   in order, the labelled nulls of K's presentation. *)
Definition eval_counit_ends : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2
                   (Spec.base_talg.talg_gen Sk Att1) Att2) Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2
                      (Spec.base_talg.talg_gen Sk Att1) Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IA : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (iq : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : eval_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    eval_counit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      o d fuel order reduction require fast Q IP IT IA iq = ecr_ok out ->
    let P := Spec.eval_coeval.cv_out_pres (eco_coeval out) in
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q IT IA iq
      = Spec.eval_inst.ev_ok (eco_eval out) /\
    ecu_j_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec (eco_eval out) = ecr_ok (eco_jt out) /\
    eco_ja out = ecu_j_talg V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                   (eco_eval out) /\
    ecu_k_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (eco_eval out) (eco_jt out) (eco_ja out) Q = ecr_ok P /\
    ecu_run_coeval V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      o d fuel order reduction require fast Q
      (eco_eval out) (eco_jt out) (eco_ja out) = ecr_ok (eco_coeval out) /\
    Spec.base_transform.tf_src (eco_trans out) = P /\
    Spec.base_transform.tf_dst (eco_trans out) = IP /\
    map fst (Spec.base_transform.tf_gens (eco_trans out))
      = map fst (Spec.base_instance.inst_gens P) /\
    map fst (Spec.base_transform.tf_sks (eco_trans out))
      = map fst (Spec.base_instance.inst_sks P).

(* CQL's gens: in a finished answer, every generator g = (v, j, t) of K
   names a row r of J (id j) whose cell for v is a row x of I (never a
   term: CQL's "Not supported" case does not occur in a finished
   answer), x has a representative in I's tables, and that
   representative is the image of g. *)
Definition eval_counit_gen_img : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2
                   (Spec.base_talg.talg_gen Sk Att1) Att2) Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2
                      (Spec.base_talg.talg_gen Sk Att1) Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IA : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (iq : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : eval_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (v : V) (j : nat) (t : En2) (e : En1),
    eval_counit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      o d fuel order reduction require fast Q IP IT IA iq = ecr_ok out ->
    In ((v, j, t), e) (Spec.base_instance.inst_gens
                         (Spec.eval_coeval.cv_out_pres (eco_coeval out))) ->
    exists r x u,
      Spec.base_saturate.key_lookup Nat.eq_dec j
        (ecu_numbered V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
           Gen_eq_dec Sk_eq_dec Obj_eq_dec (eco_eval out)) = Some r /\
      Spec.base_term_type.assoc_lookup V_eq_dec v (Spec.eval_inst.er_cells r)
        = Some (inl x) /\
      Spec.base_saturate.sat_repr IT x = Some u /\
      Spec.base_transform.tf_gen_img
        (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
        (eco_trans out) (v, j, t) = Some u.

(* CQL's sks, first case: in a finished answer, every labelled null
   inr y of K with y one of I's type-algebra generators has as image
   I.reprT(y) (eval_inst.v ev_reprT), and that term exists. *)
Definition eval_counit_sk_img : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2
                   (Spec.base_talg.talg_gen Sk Att1) Att2) Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2
                      (Spec.base_talg.talg_gen Sk Att1) Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IA : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (iq : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : eval_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (y : Spec.base_talg.talg_gen Sk Att1) (ty : Ty),
    eval_counit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      o d fuel order reduction require fast Q IP IT IA iq = ecr_ok out ->
    In (inr (inl y), ty)
       (Spec.base_instance.inst_sks
          (Spec.eval_coeval.cv_out_pres (eco_coeval out))) ->
    exists u,
      Spec.eval_inst.ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj IT
        (Spec.base_term.t_sk y) = Spec.eval_inst.ev_ok u /\
      Spec.base_transform.tf_sk_img
        (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
           (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Att2_eq_dec)
        (eco_trans out) (inr (inl y)) = Some u.

(* CQL's K has no labelled null x.a of J: J's type algebra is I's
   (EvalAlgebra.talg0), and J's attribute values enter K's equations as
   eval's value terms. In a finished answer, no labelled null of K's
   presentation is of the form inr (inr (x, a)), and so the transform
   has no image for one. *)
Definition eval_counit_no_att_null : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2
                   (Spec.base_talg.talg_gen Sk Att1) Att2) Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2
                      (Spec.base_talg.talg_gen Sk Att1) Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IA : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (iq : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : eval_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (x : nat) (a : Att2) (ty : Ty),
    eval_counit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      o d fuel order reduction require fast Q IP IT IA iq = ecr_ok out ->
    ~ In (inr (inr (x, a)), ty)
        (Spec.base_instance.inst_sks
           (Spec.eval_coeval.cv_out_pres (eco_coeval out))).
