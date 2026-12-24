(* Piece eval-coeval-sat-presents: co-eval's tables present co-eval's
   presentation.
   coeval_tables (eval_coeval.v) saturates, over Q's source schema, the
   bare collage CQL's CoEvalInstance builds (coeval_collage: sigma_collage
   of the presentation P with its equations taken in the order `order`;
   only generators, labelled nulls and equations, each with the empty
   context). base_saturate_correct.v says what it means for tables to
   present an instance presentation (sat_presents), relative to the
   whole collage of the presentation (inst_collage: typeside, schema and
   instance equations). This piece states that the two meet: when
   coeval_tables finishes with the answer out, and the decider over Q's
   source answers rightly whenever it is built, the entity-side tables
   of out present out's presentation P (cv_out_pres out), in its written
   equation order.
   No hypothesis relating Q's source and the schema of P, none on the
   equation order, none on Q or J.
   Not here: the type side (cv_out_talg, cv_out_simp), the checks before
   saturation, the consistency check.
   Sources: specs eval_coeval.v,
   sigma_tables.v, base_collage.v, base_talg_simplify.v, base_saturate.v,
   base_diverge_guard.v, base_saturate_correct.v, base_decide_sound.v,
   sigma_sat_presents.v; CQL CoEvalInstance, InitialAlgebra; paper
   10-impl.tex "Saturation and Query Evaluation".*)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_decide Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_decide_sound
  Spec.base_diverge_guard Spec.base_saturate_correct Spec.eval_coeval.
From CqlCoq Require Spec.base_schema Spec.rel_query Spec.eval_coeval_pres
  Spec.sigma_check.

(* ------------------------------------------------------------------ *)
(* Proofs in Proofs/eval_coeval_sat_presents.v. Statement              *)
(* only.                                                               *)
(* ------------------------------------------------------------------ *)

(* When co-eval of J along Q, as tables, finishes with the answer out,
   and the decider d over Q's source answers rightly whenever it is
   built (whatever the step limit and the collage), then the
   entity-side tables of out present out's presentation: sat_presents
   of base_saturate_correct.v, that is, relative to the theory of the
   whole collage inst_collage (cv_out_pres out), although coeval_tables
   saturated the bare collage coeval_collage order (cv_out_pres out). *)
Definition eval_coeval_sat_presents : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    (* the decider over Q's source answers rightly whenever it is built *)
    (forall (fuel' : nat)
            (Zc : Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
            (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj),
        d fuel' Zc = Spec.base_decide.built_ok q ->
        Spec.base_decide_sound.answers_right
          V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
          GD KD Obj_eq_dec En1_eq_dec
          (Spec.base_saturate_correct.col_theory Zc) q) ->
    (* coeval_tables finished with out *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast XJ XQ JS JT JA Q
      = Spec.eval_coeval.cv_ok out ->
    (* the tables present the presentation *)
    Spec.base_saturate_correct.sat_presents
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD
      Obj_eq_dec En1_eq_dec
      (Spec.eval_coeval.cv_out_pres out) (Spec.eval_coeval.cv_out_tables out).
