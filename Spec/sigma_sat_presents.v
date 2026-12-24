(* Piece sigma-sat-presents: the Sigma tables present the Sigma
   presentation.
   sigma_tables (sigma_tables.v) saturates, over M's target, the bare
   collage CQL's SigmaInstance builds (sigma_collage: only the
   generators, labelled nulls and translated equations of the
   presentation J = sigma_pres M I). base_saturate_correct.v says what
   it means for tables to present an instance presentation
   (sat_presents), relative to the whole collage of the presentation
   (inst_collage: typeside, schema and instance equations). This piece
   states that the two meet: when sigma_tables finishes, and the target
   decider answers rightly whenever it is built, the entity-side tables
   it hands back are the entity side of the instance J presents.
   No hypothesis on I or M: neither saturate_correct nor anything this
   statement reads asks for one.
   Not here: the type side and the type algebra (sgt_out_talg), facts
   about translation along M, the pointwise formula for Sigma, the check
   that I is over M's source.
   Sources: SPEC sigma_tables.v,
   sigma_pres.v, base_saturate.v, base_diverge_guard.v, base_collage.v,
   base_saturate_correct.v, base_decide_sound.v; paper 10-impl.tex
   "Saturation and Query Evaluation", 7-migration.tex Remark
   `SigmaIpresent`; CQL SigmaInstance, InitialAlgebra.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_decide_sound Spec.base_diverge_guard
  Spec.base_saturate_correct Spec.sigma_tables.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sigma_sat_presents.v). Statement only.     *)
(* ------------------------------------------------------------------ *)

(* When Sigma along M of I, as tables, finishes with the answer o, and
   the decider d over M's target answers rightly whenever it is built
   (whatever the step limit and the collage), then the entity-side
   tables of o present o's presentation of Sigma_M(I): sat_presents of
   base_saturate_correct.v, that is, relative to the theory of the
   whole collage inst_collage (sgt_out_pres o), although sigma_tables
   saturated the bare collage sigma_collage (sgt_out_pres o). *)
Definition sigma_sat_presents : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    (* the target decider answers rightly whenever it is built *)
    (forall (fuel' : nat)
            (Z : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
            (q : Spec.base_decide.question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj),
        d fuel' Z = Spec.base_decide.built_ok q ->
        Spec.base_decide_sound.answers_right
          V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
          Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
          (Spec.base_saturate_correct.col_theory Z) q) ->
    (* sigma_tables finished with o *)
    Spec.sigma_tables.sigma_tables
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I = Spec.sigma_tables.sgt_ok o ->
    (* the tables present the presentation *)
    Spec.base_saturate_correct.sat_presents
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.sigma_tables.sgt_out_pres o) (Spec.sigma_tables.sgt_out_tables o).
