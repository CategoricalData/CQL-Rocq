(* Piece rel-delta-query-check: `delta F Q` on queries refuses a mapping
   whose target is not the query's source.
   CQL: QueryExpDeltaMigrate.type (lines 90-99), run by CqlTyping before
   anything is evaluated:
     var q = Q.type(G);
     var f = F.type(G);
     if (!f.second.equals(q.first)) throw
       "Target of mapping:\n\n" + f.second
       + "\n\nnot equal to source of query:\n\n" + q.first;
     return new Pair<>(f.first, q.second);
   f is F's type, the pair (source schema expression, target schema
   expression); q is Q's type, the same kind of pair. The two schema
   expressions are compared with plain SchExp.equals, NOT with
   CqlTyping.eq: they are not resolved first. So a schema name
   (SchExpVar) equals only the same name (var.equals(other.var)), a name
   never equals a literal or any other form (getClass() !=
   obj.getClass()), and two literals are compared as written
   (SchExpRaw.equals). This is the Spec.eval_trans_check.sch_wx,
   sch_wx_same, sch_wx_sameb.
   rdqc_type is the type check alone: it refuses with (F's target, Q's
   source), the two things the message prints, in that order, or gives
   the type of `delta F Q`, (F's source expression, Q's target
   expression).
   rel_delta_query_check runs the type check and, when it passes, the
   Spec.rel_delta_query.rel_delta_query on F and Q, unchanged.
   Nothing here ties the expression pairs tF, tQ to the values F, Q:
   the caller must take them from the same program (tF the pair CQL's
   typing gives F, tQ the pair it gives Q).
   Nothing loops: the comparison walks finite lists.
   Not here: typing of F and Q themselves (Q.type, F.type, and the
   errors they throw); the evaluation-time schema test of DeltaInstance
   (delta-inst-check); resolving names; printing; everything
   rel_delta_query does or leaves out.*)

From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide
  Spec.base_collage Spec.rel_query Spec.rel_delta_query
  Spec.eval_trans_check.

(* ------------------------------------------------------------------ *)
(* The result of the type check.                                        *)
(*   rdqc_typed s t      passed; `delta F Q` has type (s, t), s F's    *)
(*                       source expression, t Q's target expression    *)
(*                       (CQL: new Pair<>(f.first, q.second))          *)
(*   rdqc_mismatch a b   refused; a F's target expression, b Q's       *)
(*                       source expression (CQL: the RuntimeException, *)
(*                       which prints f.second, then q.first)          *)
(* ------------------------------------------------------------------ *)
Inductive rdqc_type_result (SWX : Type) : Type :=
| rdqc_typed (s t : SWX)
| rdqc_mismatch (tgt src : SWX).

Arguments rdqc_typed {SWX} s t.
Arguments rdqc_mismatch {SWX} tgt src.

(* What `delta F Q` answers, the type check included.
     rdqc_refused tgt src   the type check refused (as rdqc_mismatch)
     rdqc_ran a             the type check passed; a is the rel_delta_query's answer on F and Q (a
                            result query, or its own stop value). *)
Inductive rel_delta_query_check_answer
    (TE IM OK OV NM RT OX : Type)
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type) : Type :=
| rdqc_refused
    (tgt src : Spec.eval_trans_check.sch_wx TE IM OK OV NM RT OX)
| rdqc_ran
    (a : Spec.rel_delta_query.rdq_run
           V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
           (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)).

Arguments rdqc_refused {TE IM OK OV NM RT OX
  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} tgt src.
Arguments rdqc_ran {TE IM OK OV NM RT OX
  V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} a.

(* ------------------------------------------------------------------ *)
(* The type check, then rel_delta_query.                                *)
(* ------------------------------------------------------------------ *)

Section RelDeltaQueryCheck.

  (* The types of Spec.eval_trans_check.sch_wx: typeside expressions,
     imported schema expressions, option names, option values, names,
     raw terms, and schema expressions of every other form. *)
  Variables TE IM OK OV NM RT OX : Type.

  (* As in rel_delta_query.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1
     those of S (F's source); En2, Fk2, Att2 those of S' (F's target
     and Q's source); En3, Fk3, Att3 those of T (Q's target). *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type.

  (* CQL compares each with equals. *)
  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.

  (* The deciders rel_delta_query takes, in its order. *)
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y}.
  Variable Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  (* The rest of rel_delta_query's arguments before F and Q: the
     decider and step limit of every frozen block, the names of the
     numbered variables, and the name of a type block's labelled null. *)
  Variable d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 V V Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 V V Obj).
  Variable fuel : nat.
  Variable vname : nat -> V.
  Variable y : V.

  Local Abbreviation SWX := (Spec.eval_trans_check.sch_wx TE IM OK OV NM RT OX).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation qry :=
    (Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj).
  Local Abbreviation ANS :=
    (rel_delta_query_check_answer TE IM OK OV NM RT OX
       V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj).

  (* QueryExpDeltaMigrate.type.
       tF  F's type: (source expression, target expression), not
           resolved (CQL: f = F.type(G));
       tQ  Q's type: (source expression, target expression), not
           resolved (CQL: q = Q.type(G)).
     Receiver snd tF (f.second), argument fst tQ (q.first). *)
  Definition rdqc_type (tF tQ : SWX * SWX) : rdqc_type_result SWX :=
    if Spec.eval_trans_check.sch_wx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
         OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec (snd tF) (fst tQ)
    then rdqc_typed (fst tF) (snd tQ)
    else rdqc_mismatch (snd tF) (fst tQ).

  (* `delta F Q`: the type check, then the rel_delta_query on the
     same F and Q. CQL: typing (CqlTyping) runs before evaluation
     (QueryExpDeltaMigrate.eval0). *)
  Definition rel_delta_query_check (tF tQ : SWX * SWX) (F : mp) (Q : qry)
      : ANS :=
    match rdqc_type tF tQ with
    | rdqc_mismatch a b => rdqc_refused a b
    | rdqc_typed _ _ =>
        rdqc_ran
          (Spec.rel_delta_query.rel_delta_query
             V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec
             Obj_eq_dec d fuel vname y F Q)
    end.

End RelDeltaQueryCheck.

Arguments rdqc_type {TE IM OK OV NM RT OX}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  tF tQ.

(* ------------------------------------------------------------------ *)
(* Statements (to be proved in Proofs/rel_delta_query_check.v).    *)
(* ------------------------------------------------------------------ *)

(* The type check refuses exactly when F's target expression and Q's
   source expression, not resolved, differ (sch_wx_same), with those
   two; otherwise the type is (F's source, Q's target). *)
Definition rdqc_type_spec : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (tF tQ : Spec.eval_trans_check.sch_wx TE IM OK OV NM RT OX
                  * Spec.eval_trans_check.sch_wx TE IM OK OV NM RT OX),
    let r := rdqc_type TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
               RT_eq_dec OX_eq_dec tF tQ in
    (~ Spec.eval_trans_check.sch_wx_same (snd tF) (fst tQ)
     -> r = rdqc_mismatch (snd tF) (fst tQ))
    /\ (Spec.eval_trans_check.sch_wx_same (snd tF) (fst tQ)
        -> r = rdqc_typed (fst tF) (snd tQ)).

(* rel_delta_query_check refuses, with F's target and Q's source
   expressions, exactly when they differ; when they are the same its
   answer is the rel_delta_query on the same F and Q, unchanged. *)
Definition rel_delta_query_check_spec : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type)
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
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 V V Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (fuel : nat) (vname : nat -> V) (y : V)
         (tF tQ : Spec.eval_trans_check.sch_wx TE IM OK OV NM RT OX
                  * Spec.eval_trans_check.sch_wx TE IM OK OV NM RT OX)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj),
    let w := rel_delta_query_check TE IM OK OV NM RT OX
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
               TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
               OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Att3_eq_dec Obj_eq_dec d fuel vname y tF tQ F Q in
    (~ Spec.eval_trans_check.sch_wx_same (snd tF) (fst tQ)
     -> w = rdqc_refused (snd tF) (fst tQ))
    /\ (Spec.eval_trans_check.sch_wx_same (snd tF) (fst tQ)
        -> w = rdqc_ran
                 (Spec.rel_delta_query.rel_delta_query
                    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
                    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
                    Att3_eq_dec Obj_eq_dec d fuel vname y F Q)).

(* Names are not resolved. When F's target expression is a name n:
   the check refuses unless Q's source expression is the same name n
   (in particular a name never passes against a literal or any other
   form, whatever the name is bound to), and it passes when Q's source
   expression is n. *)
Definition rel_delta_query_check_names : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type)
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
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 V V Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (fuel : nat) (vname : nat -> V) (y : V)
         (sF tQt : Spec.eval_trans_check.sch_wx TE IM OK OV NM RT OX)
         (n : NM) (XQ : Spec.eval_trans_check.sch_wx TE IM OK OV NM RT OX)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj),
    let w XQ0 := rel_delta_query_check TE IM OK OV NM RT OX
               V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
               TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
               OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
               Att3_eq_dec Obj_eq_dec d fuel vname y
               (sF, Spec.eval_trans_check.wx_var n) (XQ0, tQt) F Q in
    (XQ <> Spec.eval_trans_check.wx_var n
     -> w XQ = rdqc_refused (Spec.eval_trans_check.wx_var n) XQ)
    /\ w (Spec.eval_trans_check.wx_var n)
       = rdqc_ran
           (Spec.rel_delta_query.rel_delta_query
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec
              Att3_eq_dec Obj_eq_dec d fuel vname y F Q).
