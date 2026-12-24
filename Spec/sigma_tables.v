(* Piece sigma-tables: Sigma as tables.
   Given a mapping M from a source schema S to a target schema T, an
   instance presentation I (meant to be over S), the two divergence
   options, a decider and a step limit, compute Sigma_M(I) as tables, the way CQL's SigmaInstance
   does:
     1. the presentation of Sigma_M(I) over T (sigma_pres of
        sigma_pres.v, the paper's Remark `SigmaIpresent`);
     2. the collage CQL builds from it: only its generators, its
        labelled nulls and its equations (each with the empty context);
        no types, symbols, entities, attributes, foreign keys and no
        schema or typeside equations (CQL: `new CCollage<>()`, then
        gens, sks, eqs);
     3. the divergence pre-check on T and that collage, then, if it does
        not refuse, the entity side saturated over T with that collage
        (saturate_guarded of base_diverge_guard.v, which is
        checkTermination followed by saturate of base_saturate.v; CQL:
        the InitialAlgebra constructor on schema() = F.dst);
     4. the type algebra over T of that collage and those tables
        (talg_of of base_talg.v, CQL: TalgSimplifier on
        col.eqsAsPairs() and col.sks()).
   The answer is all four, or the first step that stopped and why. When
   the pre-check refuses, the answer says so (sgt_diverge); when
   saturation runs out of steps, or its decider refuses or does not
   decide, the answer says so (sgt_sat); no table is made up.
   Not here: the check that I is over M's source (sigma-check), the
   checks of I and of M themselves, the simplification of the type algebra into the
   printed cell values (talg_reduction > 0), the type-side decider
   (dp_ty), the consistency check (require_consistency), the printing of
   rows and nulls, options other than the two divergence options, and
   transforms.
   Sources: paper Prop. `Sigmadef`, Remark
   `SigmaIpresent`, Example `Sigmaexample`, 10-impl.tex "Saturation and
   Query Evaluation"; Lean `sigmaFun`, `remark_7_5`, `fig6_Sigma_H_J`;
   CQL `InstExpSigma.eval0`, `SigmaInstance`, `InitialAlgebra`,
   `LiteralInstance`.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_diverge_guard Spec.sigma_pres.

(* ------------------------------------------------------------------ *)
(* The answer.                                                         *)
(* ------------------------------------------------------------------ *)

(* Why there are no tables.
     sgt_pres e   the presentation of Sigma_M(I) could not be built
                  (sigma_pres.v gave the error e)
     sgt_diverge fk
                  the divergence pre-check refused (CQL throws its
                  "may diverge" message, base_diverge_guard.v); fk is
                  the target foreign key whose edge closed a cycle
     sgt_sat w    entity-side saturation stopped (base_saturate.v):
                  out of steps, decider refused, decider did not
                  decide, a variable where CQL throws, or no row found
     sgt_talg w   the type algebra could not be built (base_talg.v) *)
Inductive sigma_tables_stop (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| sgt_pres (e : sigma_error V Ty Sym En1 Fk1 Att1 Gen Sk Obj)
| sgt_diverge (fk : Fk2)
| sgt_sat (w : sat_stop V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
| sgt_talg (w : talg_stop V Ty En2 Sym Fk2 Att2 Gen Sk Obj).

(* What a finished run hands back.
     sgt_out_pres    the presentation of Sigma_M(I), over M's target
     sgt_out_col     the collage saturation and the type algebra were
                     computed from
     sgt_out_tables  the entity side: rows, representatives, foreign
                     keys (base_saturate.v)
     sgt_out_talg    the type algebra: the generators x.att and the
                     labelled nulls, and its equations (base_talg.v) *)
Record sigma_tables_out (V Ty Sym En2 Fk2 Att2 Gen Sk Obj : Type) : Type :=
  mk_sigma_tables_out {
  sgt_out_pres   : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj;
  sgt_out_col    : collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj;
  sgt_out_tables : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj;
  sgt_out_talg   : talg V Ty Sym Sk Att2 Obj
}.

Inductive sigma_tables_result (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| sgt_ok (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
| sgt_stop (why : sigma_tables_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Arguments sgt_pres {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} e.
Arguments sgt_diverge {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} fk.
Arguments sgt_sat {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
Arguments sgt_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
Arguments mk_sigma_tables_out {V Ty Sym En2 Fk2 Att2 Gen Sk Obj} _ _ _ _.
Arguments sgt_out_pres {V Ty Sym En2 Fk2 Att2 Gen Sk Obj} _.
Arguments sgt_out_col {V Ty Sym En2 Fk2 Att2 Gen Sk Obj} _.
Arguments sgt_out_tables {V Ty Sym En2 Fk2 Att2 Gen Sk Obj} _.
Arguments sgt_out_talg {V Ty Sym En2 Fk2 Att2 Gen Sk Obj} _.
Arguments sgt_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} o.
Arguments sgt_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} why.

(* ------------------------------------------------------------------ *)
(* The collage of SigmaInstance.                                       *)
(* ------------------------------------------------------------------ *)

(* CQL (SigmaInstance constructor): `col = new CCollage<>()`, then
   col.sks().put(k, v) for each labelled null of I, col.gens().put(gen,
   F.ens.get(...)) for each generator, and col.eqs().add(new Eq<>(null,
   aa, bb)) for each translated equation. Here J is the presentation
   sigma_pres made, whose generators, nulls and equations are exactly
   those. Everything else in the collage is empty. *)
Definition sigma_collage {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (J : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : collage V Ty En Sym Fk Att Gen Sk Obj :=
  Build_collage (Build_base_sig [] []) [] [] []
                (inst_gens J) (inst_sks J)
                (map inst_eq_to_col (inst_eqs J)).

(* ------------------------------------------------------------------ *)
(* Sigma as tables.                                                    *)
(* ------------------------------------------------------------------ *)

Section SigmaTables.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  (* For sigma_pres (the source side). *)
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  (* For saturate and talg_of (the target side). *)
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation pres1 := (inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation col2 := (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation dec2 := (decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj col2).
  Local Abbreviation res :=
    (sigma_tables_result V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  (* Sigma along M of I, as tables. o holds the two options
     diverge_warn and diverge_limit in force for the sigma expression
     (CQL: new CqlOptions(options, env.defaults); diverge_opts_default
     when nothing sets them); d is the entity-side decider over the
     target (CQL: CqlProver.createInstance); fuel is the one step limit passed to saturation (CQL:
     the `timeout` option).
     Order: the presentation, then the pre-check, then saturation, then
     the type algebra; the first that stops is reported. *)
  Definition sigma_tables (o : diverge_opts) (d : dec2) (fuel : nat)
      (M : mp) (I : pres1) : res :=
    match sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I with
    | sp_err e => sgt_stop (sgt_pres e)
    | sp_ok J =>
        let C := sigma_collage J in
        match saturate_guarded En2_eq_dec Fk2_eq_dec Gen_eq_dec o d fuel
                               (inst_sch J) C with
        | gr_may_diverge fk => sgt_stop (sgt_diverge fk)
        | gr_run (run_stop w) => sgt_stop (sgt_sat w)
        | gr_run (run_ok T) =>
            match talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                          Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                          Obj_eq_dec (inst_sch J) C T with
            | ta_stop w => sgt_stop (sgt_talg w)
            | ta_ok A => sgt_ok (mk_sigma_tables_out J C T A)
            end
        end
    end.

End SigmaTables.

Arguments sigma_tables {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  o d fuel M I.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sigma_tables.v). Statements only.          *)
(* ------------------------------------------------------------------ *)

(* What a finished answer is, exactly: the presentation sigma_pres
   gives, CQL's collage of it, on which the divergence pre-check over
   M's target does not refuse, the tables saturation of that collage
   over M's target gives, and the type algebra of those. *)
Definition sigma_tables_ok_iff : Prop :=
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
         (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I = sgt_ok o
    <->
    (sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
       = sp_ok (sgt_out_pres o) /\
     sgt_out_col o = sigma_collage (sgt_out_pres o) /\
     diverge_guard En2_eq_dec Fk2_eq_dec Gen_eq_dec dv
       (map_dst M) (sgt_out_col o) = run_ok dv_ok /\
     saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel
       (map_dst M) (sgt_out_col o) = run_ok (sgt_out_tables o) /\
     talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
       Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
       (map_dst M) (sgt_out_col o) (sgt_out_tables o)
       = ta_ok (sgt_out_talg o)).

(* Stops honestly, exactly where saturation does: the answer is "stopped
   in saturation, for the reason w" exactly when the presentation was
   built and the guarded saturation of its collage over M's target
   (pre-check, then saturation) stops for w. In particular, when
   saturation runs out of steps (w = ss_out_of_steps) the answer says so
   and gives no tables. *)
Definition sigma_tables_sat_stop_iff : Prop :=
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
         (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (w : sat_stop V Ty En2 Sym Fk2 Att2 Gen Sk Obj),
    sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I = sgt_stop (sgt_sat w)
    <->
    exists J,
      sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I = sp_ok J /\
      saturate_guarded En2_eq_dec Fk2_eq_dec Gen_eq_dec dv d fuel
        (map_dst M) (sigma_collage J) = gr_run (run_stop w).

(* An error in building the presentation is passed on unchanged, and
   then nothing is saturated. *)
Definition sigma_tables_pres_error : Prop :=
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
         (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (e : sigma_error V Ty Sym En1 Fk1 Att1 Gen Sk Obj),
    sigma_pres (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I = sp_err e ->
    sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I = sgt_stop (sgt_pres e).

(* Remark `SigmaIpresent`, x_i: F(s_i), read off the tables: every
   generator g of I, with entity e (its first entry), has a row in the
   answer, and that row is of the image of e under M. *)
Definition sigma_tables_gen_rows : Prop :=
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
         (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (g : Gen) (e : En1),
    sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I = sgt_ok o ->
    In (g, e) (first_keys Gen_eq_dec (inst_gens I)) ->
    exists e' x tg,
      map_en_img En1_eq_dec M e = Some e' /\
      sat_gen Fk2_eq_dec Gen_eq_dec (sgt_out_tables o) g = Some x /\
      In (x, (e', tg)) (sat_rows (sgt_out_tables o)).

(* Refuses exactly where CQL's checkTermination refuses: the answer is
   "may diverge, at the foreign key fk" exactly when the presentation
   was built and the divergence pre-check, on M's target and CQL's
   collage of the presentation, refuses at fk. *)
Definition sigma_tables_diverge_iff : Prop :=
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
         (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (fk : Fk2),
    sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I = sgt_stop (sgt_diverge fk)
    <->
    exists J,
      sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I = sp_ok J /\
      diverge_guard En2_eq_dec Fk2_eq_dec Gen_eq_dec dv
        (map_dst M) (sigma_collage J) = run_ok (dv_may_diverge fk).

(* With diverge_warn = false the pre-check never refuses (CQL:
   `if (!check ||...) return;`), so the answer is never sgt_diverge. *)
Definition sigma_tables_no_warn : Prop :=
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
         (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (fk : Fk2),
    dv_warn dv = false ->
    sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I <> sgt_stop (sgt_diverge fk).
