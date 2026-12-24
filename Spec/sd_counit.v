(* Piece sd-counit: the counit of Sigma -| Delta.
   Given a mapping M from a schema S to a schema T and an instance J on
   T, compute the transform  sigma_M(delta_M(J)) -> J  the way CQL's
   SigmaDeltaCounitTransform does:
     - delta_M(J): delta_inst of delta_inst.v, from J's saturated
       tables and type algebra (CQL: J = new DeltaInstance<>(F, I));
     - its Sigma along M, as tables: sigma_tables of sigma_tables.v on
       the presentation of delta_M(J), with the counit expression's
       divergence options, an entity-side decider and a step limit
       (CQL: K = new SigmaInstance<>(F, J, options)); this is the
       source of the transform;
     - the target is J itself (CQL: dst() returns I);
     - a generator of the source is a row r = (en1, x) of delta_M(J)
       (Sigma keeps generator names); its image is J's representative
       of the row x (CQL: gens = (gen, t) ->
       I.algebra().repr(t, gen.second).convert());
     - a labelled null of the source is a generator y of J's type
       algebra (Sigma keeps null names; delta_M(J)'s nulls are J's
       type-algebra generators); its image is J.reprT(y): a labelled
       null s of J stays s, the value x.att becomes att(repr x)
       (CQL: sks = (sk, t) -> I.reprT(Term.Sk(sk))).
   Defined only where sigma_M(delta_M(J)) finishes: when Sigma's
   saturation runs out of steps, or any step stops, the answer is that
   stop, tagged with its step; no table and no image is made up.
   Not here: refusing J on the wrong schema (sd-counit-check); the check
   CQL runs at the end of the constructor, validate (sd-valid,
   base-transform-shape, base-transform-check); naturality
   (sd-natural); how delta_M(J) and Sigma are built (delta-inst,
   sigma-tables). sd_counit takes J's tables and type algebra as
   given; sd_counit_pres computes them from J's presentation first
   (saturate_inst_guarded, talg_of: owned by base-saturate,
   base-diverge-guard, base-talg) and then calls sd_counit.
   Sources: paper Prop. `Sigmadef`; Lean `sigmaAdj`; CQL
   TransExpSigmaDeltaCounit, SigmaDeltaCounitTransform, Algebra.repr /
   reprT, Instance.reprT, InitialAlgebra, SigmaInstance, DeltaInstance,
   DeltaAlgebra, SaturatedInstance.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform Spec.delta_inst
  Spec.sigma_tables.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.

(* ------------------------------------------------------------------ *)
(* Why there is no answer.                                             *)
(* ------------------------------------------------------------------ *)

(* Type arguments: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S
   (M's source); En2, Fk2, Att2 those of T (M's target); Gen, Sk the
   generators and labelled nulls of J's presentation.

   sdc_delta w        building delta_M(J) stopped, for the reason w of
                      delta_inst.v  (CQL: new DeltaInstance<>(F, I))
   sdc_sigma w        building Sigma_M(delta_M(J)) as tables stopped,
                      for the reason w of sigma_tables.v: presentation
                      error, "may diverge", saturation out of steps /
                      refused / undecided, type algebra
                      (CQL: new SigmaInstance<>(F, J, options))
   sdc_gen_no_repr r  the source generator r = (en1, x): J's tables give
                      no representative of the row x
                      (CQL: I.algebra().repr(t, x) is null)
   sdc_sk y w         the source labelled null y: J.reprT(y) stopped
                      with the reason w of delta_inst.v's delta_reprT
                      (a row with no representative, ds_no_repr; the
                      input is always t_sk y, so ds_bad_value for a
                      variable cannot occur here)
   Only from sd_counit_pres, which first computes J's tables and type
   algebra from J's presentation:
   sdc_j_diverge fk   the divergence pre-check on J refused (CQL throws
                      its "may diverge" message, base_diverge_guard.v);
                      fk is the foreign key of T whose edge closed a
                      cycle
   sdc_j_sat w        saturating J stopped (base_saturate.v sat_stop):
                      out of steps ("did not finish"), decider refused,
                      decider did not decide, a variable, no row
   sdc_j_talg w       building J's type algebra stopped (base_talg.v
                      talg_stop) *)
Inductive sd_counit_stop (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| sdc_delta (w : Spec.delta_inst.delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   Gen Sk Obj)
| sdc_sigma (w : Spec.sigma_tables.sigma_tables_stop V Ty Sym En1 Fk1 Att1
                   En2 Fk2 Att2 (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj)
| sdc_gen_no_repr (r : Spec.delta_inst.delta_row En1)
| sdc_sk (y : Spec.base_talg.talg_gen Sk Att2)
         (w : Spec.delta_inst.delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj)
| sdc_j_diverge (fk : Fk2)
| sdc_j_sat (w : Spec.base_saturate.sat_stop V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
| sdc_j_talg (w : Spec.base_talg.talg_stop V Ty En2 Sym Fk2 Att2 Gen Sk Obj).

(* A computation that gives an A or stops with a reason. *)
Inductive sd_counit_run (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A : Type)
  : Type :=
| sdr_ok (a : A)
| sdr_stop (why : sd_counit_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Arguments sdc_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
Arguments sdc_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
Arguments sdc_gen_no_repr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r.
Arguments sdc_sk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} y w.
Arguments sdc_j_diverge {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} fk.
Arguments sdc_j_sat {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
Arguments sdc_j_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
Arguments sdr_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} a.
Arguments sdr_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} why.

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* sdo_delta  delta_M(J), as delta_inst.v computes it (rows, foreign
              keys, attributes, type algebra, presentation).
              CQL: the field J of SigmaDeltaCounitTransform
   sdo_sigma  Sigma_M(delta_M(J)) as tables (presentation, collage,
              entity-side tables, type algebra).  CQL: K, src()
   sdo_trans  the counit: tf_src is sdo_sigma's presentation, tf_dst is
              J's presentation, tf_gens the image of every generator of
              tf_src in its order, tf_sks the image of every labelled
              null of tf_src in its order.  CQL: gens(), sks(), src(),
              dst() *)
Record sd_counit_out (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type := mk_sd_counit_out {
  sdo_delta : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj;
  sdo_sigma : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj;
  sdo_trans : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Gen Sk Obj
}.

Arguments mk_sd_counit_out {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _.
Arguments sdo_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments sdo_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments sdo_trans {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.

Section SdCounit.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  (* CQL compares all of these with equals (map keys, Term.equals);
     delta_inst and sigma_tables need them. *)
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
    (sd_counit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  (* J: its presentation, its saturated tables, its type algebra. *)
  Local Abbreviation presJ :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation tables :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ta := (Spec.base_talg.talg V Ty Sym Sk Att2 Obj).
  (* A term of J: the images live here. *)
  Local Abbreviation tmJ := (Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj).
  (* The generators and labelled nulls of delta_M(J), hence of
     Sigma_M(delta_M(J)). *)
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Sk Att2).
  Local Abbreviation col :=
    (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation dec :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 row ygen Obj col).
  Local Abbreviation out :=
    (sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  (* ---------------------------------------------------------------- *)
  (* Plumbing.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* Go on with the value, or pass the reason on unchanged. *)
  Definition sdc_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | sdr_ok a => f a
    | sdr_stop w => sdr_stop w
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint sdc_map {A B : Type} (f : A -> run B) (l : list A) : run (list B) :=
    match l with
    | [] => sdr_ok []
    | a :: l' =>
        match f a with
        | sdr_stop w => sdr_stop w
        | sdr_ok b =>
            match sdc_map f l' with
            | sdr_stop w => sdr_stop w
            | sdr_ok bs => sdr_ok (b :: bs)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The images.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* The image of the source generator r = (en1, x) (p = (r, its entity
     in T), an entry of the source presentation's generators): J's
     representative of the row x.
     CQL: gens = (gen, t) -> I.algebra().repr(t, gen.second).convert();
     for J's saturated algebra (InitialAlgebra.repr) the entity t is
     not read, and here neither is it (sat_repr looks the row up by its
     id alone). *)
  Definition sd_counit_gen (JT : tables) (p : row * En2) : run (row * tmJ) :=
    let r := fst p in
    match Spec.base_saturate.sat_repr JT (snd r) with
    | Some t => sdr_ok (r, t)
    | None => sdr_stop (sdc_gen_no_repr r)
    end.

  (* The image of the source labelled null y (p = (y, its type), an
     entry of the source presentation's labelled nulls; y is a
     generator of J's type algebra): J.reprT(y), delta_inst.v's
     delta_reprT on the term y: a null inl s of J is the term s, a
     value inr (x, att) is the term att(repr x).
     CQL: sks = (sk, t) -> I.reprT(Term.Sk(sk)); the type t is not
     read. *)
  Definition sd_counit_sk (JT : tables) (p : ygen * Ty) : run (ygen * tmJ) :=
    let y := fst p in
    match Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
            Gen Sk Obj JT (Spec.base_term.t_sk y) with
    | Spec.delta_inst.dl_ok t => sdr_ok (y, t)
    | Spec.delta_inst.dl_stop w => sdr_stop (sdc_sk y w)
    end.

  (* ---------------------------------------------------------------- *)
  (* The counit.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* The counit  Sigma_M(delta_M(J)) -> J.
       dv    the two divergence options in force for the counit
             expression (CQL: new CqlOptions(options, env.defaults),
             passed to new SigmaInstance<>(F, J, options));
       d     the entity-side decider over T for Sigma's collage (CQL:
             the CQL prover options of the counit expression);
       fuel  the step limit of Sigma's saturation (CQL: the `timeout`
             option);
       M     the mapping S -> T;
       JP    J's presentation, the target of the transform;
       JT    J's saturated tables, JA its type algebra (CQL:
             I.algebra()); the caller passes those computed from JP.
     Order, as CQL's constructor: delta_M(J), then Sigma_M of it as
     tables, then the image of every generator of the source in its
     presentation's order, then the image of every labelled null of the
     source in its presentation's order. The first step that stops is
     reported. *)
  Definition sd_counit (dv : Spec.base_diverge_guard.diverge_opts) (d : dec)
      (fuel : nat) (M : mp) (JP : presJ) (JT : tables) (JA : ta) : run out :=
    match Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
            Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
            Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
            Sk_eq_dec Obj_eq_dec M JT JA with
    | Spec.delta_inst.dl_stop w => sdr_stop (sdc_delta w)
    | Spec.delta_inst.dl_ok D =>
    match Spec.sigma_tables.sigma_tables
            V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
            En2_eq_dec Fk2_eq_dec Att2_eq_dec
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
            Obj_eq_dec dv d fuel M (Spec.delta_inst.dlo_pres D) with
    | Spec.sigma_tables.sgt_stop w => sdr_stop (sdc_sigma w)
    | Spec.sigma_tables.sgt_ok K =>
    let P := Spec.sigma_tables.sgt_out_pres K in
    sdc_bind (sdc_map (sd_counit_gen JT) (Spec.base_instance.inst_gens P))
      (fun gs =>
    sdc_bind (sdc_map (sd_counit_sk JT) (Spec.base_instance.inst_sks P))
      (fun ss =>
       sdr_ok (mk_sd_counit_out D K
                 (Spec.base_transform.Build_transform P JP gs ss))))
    end end.

  (* ---------------------------------------------------------------- *)
  (* The counit from J's presentation alone.                           *)
  (* ---------------------------------------------------------------- *)

  (* J's own decider: over T, for J's collage (base_collage.v
     inst_collage). *)
  Local Abbreviation colJ :=
    (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation decJ :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj colJ).

  (* The counit for J given as an instance presentation JP only.
       dvJ, dJ, fuelJ  the divergence options, entity-side decider and
                       step limit in force for J (CQL: the options of
                       J's instance literal; its algebra is
                       InitialAlgebra, built by saturation);
       dv, d, fuel     those of the counit's Sigma, as in sd_counit.
     Steps: J's tables, by the divergence pre-check and saturation of JP
     (base_diverge_guard.v saturate_inst_guarded: "An instance literal:
     its schema and its collage, as InstExpRaw.eval0 hands them to
     InitialAlgebra"); then J's type algebra from JP's schema, JP's
     collage and those tables (base_talg.v talg_of); then sd_counit.
     A refusal of the pre-check is sdc_j_diverge; a saturation that
     stops, running out of steps included, is sdc_j_sat; a type algebra
     that cannot be built is sdc_j_talg. No table is made up. *)
  Definition sd_counit_pres (dvJ : Spec.base_diverge_guard.diverge_opts)
      (dJ : decJ) (fuelJ : nat)
      (dv : Spec.base_diverge_guard.diverge_opts) (d : dec) (fuel : nat)
      (M : mp) (JP : presJ) : run out :=
    match Spec.base_diverge_guard.saturate_inst_guarded
            En2_eq_dec Fk2_eq_dec Gen_eq_dec dvJ dJ fuelJ JP with
    | Spec.base_diverge_guard.gr_may_diverge fk => sdr_stop (sdc_j_diverge fk)
    | Spec.base_diverge_guard.gr_run (Spec.base_saturate.run_stop w) =>
        sdr_stop (sdc_j_sat w)
    | Spec.base_diverge_guard.gr_run (Spec.base_saturate.run_ok JT) =>
    match Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
            (Spec.base_instance.inst_sch JP)
            (Spec.base_collage.inst_collage JP) JT with
    | Spec.base_talg.ta_stop w => sdr_stop (sdc_j_talg w)
    | Spec.base_talg.ta_ok JA => sd_counit dv d fuel M JP JT JA
    end end.

End SdCounit.

Arguments sdc_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B} _ _.
Arguments sdc_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B} _ _.
Arguments sd_counit_gen {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} JT p.
Arguments sd_counit_sk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} JT p.
Arguments sd_counit {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  dv d fuel M JP JT JA.
Arguments sd_counit_pres {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  dvJ dJ fuelJ dv d fuel M JP.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sd_counit.v). Statements only.             *)
(* ------------------------------------------------------------------ *)

(* A finished answer is built from the two finished steps and has the
   right ends: its delta_M(J) is delta_inst's answer on JT, JA; its
   Sigma tables are sigma_tables' answer on that presentation with the
   same options, decider and step limit; the transform runs from
   Sigma's presentation to JP; its generator keys are, in order, the
   generators of the source presentation, and its null keys are, in
   order, the labelled nulls of the source presentation. *)
Definition sd_counit_ends : Prop :=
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
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (o : sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv d fuel M JP JT JA = sdr_ok o ->
    let P := Spec.sigma_tables.sgt_out_pres (sdo_sigma o) in
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M JT JA = Spec.delta_inst.dl_ok (sdo_delta o) /\
    Spec.sigma_tables.sigma_tables
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec dv d fuel M (Spec.delta_inst.dlo_pres (sdo_delta o))
      = Spec.sigma_tables.sgt_ok (sdo_sigma o) /\
    Spec.base_transform.tf_src (sdo_trans o) = P /\
    Spec.base_transform.tf_dst (sdo_trans o) = JP /\
    map fst (Spec.base_transform.tf_gens (sdo_trans o))
      = map fst (Spec.base_instance.inst_gens P) /\
    map fst (Spec.base_transform.tf_sks (sdo_trans o))
      = map fst (Spec.base_instance.inst_sks P).

(* CQL's gens: in a finished answer, every generator r = (en1, x) of the
   source has as image J's representative of the row x, and that
   representative exists. *)
Definition sd_counit_gen_img : Prop :=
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
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (o : sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (r : Spec.delta_inst.delta_row En1) (e : En2),
    sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv d fuel M JP JT JA = sdr_ok o ->
    In (r, e) (Spec.base_instance.inst_gens
                 (Spec.sigma_tables.sgt_out_pres (sdo_sigma o))) ->
    exists t,
      Spec.base_saturate.sat_repr JT (snd r) = Some t /\
      Spec.base_transform.tf_gen_img
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (sdo_trans o) r
        = Some t.

(* CQL's sks: in a finished answer, every labelled null y of the source
   has as image J.reprT(y) (delta_reprT), and that term exists. *)
Definition sd_counit_sk_img : Prop :=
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
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (o : sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (y : Spec.base_talg.talg_gen Sk Att2) (ty : Ty),
    sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv d fuel M JP JT JA = sdr_ok o ->
    In (y, ty) (Spec.base_instance.inst_sks
                  (Spec.sigma_tables.sgt_out_pres (sdo_sigma o))) ->
    exists t,
      Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        Gen Sk Obj JT (Spec.base_term.t_sk y) = Spec.delta_inst.dl_ok t /\
      Spec.base_transform.tf_sk_img
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) (sdo_trans o) y
        = Some t.
