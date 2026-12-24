(* Piece sd-valid: the unit and the counit of Sigma -| Delta are valid
   transforms.
   For a run of the unit (sd_unit.v) or of the counit (sd_counit.v)
   that finishes, the transform it built
     - respects every equation of its source presentation: each source
       equation carries over to two terms that are provably equal in
       the target presentation, read with the external values (literals)
       the two terms hold declared, as CQL's type check and CQL's prover
       take them (paper ex:presented_transform, def:presented_algebra; Lean
       AlgPresentation.Hom; base_transform_check.v tf_respects_eqs with
       pi_universal.pu_eq_with of the target and no further values;
       when neither term holds an accepted literal this is exactly
       base_saturate_correct.pres_provable); and
     - passes the transform checks (base_transform_check.v tf_check:
       the shape and sort checks of base-transform-shape, then the
       equation check of base-transform-check): with the switch
       dont_validate off the answer is "ok", with it on the answer is
       "types only", for any target decider that answers "equal" on
       every pair provably equal in the target, read the same way.
   Hypotheses, each explicit: M is a schema mapping between well-formed
   schemas over one typeside; M respects the source schema's equations
   with the literals of the translated sides declared
   (Spec.map_respects_lits.map_respects_lits: each is sent to a
   consequence of the target schema's equations, the paper's schema
   mapping; sdv_mapping_respects below is the plain form, defined here
   but not a hypothesis of either theorem); the input instance is well formed and on
   the schema the transform needs (M's source for the unit, M's target
   for the counit); every decider the run saturates with answers rightly
   whenever it is built.
   Also here, computed, for callers that run a unit or counit
   declaration as CQL does:
     - sdv_switch: the value of dont_validate_unsafe the expression is
       checked with, read by the option readers of
       base_option_values.v at the place ovp_declaration, with CQL's
       typing refusal of an option the expression does not take;
     - sdv_sigma_opts_value, sdv_sigma_opts_at_eval: the values of
       require_consistency, fast_consistency_check and talg_reduction
       in force for the Sigma instance the unit or counit builds (the
       expression's own options laid over the program's);
     - sdv_unit_checked, sdv_counit_checked: the whole declaration in
       CQL's order: its options, Sigma with its consistency check (the
       sigma_consistency.v, with the values just named), the
       satisfaction check and the other gates of the DeltaInstance built
       inside it (the delta_inst_sat.v delta_gates), and for the
       counit the transform check (tf_check) with the switch read.
   The mapping is taken as already built; a mapping literal's own
   equation check is the base_mapping_eqs.map_literal_eqs_check,
   run where the mapping is declared, not here.
   Not here: the definitions of unit and counit (sd-unit, sd-counit);
   refusing an input on the wrong schema (sd-unit-check,
   sd-counit-check); naturality (sd-natural); triangle laws
   (sd-triangles); runs that do not finish; the checks of the Sigma
   instance built inside the unit or counit other than its consistency
   check (validateNoTalg and validateMore, as sigma_consistency.v leaves
   them out).
   Sources: paper Prop. `Sigmadef`, Def.
   `inst_collage`, Example `ex:presented_transform`, Def.
   `def:presented_algebra`; Lean `sigmaAdj`, `AlgPresentation.Hom`;
   CQL SigmaDeltaUnitTransform lines 46-52, SigmaDeltaCounitTransform
   lines 48-54, Transform.validate, DeltaInstance, SaturatedInstance,
   TransExpSigmaDeltaUnit / TransExpSigmaDeltaCounit (parser, eval0,
   allowedOptions), Exp.allowedOptions, CqlTyping, SigmaInstance,
   InitialAlgebra, Instance.validate, CqlOptions.getDefault; base_mapping_eqs.v, delta_inst_sat.v, base_option_values.v,
   sigma_consistency.v, base_consistency.v, base_talg_simplify.v;
   for literals: CQL Term.type and KBtoDP.dealWithNew, read through
   pi_universal.v and pi_inst.v.*)

From Stdlib Require Import List String ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard
  Spec.base_transform Spec.base_transform_shape Spec.base_transform_check
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_schema_check
  Spec.base_mapping_check Spec.base_instance_check Spec.delta_inst
  Spec.sigma_tables Spec.sd_unit Spec.sd_counit Spec.base_mapping_eqs
  Spec.delta_inst_sat Spec.base_option_values.
From CqlCoq Require Spec.pi_universal.
From CqlCoq Require Spec.map_respects_lits.
From CqlCoq Require Spec.sigma_consistency Spec.base_talg_simplify
  Spec.base_consistency.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".


(* ------------------------------------------------------------------ *)
(* The hypotheses, named.                                              *)
(* ------------------------------------------------------------------ *)

(* A decider for collages answers rightly whenever it is built: for any
   step limit and any collage Z, a built question function answers
   rightly for the theory of Z (base_decide_sound.answers_right on
   base_saturate_correct.col_theory Z). A refusal claims nothing. This
   is the hypothesis base_saturate_correct.saturate_correct makes about
   the decider saturation is run with, taken for every collage. *)
Definition sdv_decider_right {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
           (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
    : Prop :=
  forall (fuel : nat)
         (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
         (q : Spec.base_decide.question_fn V Ty En Sym Fk Att Gen Sk Obj),
    d fuel Z = Spec.base_decide.built_ok q ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory Z) q.

(* M is a schema mapping S -> T over one typeside: S and T are well-
   formed schemas (base_schema_check.sch_wf), they have the same
   typeside, and M is a well-formed mapping between them
   (base_mapping_check.map_wf; fk_var is the variable name the check
   reads foreign-key images with, which does not matter:
   base_mapping_check.map_wf_fk_var_irrelevant). *)
Definition sdv_mapping_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (fk_var : V)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    : Prop :=
  Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_src M)
  /\ Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_dst M)
  /\ Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)
     = Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)
  /\ Spec.base_mapping_check.map_wf java_tys obj_test fk_var M.

(* M respects the equations of its source schema S, as the paper's
   schema mappings do: each equation  forall (x: en). l = r  of S
   translates along M to l2 = r2 with  x: M(en) |- l2 ~= r2  provable
   from the equations of the target schema T (typeside and schema
   equations; no generators, no labelled nulls).
   Spec.base_mapping_eqs.map_respects_eqs with R the provable equality
   of the theory of T's collage (Spec.base_decide_sound.provable on
   Spec.base_collage.col_to_kb (Spec.base_collage.sch_collage T)). *)
Definition sdv_mapping_respects
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    : Prop :=
  Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec
    (fun c l2 r2 =>
       Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec
         Spec.base_mapping_eqs.empty_set_eq_dec
         Spec.base_mapping_eqs.empty_set_eq_dec
         Obj_eq_dec En2_eq_dec
         (Spec.base_collage.col_to_kb
            (Spec.base_collage.sch_collage (Spec.base_mapping.map_dst M)))
         c l2 r2)
    M.


(* ------------------------------------------------------------------ *)
(* Computed: the options of a unit or counit declaration.             *)
(* ------------------------------------------------------------------ *)

(* The options a unit or a counit expression takes.  CQL:
   Exp.allowedOptions adds always_reload, timeout, num_threads,
   talg_reduction, then TransExpSigmaDeltaUnit.allowedOptions and
   TransExpSigmaDeltaCounit.allowedOptions (the same three lines) add
   require_consistency, allow_java_eqs_unsafe and
   CqlOptions.proverOptionNames(). dont_validate_unsafe is not among
   them. *)
Definition sdv_allowed_options : list string :=
  [ "always_reload"; "timeout"; "num_threads"; "talg_reduction";
    "require_consistency"; "allow_java_eqs_unsafe";
    "prover_simplify_max"; "allow_empty_sorts_unsafe"; "maedmax_path";
    "program_allow_nonconfluence_unsafe";
    "program_allow_nontermination_unsafe"; "completion_precedence";
    "completion_sort"; "completion_compose"; "e_use_auto"; "egglog_path";
    "egglog_bound"; "completion_filter_subsumed";
    "completion_syntactic_ac"; "completion_unfailing";
    "dont_verify_is_appropriate_for_prover_unsafe"; "prover";
    "second_prover"; "e_path"; "vampire_path";
    "triviality_check_best_effort"; "use_egglog_for_chase";
    "egglog_allow_exists_without_unique" ]%string.

(* Why a unit or counit declaration's options were refused, or its
   switch could not be read. *)
Inductive sdv_switch_error : Type :=
| swe_option (e : Spec.base_option_values.ov_error)
    (* a refusal of the option readers (base_option_values.v):
       a key given two values in a block, a key that names no option, a
       value of the wrong type *)
| swe_not_allowed (key : string)
    (* the expression's own block names an option the expression does
       not take (CQL: CqlTyping, "Option not allowed: key...") *)
| swe_switch_value (v : Spec.base_option_values.ov_value).
    (* not a CQL answer: the value read for dont_validate_unsafe,
       require_consistency or fast_consistency_check is not a boolean,
       or the value read for talg_reduction is not an int.
       base_option_values.v reads the first three with the boolean
       reader and talg_reduction with the int reader (ov_option_types:
       ot_bool, ot_int), so a value it hands back is always of that
       type; this constructor is the error value of the remaining match
       cases. *)

Inductive sdv_switch_result : Type :=
| sws_ok (b : bool)
| sws_err (e : sdv_switch_error).

(* CQL's typing check of an expression's own block (CqlTyping, for each
   entry of e.options()): the key is first turned into an option name
   (CqlOption.valueOf: a key that names no option is refused, the
   reader's ove_unknown_option), then tested against the allowed
   list ("Option not allowed").  The first refused key in written
   order. *)
Fixpoint sdv_typing_check (own_opts : Spec.base_mapping_eqs.opt_block)
  : option sdv_switch_error :=
  match own_opts with
  | [] => None
  | (k, _) :: b' =>
      match Spec.base_option_values.ov_type_of k with
      | None =>
          Some (swe_option
                  (Spec.base_option_values.ove_unknown_option
                     Spec.base_option_values.ovw_expression k))
      | Some _ =>
          if existsb (String.eqb k) sdv_allowed_options
          then sdv_typing_check b'
          else Some (swe_not_allowed k)
      end
  end.

(* What is known before the declaration is evaluated: the program's
   values, or the first refusal. *)
Inductive sdv_typed_result : Type :=
| svt_ok (prog_values : Spec.base_option_values.ov_values)
| svt_err (e : sdv_switch_error).

(* Steps before any evaluation, in CQL's order:
     1. the expression's own block is made a map when the program text
        is parsed (base_option_values.ov_own_parse; CQL: the parser's
        Util.toMapSafely(x.d) for unit and counit);
     2. the program's block is read when the Program is built
        (base_option_values.ov_read_program);
     3. typing: the own block's option names (sdv_typing_check).
   base_option_values.ov_expr_options_at places CQL's typing check
   between its steps 2 and 3, as here. *)
Definition sdv_options_typed
    (prog_opts own_opts : Spec.base_mapping_eqs.opt_block)
  : sdv_typed_result :=
  match Spec.base_option_values.ov_own_parse own_opts with
  | Some e => svt_err (swe_option e)
  | None =>
      match Spec.base_option_values.ov_read_program prog_opts with
      | Spec.base_option_values.ovr_err e => svt_err (swe_option e)
      | Spec.base_option_values.ovr_ok pv =>
          match sdv_typing_check own_opts with
          | Some e => svt_err e
          | None => svt_ok pv
          end
      end
  end.

(* The value of dont_validate_unsafe in force, from the program's values
   pv and the expression's own values ov: the expression's own if its
   block names the option, else the program's, else the default false
   (base_option_values.ov_get; CQL: new CqlOptions(options,
   env.defaults), getOrDefault).  After sdv_typing_check, an own block
   that names the option has been refused, so this is the program's
   value or false. *)
Definition sdv_switch_value (pv ov : Spec.base_option_values.ov_values)
  : sdv_switch_result :=
  match Spec.base_option_values.ov_get pv ov
          Spec.base_mapping_eqs.dont_validate_unsafe_key with
  | None => sws_ok Spec.base_mapping_eqs.dont_validate_unsafe_default
  | Some (Spec.base_option_values.ov_bool b) => sws_ok b
  | Some v => sws_err (swe_switch_value v)
  end.

(* Steps when the declaration is evaluated, in CQL's order, at the place
   ovp_declaration (a unit or counit written as a top-level declaration
   of the program, `transform t = unit F I {...}`):
     4. the early reads of base_option_values.ov_read_early
        ovp_declaration: its own timeout (the driver's Util.timeout
        call), then its own always_reload (Exp.eval);
     5. eval0 evaluates F and I (already evaluated declarations), then
        reads its whole own block, every key in written order
        (base_option_values.ov_read_own; CQL: new CqlOptions(options,
        env.defaults), the third argument of the SigmaDeltaUnitTransform
        / SigmaDeltaCounitTransform constructor, read after F.eval and
        I.eval);
     6. the value (sdv_switch_value). *)
Definition sdv_switch_at_eval (pv : Spec.base_option_values.ov_values)
    (own_opts : Spec.base_mapping_eqs.opt_block) : sdv_switch_result :=
  match Spec.base_option_values.ov_read_early
          Spec.base_option_values.ovp_declaration own_opts with
  | Some e => sws_err (swe_option e)
  | None =>
      match Spec.base_option_values.ov_read_own own_opts with
      | Spec.base_option_values.ovr_err e => sws_err (swe_option e)
      | Spec.base_option_values.ovr_ok ov => sdv_switch_value pv ov
      end
  end.

(* The value of dont_validate_unsafe a unit or counit declaration is
   checked with, from the program's top-level block prog_opts and the
   expression's own block own_opts, or the first refusal (all steps
   above, with nothing evaluated in between).  The counit passes this
   value to validate (SigmaDeltaCounitTransform line 54); the unit's
   call is commented out (line 52), so for the unit it is the value the
   check would be run with. *)
Definition sdv_switch (prog_opts own_opts : Spec.base_mapping_eqs.opt_block)
  : sdv_switch_result :=
  match sdv_options_typed prog_opts own_opts with
  | svt_err e => sws_err e
  | svt_ok pv => sdv_switch_at_eval pv own_opts
  end.

(* ------------------------------------------------------------------ *)
(* Computed: the options of the Sigma instance built inside.          *)
(* ------------------------------------------------------------------ *)

(* The values the Sigma instance built inside a unit or counit reads
   for its consistency check (CQL: J = new SigmaInstance<>(F, I,
   options) in the unit, K = new SigmaInstance<>(F, J, options) in the
   counit, with options the expression's new CqlOptions(options,
   env.defaults)):
     ssv_require    require_consistency (SigmaInstance: strat.getOrDefault
                    (CqlOption.require_consistency), passed to its
                    LiteralInstance, whose requireConsistency() validate
                    reads)
     ssv_fast       fast_consistency_check (InitialAlgebra: ops.getOrDefault
                    (CqlOption.fast_consistency_check))
     ssv_reduction  talg_reduction (InitialAlgebra: (Integer)
                    ops.getOrDefault(CqlOption.talg_reduction)) *)
Record sdv_sigma_opts : Type := mk_sdv_sigma_opts {
  ssv_require : bool;
  ssv_fast : bool;
  ssv_reduction : Z
}.

Inductive sdv_sigma_opts_result : Type :=
| sso_ok (x : sdv_sigma_opts)
| sso_err (e : sdv_switch_error).

(* A boolean option's value in force: the expression's own, else the
   program's, else the default dflt (base_option_values.ov_get; CQL:
   getOrDefault, then getDefault). *)
Definition sdv_bool_value (pv ov : Spec.base_option_values.ov_values)
    (k : string) (dflt : bool) : bool + sdv_switch_error :=
  match Spec.base_option_values.ov_get pv ov k with
  | None => inl dflt
  | Some (Spec.base_option_values.ov_bool b) => inl b
  | Some v => inr (swe_switch_value v)
  end.

(* The three values from the program's values pv and the expression's
   own values ov, with CQL's defaults (CqlOptions.getDefault:
   require_consistency -> true, fast_consistency_check -> true,
   talg_reduction -> Integer.MAX_VALUE; base_consistency.v
   require_consistency_default, fast_consistency_check_default;
   base_talg_simplify.v ts_reduction_default).  fast_consistency_check
   is not an option the unit or counit expression takes
   (sdv_allowed_options), so after sdv_typing_check its value is the
   program's or the default. *)
Definition sdv_sigma_opts_value (pv ov : Spec.base_option_values.ov_values)
  : sdv_sigma_opts_result :=
  match sdv_bool_value pv ov "require_consistency"%string
          Spec.base_consistency.require_consistency_default with
  | inr e => sso_err e
  | inl rq =>
  match sdv_bool_value pv ov "fast_consistency_check"%string
          Spec.base_consistency.fast_consistency_check_default with
  | inr e => sso_err e
  | inl fs =>
  match Spec.base_option_values.ov_get pv ov "talg_reduction"%string with
  | None =>
      sso_ok (mk_sdv_sigma_opts rq fs
                Spec.base_talg_simplify.ts_reduction_default)
  | Some (Spec.base_option_values.ov_int z) =>
      sso_ok (mk_sdv_sigma_opts rq fs z)
  | Some v => sso_err (swe_switch_value v)
  end
  end
  end.

(* The three values when the expression is evaluated: its own block is
   read whole (base_option_values.ov_read_own; CQL: new
   CqlOptions(options, env.defaults) in eval0), then the values are
   taken.  The checked functions below call this only after
   sdv_switch_at_eval has answered sws_ok, which ran the same early
   reads and the same ov_read_own on the same block; so the refusal
   branch here is the error value of a case those calls have already
   reported. *)
Definition sdv_sigma_opts_at_eval (pv : Spec.base_option_values.ov_values)
    (own_opts : Spec.base_mapping_eqs.opt_block) : sdv_sigma_opts_result :=
  match Spec.base_option_values.ov_read_own own_opts with
  | Spec.base_option_values.ovr_err e => sso_err (swe_option e)
  | Spec.base_option_values.ovr_ok ov => sdv_sigma_opts_value pv ov
  end.

(* ------------------------------------------------------------------ *)
(* Computed: a unit or counit declaration, run as CQL runs it.        *)
(* ------------------------------------------------------------------ *)

(* The answer for a unit declaration.  E is the type of the complaints
   of the DeltaInstance's own checks passed in (pre, post below).
     sua_options e   its options were refused (sdv_switch, or the
                     values sdv_sigma_opts_at_eval reads)
     sua_stop w      the unit did not finish (sd_unit.v)
     sua_sigma r     Sigma's consistency step did not accept: r is
                     sigma_consistency's answer, one of sc_refused A
                     (CQL: "Not necessarily conservative over the
                     typeside...", with A the type algebra),
                     sc_stop (scs_bad_order _) or sc_stop (scs_simp _)
                     (a stop of Sigma's tables is sua_stop (sdu_sigma
                     w), as before)
     sua_refused r   the DeltaInstance built inside refused its result:
                     r is delta_gates' answer, one of dsat_delta_stop,
                     dsat_pre_refused, dsat_unsat, dsat_post_refused
     sua_ok b o      the unit was built: o, and the switch b its check
                     would be run with (CQL never runs it) *)
Inductive sdv_unit_answer (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E
    : Type) : Type :=
| sua_options (e : sdv_switch_error)
| sua_stop (w : Spec.sd_unit.sd_unit_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  Gen Sk Obj)
| sua_sigma (r : Spec.sigma_consistency.sigma_cons_result V Ty Sym En1 Fk1
                   Att1 En2 Fk2 Att2 Gen Sk Obj)
| sua_refused (r : Spec.delta_inst_sat.dsat_result V Ty Sym En1 Fk1 Att1 En2
                     Fk2 Att2 Gen Sk Obj E)
| sua_ok (b : bool)
         (o : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj).

Arguments sua_options {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E} e.
Arguments sua_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E} w.
Arguments sua_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E} r.
Arguments sua_refused {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E} r.
Arguments sua_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E} b o.

(* A unit declaration `transform t = unit F I {own_opts}` in a program
   with top-level options prog_opts, for the mapping M (F, already
   built) and the presentation I, in CQL's order:
     1. its options up to the switch (sdv_options_typed, then
        sdv_switch_at_eval: together sdv_switch), then the values the
        Sigma instance reads (sdv_sigma_opts_at_eval);
     2. Sigma with its consistency check (CQL: SigmaDeltaUnitTransform
        line 46, J = new SigmaInstance<>(F, I, options), whose
        constructor builds the tables, simplifies the type algebra and
        runs validate()): the Spec.sigma_consistency.sigma_consistency on M and I, with
        Sigma's dv, d, fuel, the equation order `order`, and the unit's
        own talg_reduction, require_consistency and
        fast_consistency_check from step 1;
     3. Delta: delta_M of the tables step 2 accepted (line 47, K = new
        DeltaInstance<>(F, J));
     4. the DeltaInstance's gates (Spec.delta_inst_sat.delta_gates: the
        cell gate with pre and checkSatisfaction, then the row gate
        with post), on Sigma's tables, asking Sigma's decider;
     5. the images of I's generators and labelled nulls (lines 49-50):
        the rest of sd_unit.
   Passed in, as delta_inst_sat.v leaves them open:
     dpS       Sigma's result's decider, as CQL holds it (J.dp(),
               SigmaInstance.dp(), the decider of its InitialAlgebra);
               the gates ask it through Spec.base_decide.ask.  It must
               be a decider for the theory of Sigma's result (the
               collage of its presentation, sgt_out_pres), not one
               built on a collage with no equations or no signature,
               or every gate question comes back undecided;
     pre post  the DeltaInstance's validate()/validateMore() and its own
               validate() (their require_consistency is the unit's own,
               SigmaInstance.requireConsistency(); the caller builds
               them with it).
   Passed in, as sigma_consistency.v leaves it open:
     order     the order of I's equations, positions in I's list, each
               once (CQL walks a hash set; no source fixes the order);
               ts_written_order of I's equations is the written order.
   dv, d, fuel are Sigma's divergence options, entity-side decider and
   step limit, as sd_unit takes them.  Step 5 calls sd_unit itself on
   I, which repeats Sigma's tables and step 3 with the same inputs;
   when `order` is the written order, the tables it builds are those
   step 2 accepted. *)
Definition sdv_unit_checked
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E : Type}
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
    (dpS : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj
           -> Spec.base_decide.built V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (pre post : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj
                -> option E)
    (prog_opts own_opts : Spec.base_mapping_eqs.opt_block)
    (dv : Spec.base_diverge_guard.diverge_opts)
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuel : nat)
    (order : list nat)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    : sdv_unit_answer V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E :=
  match sdv_options_typed prog_opts own_opts with
  | svt_err e => sua_options e
  | svt_ok pv =>
  match sdv_switch_at_eval pv own_opts with
  | sws_err e => sua_options e
  | sws_ok b =>
  match sdv_sigma_opts_at_eval pv own_opts with
  | sso_err e => sua_options e
  | sso_ok x =>
  match Spec.sigma_consistency.sigma_consistency V_eq_dec En1_eq_dec
          Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
          Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel order
          (ssv_reduction x) (ssv_require x) (ssv_fast x) M I with
  | Spec.sigma_consistency.sc_stop (Spec.sigma_consistency.scs_tables w) =>
      sua_stop (Spec.sd_unit.sdu_sigma w)
  | Spec.sigma_consistency.sc_accepted so _ =>
  match Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
          Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
          Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
          Gen_eq_dec Sk_eq_dec Obj_eq_dec M
          (Spec.sigma_tables.sgt_out_tables so)
          (Spec.sigma_tables.sgt_out_talg so) with
  | Spec.delta_inst.dl_stop w => sua_stop (Spec.sd_unit.sdu_delta w)
  | Spec.delta_inst.dl_ok K =>
  match Spec.delta_inst_sat.delta_gates V_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec En2_eq_dec M (Spec.sigma_tables.sgt_out_tables so)
          (Spec.base_decide.ask (dpS so)) pre post K with
  | Spec.delta_inst_sat.dsat_ok _ =>
      match Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I with
      | Spec.sd_unit.sdu_ok o => sua_ok b o
      | Spec.sd_unit.sdu_stop w => sua_stop w
      end
  | r => sua_refused r
  end
  end
  | r => sua_sigma r
  end
  end
  end
  end.

(* The answer for a counit declaration.  E as above; Cls the class
   names of the typeside's Java types (tf_check).
     sca_options e      its options were refused
     sca_stop w         the counit did not finish (sd_counit.v)
     sca_refused r      the DeltaInstance built inside refused its
                        result (delta_gates' answer, never dsat_ok)
     sca_sigma r        Sigma's consistency step did not accept
                        (sigma_consistency's answer: sc_refused A, or
                        sc_stop (scs_bad_order _) or sc_stop (scs_simp
                        _); a stop of Sigma's tables is sca_stop
                        (sdc_sigma w))
     sca_checked b o r  the counit was built (o) and checked with the
                        switch b: r is tf_check's answer (CQL:
                        validate(dont_validate_unsafe), line 54, which
                        throws unless r is tfk_eqs tfc_ok or tfk_eqs
                        tfc_types_only) *)
Inductive sdv_counit_answer (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Cls E : Type) : Type :=
| sca_options (e : sdv_switch_error)
| sca_stop (w : Spec.sd_counit.sd_counit_stop V Ty Sym En1 Fk1 Att1 En2 Fk2
                  Att2 Gen Sk Obj)
| sca_refused (r : Spec.delta_inst_sat.dsat_result V Ty Sym En1 Fk1 Att1 En2
                     Fk2 Att2 Gen Sk Obj E)
| sca_sigma (r : Spec.sigma_consistency.sigma_cons_result V Ty Sym En1 Fk1
                   Att1 En2 Fk2 Att2 (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj)
| sca_checked (b : bool)
    (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen Sk Obj)
    (r : Spec.base_transform_check.tf_check_result V Ty En2 Sym Fk2 Att2
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2)
           Gen Sk Obj Cls).

Arguments sca_options {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls E} e.
Arguments sca_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls E} w.
Arguments sca_refused {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls E} r.
Arguments sca_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls E} r.
Arguments sca_checked {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls E}
  b o r.

(* A counit declaration `transform t = counit F J {own_opts}` in a
   program with top-level options prog_opts, for the mapping M (F,
   already built) and J's presentation JP (J an instance literal
   declared before t), in CQL's order:
     1. its options up to typing (sdv_options_typed);
     2. J's evaluation, before t's: its saturation and type algebra,
        as sd_counit_pres computes them (dvJ, dJ, fuelJ);
     3. its options read when t is evaluated (sdv_switch_at_eval), then
        the values the Sigma instance reads (sdv_sigma_opts_at_eval);
     4. Delta: delta_M(J) (SigmaDeltaCounitTransform line 48, J = new
        DeltaInstance<>(F, I));
     5. the DeltaInstance's gates (delta_gates) on J's tables, asking
        J's decider dpJ;
     6. Sigma with its consistency check (line 49, K = new
        SigmaInstance<>(F, J, options)): the Spec.sigma_consistency.sigma_consistency on M and the
        presentation of delta_M(J) from step 4, with Sigma's dv, d,
        fuel, the equation order `order (dlo_pres D)`, and the counit's own
        talg_reduction, require_consistency and fast_consistency_check
        from step 3 (not J's: J's require_consistency reaches only the
        DeltaInstance's checks, pre and post);
     7. Sigma and the images (lines 49-52): the rest of sd_counit, with
        the same dv, d, fuel;
     8. the transform check (line 54): tf_check with the switch b read
        in step 3, the same written schema X for source and target, and
        J's decider dpJ as the target's (CQL: dst().dp()).
   Passed in, as delta_inst_sat.v leaves them open: dpJ (J's decider as
   CQL holds it, I.dp(); the gates ask it through Spec.base_decide.ask,
   the transform check through tfc_ask), pre, post (the caller builds
   them with J's require_consistency, DeltaInstance.requireConsistency()
   = I.requireConsistency()).  Passed in, as sigma_consistency.v leaves
   it open: order, which gives for delta_M(J)'s presentation (built in
   step 4, so not known to the caller beforehand) the order of its
   equations (positions in its list, each once); the written order is
   fun P => ts_written_order (inst_eqs P).  Step 7 calls sd_counit,
   which repeats step 4 with the same inputs and Sigma's tables; when
   `order` gives the list's own order, those tables are the ones step 6
   accepted. *)
Definition sdv_counit_checked
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls TE IM OK OV NM RT E
     : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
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
    (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
    (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
    (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
    (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
    (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
    (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
    (X : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
    (dpJ : Spec.base_decide.built V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (pre post : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj
                -> option E)
    (prog_opts own_opts : Spec.base_mapping_eqs.opt_block)
    (dvJ : Spec.base_diverge_guard.diverge_opts)
    (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
            (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuelJ : nat)
    (dv : Spec.base_diverge_guard.diverge_opts)
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
           (Spec.delta_inst.delta_row En1)
           (Spec.base_talg.talg_gen Sk Att2) Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
              (Spec.delta_inst.delta_row En1)
              (Spec.base_talg.talg_gen Sk Att2) Obj))
    (fuel : nat)
    (order : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
               (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2)
               Obj -> list nat)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    : sdv_counit_answer V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls E :=
  match sdv_options_typed prog_opts own_opts with
  | svt_err e => sca_options e
  | svt_ok pv =>
  match Spec.base_diverge_guard.saturate_inst_guarded
          En2_eq_dec Fk2_eq_dec Gen_eq_dec dvJ dJ fuelJ JP with
  | Spec.base_diverge_guard.gr_may_diverge fk =>
      sca_stop (Spec.sd_counit.sdc_j_diverge fk)
  | Spec.base_diverge_guard.gr_run (Spec.base_saturate.run_stop w) =>
      sca_stop (Spec.sd_counit.sdc_j_sat w)
  | Spec.base_diverge_guard.gr_run (Spec.base_saturate.run_ok JT) =>
  match Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
          Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          (Spec.base_instance.inst_sch JP)
          (Spec.base_collage.inst_collage JP) JT with
  | Spec.base_talg.ta_stop w => sca_stop (Spec.sd_counit.sdc_j_talg w)
  | Spec.base_talg.ta_ok JA =>
  match sdv_switch_at_eval pv own_opts with
  | sws_err e => sca_options e
  | sws_ok b =>
  match sdv_sigma_opts_at_eval pv own_opts with
  | sso_err e => sca_options e
  | sso_ok x =>
  match Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
          Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec M JT JA with
  | Spec.delta_inst.dl_stop w => sca_stop (Spec.sd_counit.sdc_delta w)
  | Spec.delta_inst.dl_ok D =>
  match Spec.delta_inst_sat.delta_gates V_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec En2_eq_dec M JT (Spec.base_decide.ask dpJ) pre post D with
  | Spec.delta_inst_sat.dsat_ok _ =>
  match Spec.sigma_consistency.sigma_consistency V_eq_dec En1_eq_dec
          Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
          Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
          Obj_eq_dec dv d fuel (order (Spec.delta_inst.dlo_pres D))
          (ssv_reduction x) (ssv_require x) (ssv_fast x) M
          (Spec.delta_inst.dlo_pres D) with
  | Spec.sigma_consistency.sc_stop (Spec.sigma_consistency.scs_tables w) =>
      sca_stop (Spec.sd_counit.sdc_sigma w)
  | Spec.sigma_consistency.sc_accepted _ _ =>
      match Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M JP JT JA
      with
      | Spec.sd_counit.sdr_ok o =>
          sca_checked b o
            (Spec.base_transform_check.tf_check java_tys obj_test
               V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
               (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
               (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
               Gen_eq_dec Sk_eq_dec
               Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
               RT_eq_dec X X b dpJ (Spec.sd_counit.sdo_trans o))
      | Spec.sd_counit.sdr_stop w => sca_stop w
      end
  | r => sca_sigma r
  end
  | r => sca_refused r
  end
  end
  end
  end
  end
  end
  end.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sd_valid.v). Statements only.              *)
(* ------------------------------------------------------------------ *)

(* The unit  I -> delta_M(sigma_M(I))  is valid.
   For M a schema mapping S -> T that respects S's equations, I a
   well-formed presentation on S,
   and an entity-side decider d for Sigma's saturation that answers
   rightly whenever built: when the unit finishes with o (Sigma, then
   Delta, then the images all finished), its transform
     (1) respects every equation of I: each translates to two terms
         provably equal in the presentation of delta_M(sigma_M(I)),
         with the literals the two terms hold declared (pu_eq_with,
         no further values);
     (2) passes tf_check, with the same written schema X on both sides,
         for every switch value b and every target decider dp that
         answers "equal" on each pair provably equal in that target,
         read as in (1): "ok" when b is false, "types only" when b is
         true.
   CQL never runs this check on the unit (its validate call is
   commented out); (2) says what the check would answer. *)
Definition sd_unit_valid : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    (* M is a schema mapping S -> T *)
    sdv_mapping_ok java_tys obj_test fk_var M ->
    (* M respects S's equations *)
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* I is an instance presentation on S *)
    Spec.base_instance.inst_sch I = Spec.base_mapping.map_src M ->
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    (* Sigma's decider answers rightly *)
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec d ->
    (* the unit finishes *)
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I
    = Spec.sd_unit.sdu_ok o ->
    (* (1) the paper's validity *)
    Spec.base_transform_check.tf_respects_eqs Gen_eq_dec Sk_eq_dec
      (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
         (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
         Obj_eq_dec En1_eq_dec
         (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta o)) [])
      (Spec.sd_unit.sdu_out_trans o)
    /\
    (* (2) the transform checks *)
    (forall (TE IM OK OV NM RT : Type)
            (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
            (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
            (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
            (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
            (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
            (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
            (X : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
            (b : bool)
            (dp : Spec.base_decide.built V Ty En1 Sym Fk1 Att1
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen Sk Att2) Obj),
       (forall l r,
          Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk1_eq_dec Att1_eq_dec
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
            Obj_eq_dec En1_eq_dec
            (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta o)) [] l r ->
          Spec.base_transform_check.tfc_ask dp l r = Spec.base_decide.d_equal) ->
       Spec.base_transform_check.tf_check java_tys obj_test
         V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         Gen_eq_dec Sk_eq_dec
         (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
         (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
         Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
         X X b dp (Spec.sd_unit.sdu_out_trans o)
       = Spec.base_transform_check.tfk_eqs
           (if b then Spec.base_transform_check.tfc_types_only
            else Spec.base_transform_check.tfc_ok)).

(* The counit  sigma_M(delta_M(J)) -> J  is valid.
   For M a schema mapping S -> T that respects S's equations, JP a
   well-formed presentation on T,
   J's decider dJ and Sigma's decider d both answering rightly whenever
   built: when the counit computed from JP finishes with o (J's
   saturation and type algebra, Delta, Sigma, then the images all
   finished), its transform
     (1) respects every equation of its source (the presentation of
         sigma_M(delta_M(J)) that Sigma built): each translates to two
         terms provably equal in JP, with the literals the two terms
         hold declared (pu_eq_with, no further values);
     (2) passes tf_check, with the same written schema X on both sides,
         for every switch value b and every target decider dp that
         answers "equal" on each pair provably equal in JP, read as in
         (1): "ok" when b
         is false (CQL's default, dont_validate_unsafe = false), "types
         only" when b is true. *)
Definition sd_counit_valid : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dvJ : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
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
         (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    (* M is a schema mapping S -> T *)
    sdv_mapping_ok java_tys obj_test fk_var M ->
    (* M respects S's equations *)
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* JP is an instance presentation on T *)
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    (* J's decider and Sigma's decider answer rightly *)
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec d ->
    (* the counit finishes *)
    Spec.sd_counit.sd_counit_pres V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dvJ dJ fuelJ dv d fuel M JP
    = Spec.sd_counit.sdr_ok o ->
    (* (1) the paper's validity *)
    Spec.base_transform_check.tf_respects_eqs
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         En2_eq_dec JP [])
      (Spec.sd_counit.sdo_trans o)
    /\
    (* (2) the transform checks *)
    (forall (TE IM OK OV NM RT : Type)
            (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
            (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
            (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
            (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
            (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
            (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
            (X : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
            (b : bool)
            (dp : Spec.base_decide.built V Ty En2 Sym Fk2 Att2 Gen Sk Obj),
       (forall l r,
          Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
            En2_eq_dec JP [] l r ->
          Spec.base_transform_check.tfc_ask dp l r = Spec.base_decide.d_equal) ->
       Spec.base_transform_check.tf_check java_tys obj_test
         V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
         (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
         (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
         Gen_eq_dec Sk_eq_dec
         Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
         X X b dp (Spec.sd_counit.sdo_trans o)
       = Spec.base_transform_check.tfk_eqs
           (if b then Spec.base_transform_check.tfc_types_only
            else Spec.base_transform_check.tfc_ok)).
