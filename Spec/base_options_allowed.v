(* Piece base-options-allowed: an expression refuses an option it does
   not allow ("Option not allowed").
   Here: the expressions whose options this engine models (mappings,
   instances, transforms, schemas, typesides: the classes of CQL's
   MapExpRaw, MapExpId, MapExpComp, MapExpVar, InstExpSigma, InstExpDelta,
   InstExpPi, InstExpRaw, InstExpVar, TransExpSigmaDeltaUnit,
   TransExpSigmaDeltaCounit, TransExpSigma, TransExpPi, TransExpDelta,
   TransExpRaw, TransExpId, TransExpCompose, SchExpRaw, TyExpRaw), each
   with the option blocks its grammar lets one write on it; the block
   each one's options() hands to the check; each one's allowed set
   (Exp.allowedOptions: four names every expression allows, then the
   class's own allowedOptions(set)); and CqlTyping's check: for each
   top-level declaration in program order, every key of the block
   options() returns must be in the expression's allowed set, else the
   program is refused, naming the declaration and the first such key.
   Not here: option values (piece base-option-values; this file reads
   keys only), the parser's refusal of a block with two distinct values
   for one key (base_option_values.ov_own_parse, which comes first), the
   typing of each declaration that CqlTyping does right after that
   declaration's option check, sub-expressions (CqlTyping checks
   declarations only), and the program's top-level block (not an
   expression; not checked).
   Sources: CqlTyping, Exp,
   CqlOptions, CombinatorParser, Util.toMapSafely, Program, the
   expression classes listed above, CQL's tests of the refusal.*)

From Stdlib Require Import List String Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_mapping_eqs Spec.base_option_values.

Open Scope string_scope.
(* list_scope opened last: ++ below is list append, not string append. *)
Open Scope list_scope.

(* ------------------------------------------------------------------ *)
(* Expressions, with the option blocks written on them.                *)
(* ------------------------------------------------------------------ *)

(* One constructor per class.  Each block is the list of entries written
   between `options` and the end of the block (Spec.base_mapping_eqs.
   opt_block); a block not written is [] (CQL: `.optional()` with
   `x == null ? new HashMap():...` or `Collections.emptyList()`).
   Sub-expressions (the F and I of sigma F I, and so on) are not carried:
   CqlTyping never looks at them.  Grammar: CombinatorParser. *)
Inductive oa_expr : Type :=
(* mappings *)
| oe_map_raw (b : Spec.base_mapping_eqs.opt_block)        (* literal: S -> T {... options... } *)
| oe_map_id                         (* identity S, include S T: MapExpId *)
| oe_map_comp                       (* [ F; G ] *)
| oe_map_var                        (* a mapping written as a name *)
(* instances *)
| oe_inst_sigma (b : Spec.base_mapping_eqs.opt_block)     (* sigma F I { options... } *)
| oe_inst_delta                     (* delta F I: no block in its grammar *)
| oe_inst_pi (b : Spec.base_mapping_eqs.opt_block)        (* pi F I { options... } *)
| oe_inst_raw (b : Spec.base_mapping_eqs.opt_block)       (* instance literal *)
| oe_inst_var                       (* an instance written as a name *)
(* transforms *)
| oe_trans_unit (b1 b2 : Spec.base_mapping_eqs.opt_block)   (* unit F I {b1} {b2} *)
| oe_trans_counit (b1 b2 : Spec.base_mapping_eqs.opt_block) (* counit F I {b1} {b2} *)
| oe_trans_sigma (b1 b2 : Spec.base_mapping_eqs.opt_block)  (* sigma F t {b1} {b2} *)
| oe_trans_pi (b1 b2 : Spec.base_mapping_eqs.opt_block)     (* pi F t {b1} {b2} *)
| oe_trans_delta                      (* delta F t: no block *)
| oe_trans_raw (b : Spec.base_mapping_eqs.opt_block)        (* transform literal *)
| oe_trans_id                         (* TransExpId *)
| oe_trans_compose                    (* TransExpCompose *)
(* schemas and typesides *)
| oe_sch_raw (b : Spec.base_mapping_eqs.opt_block)        (* schema literal *)
| oe_ty_raw (b : Spec.base_mapping_eqs.opt_block).        (* typeside literal *)

(* The block e.options() returns, the one CqlTyping checks.
   - unit, counit: only the first block is passed to the constructor
     (new TransExpSigmaDeltaUnit(x.b, x.c,... x.d...)); the second,
     x.e, is dropped by the parser.
   - transform sigma and pi: both blocks are stored (options1, options2)
     but options() returns Collections.emptyMap().
   - the classes with no block return Collections.emptyMap(). *)
Definition oa_options (e : oa_expr) : Spec.base_mapping_eqs.opt_block :=
  match e with
  | oe_map_raw b => b
  | oe_inst_sigma b => b
  | oe_inst_pi b => b
  | oe_inst_raw b => b
  | oe_trans_unit b1 _ => b1
  | oe_trans_counit b1 _ => b1
  | oe_trans_raw b => b
  | oe_sch_raw b => b
  | oe_ty_raw b => b
  | oe_trans_sigma _ _ => []
  | oe_trans_pi _ _ => []
  | oe_map_id | oe_map_comp | oe_map_var
  | oe_inst_delta | oe_inst_var
  | oe_trans_delta | oe_trans_id | oe_trans_compose => []
  end.

(* ------------------------------------------------------------------ *)
(* Allowed sets.                                                       *)
(* ------------------------------------------------------------------ *)

(* Exp.allowedOptions() adds these four first, for every expression. *)
Definition oa_base_options : list string :=
  [ "always_reload"; "timeout"; "num_threads"; "talg_reduction" ].

(* CqlOptions.proverOptionNames(), in the order of the source. *)
Definition oa_prover_options : list string :=
  [ "prover_simplify_max"; "allow_empty_sorts_unsafe"; "maedmax_path";
    "program_allow_nonconfluence_unsafe";
    "program_allow_nontermination_unsafe"; "completion_precedence";
    "completion_sort"; "completion_compose"; "e_use_auto"; "egglog_path";
    "egglog_bound"; "completion_filter_subsumed";
    "completion_syntactic_ac"; "completion_unfailing";
    "dont_verify_is_appropriate_for_prover_unsafe"; "prover";
    "second_prover"; "e_path"; "vampire_path";
    "triviality_check_best_effort"; "use_egglog_for_chase";
    "egglog_allow_exists_without_unique" ].

(* The eleven names InstExpPi.allowedOptions and TransExpPi.allowedOptions
   both add first, in the order of the source. *)
Definition oa_pi_eval_options : list string :=
  [ "eval_max_temp_size"; "eval_reorder_joins"; "eval_max_plan_depth";
    "eval_join_selectivity"; "eval_use_indices"; "eval_use_sql_above";
    "eval_approx_sql_unsafe"; "eval_sql_persistent_indices";
    "query_remove_redundancy"; "varchar_length"; "start_ids_at" ].

(* The names the class's own allowedOptions(set) adds, in the order of
   the source.  None: the sources used here do not give the class's
   allowedOptions (InstExpVar; only its options(), the empty map, is
   given, so the check never consults its set). *)
Definition oa_own_allowed (e : oa_expr) : option (list string) :=
  match e with
  | oe_map_raw _ => Some [ "dont_validate_unsafe" ]
  | oe_map_id | oe_map_comp | oe_map_var => Some []
  | oe_inst_sigma _ =>
      Some ([ "require_consistency"; "allow_java_eqs_unsafe" ]
            ++ oa_prover_options)
  | oe_inst_delta => Some []
  | oe_inst_pi _ => Some (oa_pi_eval_options ++ oa_prover_options)
  | oe_inst_raw _ =>
      Some ([ "interpret_as_algebra"; "import_dont_check_closure_unsafe";
              "diverge_limit"; "diverge_warn"; "require_consistency";
              "allow_java_eqs_unsafe" ] ++ oa_prover_options)
  | oe_inst_var => None
  | oe_trans_unit _ _ | oe_trans_counit _ _ | oe_trans_sigma _ _ =>
      Some ([ "require_consistency"; "allow_java_eqs_unsafe" ]
            ++ oa_prover_options)
  | oe_trans_pi _ _ =>
      Some (oa_pi_eval_options
            ++ [ "require_consistency"; "allow_java_eqs_unsafe" ]
            ++ oa_prover_options)
  | oe_trans_delta | oe_trans_id | oe_trans_compose => Some []
  | oe_trans_raw _ => Some [ "dont_validate_unsafe" ]
  | oe_sch_raw _ =>
      Some ([ "allow_java_eqs_unsafe" ] ++ oa_prover_options)
  | oe_ty_raw _ =>
      Some ([ "allow_java_eqs_unsafe" ] ++ oa_prover_options
            ++ [ "graal_language" ])
  end.

(* e.allowedOptions(): the four base names, then the class's own. *)
Definition oa_allowed (e : oa_expr) : option (list string) :=
  match oa_own_allowed e with
  | Some l => Some (oa_base_options ++ l)
  | None => None
  end.

(* The set as a list, [] where it is not given (never consulted there,
   since that expression's options() is empty). *)
Definition oa_allowed_list (e : oa_expr) : list string :=
  match oa_allowed e with
  | Some l => l
  | None => []
  end.

(* allowedOptions().contains(CqlOption.valueOf(k)), on the key's text. *)
Definition oa_allows (e : oa_expr) (k : string) : bool :=
  existsb (String.eqb k) (oa_allowed_list e).

(* ------------------------------------------------------------------ *)
(* The check.  CQL: CqlTyping(prog, false), the option loop.            *)
(* ------------------------------------------------------------------ *)

(* The refusal: the declaration's name (LineException's decl), the key
   ("Option not allowed: key"), and the allowed set ("Allowed:...";
   here in the order of oa_allowed, see statement.md). *)
Inductive oa_error : Type :=
| oae_not_allowed (decl key : string) (allowed : list string).

(* The first key of a block, in written order, that e does not allow. *)
Fixpoint oa_first_bad (e : oa_expr) (b : Spec.base_mapping_eqs.opt_block) : option string :=
  match b with
  | [] => None
  | (k, _) :: b' => if oa_allows e k then oa_first_bad e b' else Some k
  end.

(* One declaration `name = e`: None, it passes; Some err, refused. *)
Definition oa_check_decl (name : string) (e : oa_expr) : option oa_error :=
  match oa_first_bad e (oa_options e) with
  | Some k => Some (oae_not_allowed name k (oa_allowed_list e))
  | None => None
  end.

(* A program's top-level declarations, in prog.order, each with its
   name: the option check alone, the first refusal met.  (CqlTyping
   types each declaration right after its option check; a caller that
   models typing composes oa_check_decl with it, declaration by
   declaration.) *)
Fixpoint oa_check_program (p : list (string * oa_expr)) : option oa_error :=
  match p with
  | [] => None
  | (name, e) :: p' =>
      match oa_check_decl name e with
      | Some err => Some err
      | None => oa_check_program p'
      end
  end.

(* ------------------------------------------------------------------ *)
(* Propositions.                                                       *)
(* ------------------------------------------------------------------ *)

(* A program passes exactly when every key of every declaration's
   checked block is allowed by that declaration's expression. *)
Definition oa_check_program_ok_iff : Prop :=
  forall p : list (string * oa_expr),
    oa_check_program p = None <->
    (forall name e, In (name, e) p ->
       forall k v, In (k, v) (oa_options e) -> oa_allows e k = true).

(* A refusal names the first declaration, in program order, with a
   key it does not allow, and the first such key in its block in
   written order, with that expression's allowed set. *)
Definition oa_check_program_first : Prop :=
  forall p name k l,
    oa_check_program p = Some (oae_not_allowed name k l) ->
    exists pre e post bpre v bpost,
      p = pre ++ (name, e) :: post /\
      (forall n' e', In (n', e') pre -> oa_check_decl n' e' = None) /\
      oa_options e = bpre ++ (k, v) :: bpost /\
      (forall k' v', In (k', v') bpre -> oa_allows e k' = true) /\
      oa_allows e k = false /\
      l = oa_allowed_list e.

(* Every allowed set holds names of options only (each is one of the
   106 names of Spec.base_option_values.ov_option_types), with no name
   twice (CQL's set is a THashSet). *)
Definition oa_allowed_known : Prop :=
  forall e l, oa_allowed e = Some l ->
    NoDup l /\
    forall k, In k l -> Spec.base_option_values.ov_type_of k <> None.

(* Blocks the check never sees: both blocks of a transform sigma or pi,
   and the second block of a unit or a counit. *)
Definition oa_unchecked_blocks : Prop :=
  forall name b1 b2 b2',
    oa_check_decl name (oe_trans_sigma b1 b2) = None /\
    oa_check_decl name (oe_trans_pi b1 b2) = None /\
    oa_check_decl name (oe_trans_unit b1 b2)
      = oa_check_decl name (oe_trans_unit b1 b2') /\
    oa_check_decl name (oe_trans_counit b1 b2)
      = oa_check_decl name (oe_trans_counit b1 b2').
