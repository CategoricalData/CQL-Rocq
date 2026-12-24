(* Attack, case 2 (eval-coeval-chain).
   A literal in an equation of IJ. Own.
   S = T = U = the empty schema over the empty typeside (e0_S), Q1 = Q2
   = the empty query (e0_Q). IJ on e0_S has no generators, no nulls and
   one equation  "1"@Int = "1"@String  between two literals (t_obj) of
   types the empty typeside does not declare.
   ccc_empty_ts constrains the schemas only; nothing in the statement
   asks IJ to be well formed. Saturation of IJ ignores the equation
   (has_type_type says a literal is type-sorted, so en_eqs_of_col drops
   it), but talg_of keeps it in JA, coeval_pres copies JA's equations
   into Pc and coeval_tables carries them into cv_out_talg o2, so P1
   has it too. Its two sides have different sorts (Int, String) in
   P1's collage, so it is not provable there, so no F with
   ccc_map_ok Pc P1 F exists: the conclusion is false while every
   hypothesis holds. *)
From Stdlib Require Import List String ZArith.
From CqlCoq Require Import Spec.base_instance Spec.rel_query Spec.eval_coeval_chain
  Examples.base_saturate_kit Examples.base_talg_kit Examples.rel_query_kit
  Examples.eval_coeval_kit Examples.eval_comp_law_data
  Examples.eval_coeval_chain_data Examples.eval_coeval_chain_kit
  Examples.eval_coeval_chain_mkit Examples.eval_coeval_chain_qdata.
From CqlCoq Require Spec.eval_query_check Examples.eval_query_check_kit.
Import ListNotations.
Open Scope string_scope.

Definition lit_J : IP := mk_inst e0_S [] [] [ieq (obj "1" "Int") (obj "1" "String")].

Eval vm_compute in counts (run_f 200 e0_Q e0_Q lit_J).
Eval vm_compute in show_chain (run_f 200 e0_Q e0_Q lit_J).
Eval vm_compute in (match run_f 200 e0_Q e0_Q lit_J with
                    | c_ok k => inl (k_JA k, inst_eqs (k_Pc k), inst_eqs (k_P1 k))
                    | c_stop w => inr w end).

(* Every hypothesis holds on this input. *)
Theorem lit_met :
  (exists k, run_f 200 e0_Q e0_Q lit_J = c_ok k) /\
  forall k, run_f 200 e0_Q e0_Q lit_J = c_ok k ->
    met_hyps nmx dmon 200 dv_def 200 0%Z false true dmonC
      (order2_of dmon 200 XU XU e0_Q lit_J) XU XU e0_Q e0_Q (k_Q k) lit_J
      (k_JT k) (k_JA k) (k_o2 k) (k_Pc k) (k_P1 k).
Proof.
  split;
  [apply is_ok_ex; vm_compute; reflexivity
  |intros k Hk; vm_compute in Hk; injection Hk as Hk; subst k;
   met_tac nmx_inj dmonC_right'].
Qed.

(* The conclusion is false on it. *)
Theorem lit_concl_false : forall k, run_f 200 e0_Q e0_Q lit_J = c_ok k ->
  ~ ccc_equiv sd sd sd sd sd GD KD GD KD2 sd sd (k_Pc k) (k_P1 k).
Proof.
  intros k Hk; vm_compute in Hk; injection Hk as Hk; subst k; cbn [k_Pc k_P1].
  intros (F & B & (HF1 & HF2) & _).
  destruct (HF2 _ (or_introl eq_refl)) as (l & r & Hl & Hr & Hp).
  vm_compute in Hl, Hr. injection Hl as <-. injection Hr as <-.
  unfold Spec.base_saturate_correct.pres_provable in Hp.
  destruct (Proofs.base_decide_sound.provable_well_sorted_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp) as (_ & s & E1 & E2).
  vm_compute in E1, E2. congruence.
Qed.

(* The counterexample: the proposition is false. *)
Theorem coeval_chain_equiv_false : ~ coeval_chain_equiv.
Proof.
  intro H.
  destruct lit_met as ((k & Hk) & Hm).
  exact (lit_concl_false k Hk (met_feeds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H (Hm k Hk))).
Qed.

Print Assumptions lit_met.
Print Assumptions lit_concl_false.
Print Assumptions coeval_chain_equiv_false.

(* Variants (computed, not proofs).
   lit2_J: two different literals of one type, "1"@Int = "2"@Int. The
   equation is symmetric in Pc and P1 (an axiom of both), so the
   kit's judge finds F and B. *)
Definition lit2_J : IP := mk_inst e0_S [] [] [ieq (obj "1" "Int") (obj "2" "Int")].
Eval vm_compute in (counts (run_f 200 e0_Q e0_Q lit2_J), judge_ok_b 200 (run_f 200 e0_Q e0_Q lit2_J)).

(* lit_J with non-empty queries and a row: one_Q twice, J = one row
   a1 at a plus the literal equation. Same break shape. *)
Definition lit3_J : IP := mk_inst one_S [("a1", "a")] [] [ieq (obj "1" "Int") (obj "1" "String")].
Eval vm_compute in (counts (run_f 200 one_Q one_Q lit3_J), judge_ok_b 200 (run_f 200 one_Q one_Q lit3_J)).

(* A literal in a WHERE of Q2: refused by the query check
   (the literal's type is not declared in the empty typeside), so
   ccc_query_ok excludes it. *)
Definition lw_Q2 : QRY := Build_query il_T il_U
  [("u0", blk [ent "x" "t0"] [(obj "1" "Int", obj "1" "Int")])] [] [].
Eval vm_compute in Spec.eval_query_check.eval_query_check
  Examples.eval_query_check_kit.sjt Examples.eval_query_check_kit.sjt
  Examples.eval_query_check_kit.otest sd sd sd sd sd sd sd sd sd dq_of qf_def fkdv false lw_Q2.
