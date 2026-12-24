(* Examples for piece eval-id-law: which schemas
   of the case files (Examples/eval_id_law_eval_cases.v) meet the
   hypothesis Spec.base_schema_check.sch_wf.

   sch_wf is shown through the checker:
   Proofs.base_schema_check.sch_check_correct_proof gives
   sch_check... S = sch_ok <-> sch_wf... S. Cls = unit, java_tys = [],
   obj_test answers obj_ok (no Java types are used). *)
From Stdlib Require Import List String Bool PeanoNat ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_decide_auto
  Spec.rel_query Spec.eval_inst Spec.eval_coeval Spec.eval_id_law
  Spec.base_term_type
  Proofs.base_decide_sound Proofs.base_decide_auto
  Examples.base_saturate_kit Examples.base_talg_kit Examples.rel_query_kit
  Examples.eval_coeval_check_kit Examples.eval_coeval_kit Examples.eval_id_law_kit
  Examples.eval_id_law_ckit.
From CqlCoq Require Spec.base_schema_check Proofs.base_schema_check
  Examples.eval_id_law_eval_cases.
Import ListNotations.
Open Scope string_scope.

Module EC := Examples.eval_id_law_eval_cases.

Definition jt : list (string * unit) := [].
Definition ot : unit -> string -> obj_verdict := fun _ _ => obj_ok.

Definition wf (S : SCH) : Prop := Spec.base_schema_check.sch_wf jt ot S.

Ltac wf_yes S := exact (proj1 (Proofs.base_schema_check.sch_check_correct_proof
                 _ _ _ _ _ _ _ _ jt ot sd sd sd sd sd sd S) ltac:(vm_compute; reflexivity)).
Lemma nwf_of (S : SCH) :
  Spec.base_schema_check.sch_check jt ot sd sd sd sd sd sd S
    <> Spec.base_schema_check.sch_ok -> ~ wf S.
Proof.
  intros Hne Hwf. apply Hne.
  exact (proj2 (Proofs.base_schema_check.sch_check_correct_proof
                  _ _ _ _ _ _ _ _ jt ot sd sd sd sd sd sd S) Hwf).
Qed.

(* meet the hypothesis *)
Lemma wf_empty : wf EC.S_empty. Proof. wf_yes EC.S_empty. Qed.
Lemma wf_one : wf EC.S_one. Proof. wf_yes EC.S_one. Qed.
Lemma wf_xy : wf EC.S_xy. Proof. wf_yes EC.S_xy. Qed.
Lemma wf_s3 : wf EC.s3. Proof. wf_yes EC.s3. Qed.
Lemma wf_dup_en : wf EC.S_dup_en. Proof. wf_yes EC.S_dup_en. Qed.

(* no longer meet it *)
Lemma nwf_bad_fk : ~ wf EC.S_bad_fk. Proof. apply nwf_of. vm_compute. intro Hc. discriminate Hc. Qed.
Lemma nwf_bad_att : ~ wf EC.S_bad_att. Proof. apply nwf_of. vm_compute. intro Hc. discriminate Hc. Qed.
Lemma nwf_bad_tgt : ~ wf EC.S_bad_tgt. Proof. apply nwf_of. vm_compute. intro Hc. discriminate Hc. Qed.
Lemma nwf_bad_ty : ~ wf EC.S_bad_ty. Proof. apply nwf_of. vm_compute. intro Hc. discriminate Hc. Qed.
Lemma nwf_dup_fk : ~ wf EC.S_dup_fk. Proof. apply nwf_of. vm_compute. intro Hc. discriminate Hc. Qed.
Lemma nwf_dup_att : ~ wf EC.S_dup_att. Proof. apply nwf_of. vm_compute. intro Hc. discriminate Hc. Qed.

Print Assumptions wf_s3.
Print Assumptions nwf_dup_att.
