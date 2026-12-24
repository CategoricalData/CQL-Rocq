(* Shared lemmas for the closed proofs of piece pi-fk-sound's examples
: the deciders dIr and dYr of pi_fk_sound_kit
   answer rightly in the sense of pu_decider_right when java_tys = []
   (no external value is accepted, so js is empty and pi_declare Z []
   is Z), from the proved auto_decider_right_proof; and a tactic that
   proves the whole setting pu_setting_pi on a concrete input. *)
From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_collage
  Spec.base_talg Spec.base_decide_auto Spec.pi_inst Spec.pi_universal
  Examples.base_saturate_kit Examples.base_talg_kit Examples.delta_inst_kit
  Examples.pi_inst_kit Examples.pi_fk_sound_kit.
From CqlCoq Require Proofs.base_decide_auto Proofs.base_schema_check
  Proofs.base_mapping_check Proofs.base_instance_check.
Import ListNotations.
Open Scope string_scope.

Lemma declare_nil {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Z : collage V Ty En Sym Fk Att Gen Sk Obj) : pi_declare Z [] = Z.
Proof. destruct Z. unfold pi_declare. simpl. rewrite app_nil_r. reflexivity. Qed.

(* With java_tys = [] the list js of accepted values is empty. *)
Lemma js_nil (js : list (string * string)) (sorts : list string) :
  (forall p, In p js -> pu_obj_accepted ([] : list (string * string)) jtest2 sd sorts p = true) ->
  js = [].
Proof.
  destruct js as [|p js]; [reflexivity|]. intro H.
  specialize (H p (or_introl eq_refl)). unfold pu_obj_accepted in H. simpl in H.
  rewrite andb_false_r in H. discriminate H.
Qed.

Lemma dIr_right : pu_decider_right [] jtest2 sd sd sd sd sd sd sd sd sd dIr.
Proof.
  intros fuel Z q js Hb Hjs. rewrite (js_nil js _ Hjs), declare_nil.
  exact (Proofs.base_decide_auto.auto_decider_right_proof
           string string string string string string string string string
           sd sd sd sd sd sd sd sd sd fuel (col_to_kb Z) q Hb).
Qed.

Lemma dYr_right : pu_decider_right [] jtest2 sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd dYr.
Proof.
  intros fuel Z q js Hb Hjs. rewrite (js_nil js _ Hjs), declare_nil.
  exact (Proofs.base_decide_auto.auto_decider_right_proof
           string string string string string string unit Empty_set string
           sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd fuel (col_to_kb Z) q Hb).
Qed.

Ltac solve_run := match goal with |- ?l = _ =>
  let v := eval vm_compute in l in exact ((eq_refl v) <: l = v) end.

(* pu_setting_pi on a concrete input with deciders dIr, dYr, java [],
   when S has no equations and every check accepts. *)
Ltac solve_setting :=
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))));
  [ apply (proj1 (Proofs.base_schema_check.sch_check_correct_proof string string string string string string string string [] jtest2 sd sd sd sd sd sd _)); vm_compute; reflexivity
  | apply (proj1 (Proofs.base_schema_check.sch_check_correct_proof string string string string string string string string [] jtest2 sd sd sd sd sd sd _)); vm_compute; reflexivity
  | reflexivity
  | apply (proj1 (Proofs.base_mapping_check.map_check_correct_proof string string string string string string string string string string string [] jtest2 "v" sd sd sd sd sd sd sd sd sd sd _)); vm_compute; reflexivity
  | intros e He; simpl in He; contradiction
  | reflexivity
  | apply (proj1 (Proofs.base_instance_check.inst_check_correct_proof string string string string string string string string string string [] jtest2 sd sd sd sd sd sd sd sd _)); vm_compute; reflexivity
  | exact dIr_right
  | exact dYr_right
  | vm_compute; reflexivity ].

Print Assumptions dIr_right.
Print Assumptions dYr_right.
