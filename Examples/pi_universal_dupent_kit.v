(* Shared lemmas for the repeated-entity probes of piece pi-universal
. Not an example by itself; used by
   pi_universal_dupent_src.v and pi_universal_dupent_dst.v.
   - maps_to_in: maps_to l k v gives In (k, v) l.
   - enum_nil: pu_enum_complete holds when java_tys = [] (no type has a
     class, so the hypothesis asks nothing).
   - solve_setting_J: proves pu_setting_J on a concrete J with decider
     dIr (pi_fk_sound_kit), java_tys = [], when the runs finish.
   - refl_eqI: provable u = u in a theory where u has a sort.
   The setting of Pi (pu_setting_pi) is proved with pi_fk_sound_setting's
   solve_setting; the deciders' rightness is dIr_right, dYr_right there,
   from the proved auto_decider_right_proof. *)
From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide_sound
  Spec.pi_universal Examples.base_saturate_kit Examples.base_talg_kit Examples.pi_inst_kit
  Examples.pi_fk_sound_kit Examples.pi_fk_sound_setting.
From CqlCoq Require Proofs.base_instance_check.
Import ListNotations.
Open Scope string_scope.

Lemma maps_to_in {K X : Type} (l : list (K * X)) (k : K) (v : X) :
  maps_to l k v -> In (k, v) l.
Proof. intros [l1 [l2 [-> _]]]. apply in_or_app. right. left. reflexivity. Qed.

Lemma enum_nil : @pu_enum_complete string string string ([] : list (string * string)) jtest2 jenum.
Proof. intros ty c os o [l1 [l2 [H _]]]. destruct l1; discriminate H. Qed.

Ltac solve_setting_J :=
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _)))));
  [ reflexivity
  | apply (proj1 (Proofs.base_instance_check.inst_check_correct_proof string string string string string string string string string string [] jtest2 sd sd sd sd sd sd sd sd _)); vm_compute; reflexivity
  | exact dIr_right
  | solve_run | solve_run | solve_run ].

(* provable u = u (empty context) once u has sort s. *)
Ltac refl_eqI srt0 :=
  apply pv_refl with (s := srt0); [intros ? ? []| vm_compute; reflexivity].

Print Assumptions enum_nil.
