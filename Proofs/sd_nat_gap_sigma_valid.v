(* sd-natural, gap G3 (Proofs.sd_gaps.sdg_sigma_valid): REFUTED, not proved
.  sdng3_not_sigma_valid: ~ sdg_sigma_valid,
   closed under the global context.

   Counterexample: typeside {String}, no symbols or equations.
   S = {A; att: A -> String}, T = {B}, M: A |-> B, att |-> lambda v:B. "five"
   (an external value). I1 = {a: A; null n: String}, I2 = {b: A},
   h: a |-> b, n |-> b.att.  Every hypothesis holds; Sigma(h) sends n to
   the literal "five", but Sigma(I2) has no equations, so col_to_kb gives
   "five" no symbol entry (kb_obj_entries only lists literals occurring in
   equations), sort_of returns None and the labelled-null conjunct of
   sdn_tf_valid fails. *)
From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_transform Spec.base_saturate_correct
  Spec.base_decide_sound Spec.base_mapping_check Spec.base_instance_check Spec.sigma_trans Spec.sd_natural.
From CqlCoq Require Import Examples.sd_natural_kit.
From CqlCoq Require Proofs.sd_gaps.
Import ListNotations.
Open Scope string_scope.

Definition sdng3_java : list (string * string) := [("String", "java.lang.String")].
Definition sdng3_Ty : TS := mk_ts ["String"] [] [].
Definition sdng3_S : SCH := mk_sch sdng3_Ty ["A"] [] [attd "att" "A" "String"] [].
Definition sdng3_T : SCH := mk_sch sdng3_Ty ["B"] [] [] [].
Definition sdng3_lit : STM := t_obj _ _ _ _ _ _ _ _ "five" "String".
Definition sdng3_M : MAP :=
  mk_map sdng3_S sdng3_T [("A", "B")] [] [(("A", "att"), lam "v" "B" sdng3_lit)].
Definition sdng3_I1 : IP := mk_inst sdng3_S [("a", "A")] [("n", "String")] [].
Definition sdng3_I2 : IP := mk_inst sdng3_S [("b", "A")] [] [].
Definition sdng3_h : TF :=
  mk_tf sdng3_I1 sdng3_I2 [("a", gn "b")] [("n", at_ ("A", "att") (gn "b"))].

Lemma sdng3_map_ok : sdn_mapping_ok sdng3_java jtest "v" sdng3_M.
Proof. sdn_map_ok_by_check. Qed.
Lemma sdng3_respects :
  sdn_mapping_respects string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec pair_dec pair_dec string_dec sdng3_M.
Proof. sdn_respects_by_auto. Qed.
Lemma sdng3_src : sdn_inst_on sdng3_java jtest (map_src sdng3_M) (tf_src sdng3_h).
Proof. sdn_inst_on_by_check. Qed.
Lemma sdng3_dst : sdn_inst_on sdng3_java jtest (map_src sdng3_M) (tf_dst sdng3_h).
Proof. sdn_inst_on_by_check. Qed.
Lemma sdng3_tf : sdn_tf_valid string_dec string_dec string_dec pair_dec pair_dec
    string_dec string_dec string_dec string_dec string_dec string_dec sdng3_h.
Proof. tf_valid_by_check. Qed.
Lemma sdng3_runs : exists s, stt dv_def dauto 200 dv_def dauto 200 sdng3_M sdng3_h = str_ok s.
Proof. vm_compute. eexists. reflexivity. Qed.

Lemma sdng3_not_sigma_valid : ~ Proofs.sd_gaps.sdg_sigma_valid.
Proof.
  intro G.
  destruct sdng3_runs as [s Hs].
  pose proof (G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                string_dec string_dec string_dec string_dec pair_dec pair_dec
                string_dec pair_dec pair_dec string_dec string_dec string_dec
                string_dec string_dec sdng3_java jtest "v"
                dv_def dauto 200 dv_def dauto 200 sdng3_M sdng3_h s
                sdng3_map_ok sdng3_respects sdng3_src sdng3_dst sdng3_tf
                dauto_sdn_right dauto_sdn_right Hs) as H.
  assert (Hs' := Hs). vm_compute in Hs'. injection Hs' as Es. subst s.
  unfold sdn_tf_valid in H. cbv zeta in H.
  destruct H as [_ [_ [_ [Hk _]]]].
  specialize (Hk "n" "String" (t_obj _ _ _ _ _ _ _ _ "five" "String")).
  assert (Hm : Spec.base_term_type.maps_to [("n", "String")] "n" "String").
  { exists [], []. split; [reflexivity|]. intros v Hin. destruct Hin. }
  specialize (Hk Hm eq_refl).
  vm_compute in Hk. discriminate Hk.
Qed.

