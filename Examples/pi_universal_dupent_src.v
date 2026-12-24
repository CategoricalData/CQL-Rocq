(* pi-universal on a source schema that repeats an entity name. Closed proof that pi_universal is false.

   Input (dupent_src):
     typeside Ty: Bool with constants tt, ff, no equations;
     S = { entities A A }   (the entity name A listed twice);
     T = { entities A };   M: A |-> A;
     I = { a1 a2: A } on S;   J = { c: A } on T.
   java_tys = [], class listing jenum, deciders dIr / dYr (the project's
   auto decider, proved right), fuel 50, size 3, fk_var "v".

   What Coq computes (pi_universal_dupent_probe.v prints it):
     Pi_M(I) has one part A with 4 rows (CQL: 2), the assignments of the
     two copies of A's generator A.0: [a1,a1] [a1,a2] [a2,a1] [a2,a2].
     Delta_M(J) has generator A.0 listed twice.
     h0 = {c -> (A,0)} and h1 = {c -> (A,1)} are both valid, and both
     flats are f{A.0 -> a1, A.0 -> a1}: the flat reads the first entry
     for the generator (A, xg) of Delta_M(y(A)), which is a1 in rows 0
     and 1. So clause 3 of pu_bijection (equal flats come from equal h)
     fails: the flats are the same, the rows (A,0) and (A,1) are not.

   Every hypothesis of pi_universal is proved here, not assumed:
   pu_enum_complete (enum_nil), pu_setting_pi (solve_setting: the
   checkers sch_check/map_check/inst_check through their correctness
   proofs; deciders through auto_decider_right_proof; pi_inst = pi_ok
   by computation), pu_setting_J (solve_setting_J). *)
From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_decide_sound Spec.delta_inst Spec.pi_inst Spec.pi_universal
  Examples.base_saturate_kit Examples.base_talg_kit Examples.delta_inst_kit
  Examples.pi_inst_kit Examples.pi_fk_sound_kit Examples.pi_fk_sound_setting
  Examples.pi_universal_dupent_kit.
Import ListNotations.
Open Scope string_scope.

Definition Ty : TS := mk_ts ["Bool"] [("tt", ([], "Bool")); ("ff", ([], "Bool"))] [].
Definition Sa : SCH := mk_sch Ty ["A"; "A"] [] [] [].
Definition Ta : SCH := mk_sch Ty ["A"] [] [] [].
Definition Ma : MP := mk_map Sa Ta [("A", "A")] [] [].
Definition Ia : IP := mk_inst Sa [("a1", "A"); ("a2", "A")] [] [].
Definition Ja : IP := mk_inst Ta [("c", "A")] [] [].

Definition oa : POUT := ltac:(let v := eval vm_compute in (pije [] jenum dIr dYr 50 3 Ma Ia) in
                              match v with pi_ok ?o => exact o end).
Definition JTa : TB := ltac:(let v := eval vm_compute in (saturate_inst sd sd sd dIr 50 Ja) in
                             match v with run_ok ?t => exact t end).
Definition JAa : TA := ltac:(let v := eval vm_compute in
                               (talg_of sd sd sd sd sd sd sd sd sd Ta (inst_collage Ja) JTa) in
                             match v with ta_ok ?a => exact a end).
Definition DJa : DOUT := ltac:(let v := eval vm_compute in
    (delta_inst string string string string string string string string string string string string
       sd sd sd sd sd sd sd sd sd sd sd sd Ma JTa JAa) in
  match v with dl_ok ?d => exact d end).

Definition h0 : pu_hom string string string TM := mk_pu_hom [("c", ("A", 0))] [].
Definition h1 : pu_hom string string string TM := mk_pu_hom [("c", ("A", 1))] [].
Definition fa := ltac:(let v := eval vm_compute in
    (pu_flat sd sd sd sd sd sd Ia oa JTa (dlo_pres DJa) h0) in
  match v with pu_ok ?f => exact f end).
Definition alpha0 := ltac:(let v := eval vm_compute in (pu_row sd oa ("A", 0)) in
                           match v with Some ?a => exact a end).
Definition alpha1 := ltac:(let v := eval vm_compute in (pu_row sd oa ("A", 1)) in
                           match v with Some ?a => exact a end).

(* What the proof uses, for reading. *)
Compute (List.length (match pu_part sd oa "A" with Some P => pp_elems P | None => [] end)).
Compute inst_gens (dlo_pres DJa).
Compute (Spec.base_transform.tf_gens fa).
Compute (pu_flat sd sd sd sd sd sd Ia oa JTa (dlo_pres DJa) h1).

Ltac valid_h j alpha :=
  split; [|split];
  [ intros g t Hm; apply maps_to_in in Hm; simpl in Hm;
    destruct Hm as [Hm|[]]; injection Hm as <- <-;
    exists j, alpha; split; [reflexivity|vm_compute; reflexivity]
  | intros s ty Hm; apply maps_to_in in Hm; simpl in Hm; contradiction
  | intros e He; simpl in He; contradiction ].

Lemma dupent_src_breaks : ~ pi_universal.
Proof.
  intro H.
  destruct (H string string string string string string string string string string
              string string string string string string string
              [] jtest2 jenum sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd "v"
              dIr dYr 50 3 Ma Ia oa dIr 50 Ja JTa JAa DJa) as [Hbij _].
  - exact enum_nil.
  - solve_setting.
  - solve_setting_J.
  - destruct Hbij as [_ [_ [Hinj _]]].
    destruct (Hinj h0 h1 fa fa) as [Hg _].
    + valid_h 0 alpha0.
    + valid_h 1 alpha1.
    + solve_run.
    + solve_run.
    + split.
      * intros g en Hm. apply maps_to_in in Hm. vm_compute in Hm.
        destruct Hm as [Hm|[Hm|[]]]; injection Hm as <- <-;
          exists (gen "a1"), (gen "a1");
          (split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]]);
          refl_eqI (@inr string string "A").
      * intros s ty Hm. apply maps_to_in in Hm. vm_compute in Hm. contradiction.
    + destruct (Hg "c" "A") as [r [E0 E1]].
      * exists [], []. split; [reflexivity|intros v []].
      * vm_compute in E0, E1. rewrite <- E0 in E1. discriminate E1.
Qed.

Print Assumptions dupent_src_breaks.
Check (dupent_src_breaks : ~ Spec.pi_universal.pi_universal).

(* A NoDup hypothesis on S's entity list (as in pi-fk-sound
   and pi-functor) would exclude this input; T's list is fine. *)
Lemma dupent_src_not_nodup : ~ List.NoDup (sch_ens (map_src Ma)).
Proof. intro N. apply nodup_strb_bad in N. vm_compute in N. discriminate N. Qed.
Lemma dupent_src_dst_nodup : List.NoDup (sch_ens (map_dst Ma)).
Proof. apply nodup_strb_ok. vm_compute. reflexivity. Qed.
