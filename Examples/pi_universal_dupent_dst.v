(* pi-universal on a target schema that repeats an entity name. Closed proof that pi_universal is false.

   Input (dupent_dst):
     typeside Ty: Bool with constants tt, ff, no equations;
     S = { entities A };
     T = { entities A A; attributes w: A -> Bool }  (A listed twice;
         w is not hit by M);
     M: A |-> A;   I = { a1: A } on S;   J = { c: A } on T.
   java_tys = [], class listing jenum, deciders dIr / dYr (proved
   right), fuel 50, size 3, fk_var "v".

   What Coq computes (pi_universal_dupent_probe.v prints it):
     Pi_M(I) has two parts named A (one per copy), each with 4 rows
     (CQL: one entity A with 2 rows, w = tt or ff): y(A) lists the null
     ?0.w twice (once per copy of A), both free over {tt, ff}, so the
     rows are the 4 pairs [tt,tt] [tt,ff] [ff,tt] [ff,ff]. pu_part reads
     the first part. Delta_M(J) has generator A.0 and the null ?0.w
     listed twice (Delta keeps J's type algebra).
     h0 = {c -> (A,0)} and h1 = {c -> (A,1)} are both valid, and both
     flats are f{A.0 -> a1; ?0.w -> tt, ?0.w -> tt}: the attribute w of
     a Pi row is read from the first null entry, tt in rows 0 and 1.
     So clause 3 of pu_bijection fails.

   Every hypothesis of pi_universal is proved here, as in
   pi_universal_dupent_src.v. *)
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
Definition Sb : SCH := mk_sch Ty ["A"] [] [] [].
Definition Tb : SCH := mk_sch Ty ["A"; "A"] [] [("w", ("A", "Bool"))] [].
Definition Mb : MP := mk_map Sb Tb [("A", "A")] [] [].
Definition Ib : IP := mk_inst Sb [("a1", "A")] [] [].
Definition Jb : IP := mk_inst Tb [("c", "A")] [] [].

Definition ob : POUT := ltac:(let v := eval vm_compute in (pije [] jenum dIr dYr 50 3 Mb Ib) in
                              match v with pi_ok ?o => exact o end).
Definition JTb : TB := ltac:(let v := eval vm_compute in (saturate_inst sd sd sd dIr 50 Jb) in
                             match v with run_ok ?t => exact t end).
Definition JAb : TA := ltac:(let v := eval vm_compute in
                               (talg_of sd sd sd sd sd sd sd sd sd Tb (inst_collage Jb) JTb) in
                             match v with ta_ok ?a => exact a end).
Definition DJb : DOUT := ltac:(let v := eval vm_compute in
    (delta_inst string string string string string string string string string string string string
       sd sd sd sd sd sd sd sd sd sd sd sd Mb JTb JAb) in
  match v with dl_ok ?d => exact d end).

Definition h0 : pu_hom string string string TM := mk_pu_hom [("c", ("A", 0))] [].
Definition h1 : pu_hom string string string TM := mk_pu_hom [("c", ("A", 1))] [].
Definition fb := ltac:(let v := eval vm_compute in
    (pu_flat sd sd sd sd sd sd Ib ob JTb (dlo_pres DJb) h0) in
  match v with pu_ok ?f => exact f end).
Definition alpha0 := ltac:(let v := eval vm_compute in (pu_row sd ob ("A", 0)) in
                           match v with Some ?a => exact a end).
Definition alpha1 := ltac:(let v := eval vm_compute in (pu_row sd ob ("A", 1)) in
                           match v with Some ?a => exact a end).

(* What the proof uses, for reading. *)
Compute (map (fun P => (pp_en P, List.length (pp_elems P))) (po_parts ob)).
Compute (inst_gens (dlo_pres DJb), inst_sks (dlo_pres DJb)).
Compute (Spec.base_transform.tf_gens fb, Spec.base_transform.tf_sks fb).
Compute (match pu_flat sd sd sd sd sd sd Ib ob JTb (dlo_pres DJb) h1 with
         | pu_ok f => Some (Spec.base_transform.tf_gens f, Spec.base_transform.tf_sks f)
         | pu_fail _ => None end).

Ltac valid_h j alpha :=
  split; [|split];
  [ intros g t Hm; apply maps_to_in in Hm; simpl in Hm;
    destruct Hm as [Hm|[]]; injection Hm as <- <-;
    exists j, alpha; split; [reflexivity|vm_compute; reflexivity]
  | intros s ty Hm; apply maps_to_in in Hm; simpl in Hm; contradiction
  | intros e He; simpl in He; contradiction ].

Lemma dupent_dst_breaks : ~ pi_universal.
Proof.
  intro H.
  destruct (H string string string string string string string string string string
              string string string string string string string
              [] jtest2 jenum sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd "v"
              dIr dYr 50 3 Mb Ib ob dIr 50 Jb JTb JAb DJb) as [Hbij _].
  - exact enum_nil.
  - solve_setting.
  - solve_setting_J.
  - destruct Hbij as [_ [_ [Hinj _]]].
    destruct (Hinj h0 h1 fb fb) as [Hg _].
    + valid_h 0 alpha0.
    + valid_h 1 alpha1.
    + solve_run.
    + solve_run.
    + split.
      * intros g en Hm. apply maps_to_in in Hm. vm_compute in Hm.
        destruct Hm as [Hm|[]]; injection Hm as <- <-;
          exists (gen "a1"), (gen "a1");
          (split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]]);
          refl_eqI (@inr string string "A").
      * intros s ty Hm. apply maps_to_in in Hm. vm_compute in Hm.
        destruct Hm as [Hm|[Hm|[]]]; injection Hm as <- <-;
          exists (con "tt"), (con "tt");
          (split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]]);
          refl_eqI (@inl string string "Bool").
    + destruct (Hg "c" "A") as [r [E0 E1]].
      * exists [], []. split; [reflexivity|intros v []].
      * vm_compute in E0, E1. rewrite <- E0 in E1. discriminate E1.
Qed.

Print Assumptions dupent_dst_breaks.
Check (dupent_dst_breaks : ~ Spec.pi_universal.pi_universal).

(* A NoDup hypothesis on T's entity list would exclude
   this input; S's list is fine. *)
Lemma dupent_dst_not_nodup : ~ List.NoDup (sch_ens (map_dst Mb)).
Proof. intro N. apply nodup_strb_bad in N. vm_compute in N. discriminate N. Qed.
Lemma dupent_dst_src_nodup : List.NoDup (sch_ens (map_src Mb)).
Proof. apply nodup_strb_ok. vm_compute. reflexivity. Qed.
