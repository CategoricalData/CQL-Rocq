(* sbc3_declared (piece sigma-by-chase, piece sbc3_declared).
   The rules' literal equations o = o of J (sbc2_declared, in sbc2_stage_pre)
   are equations of the pushout J': the colimit's equations are the node
   equations tagged by their node (colim_pres_eqs_iff), the C node is J
   renamed by ch_rename_pres, and ch_rename / tag_term leave t_obj alone. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_saturate_correct Spec.base_instance_check
  Spec.base_schema_check Proofs.rel_colimit.
From CqlCoq Require Proofs.sigma_by_chase_iface3.

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* A node equation of a colimit's node is an equation of the colimit. *)
Lemma sbc3_colim_eq_node
  {V Ty En Sym Fk Att Gen Sk Obj N E : Type}
  (N_eq_dec : forall x y : N, {x = y} + {x <> y})
  (E_eq_dec : forall x y : E, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
  (dv : diverge_opts)
  (d : decider V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj
               (collage V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj))
  (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
  (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
  (op : colim_out V Ty En Sym Fk Att Gen Sk Obj N)
  (n : N) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
  (q0 : inst_eq V Ty Sym Fk Att Gen Sk Obj)
  (q : inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj) :
  colimit N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D
    = cl_ok op ->
  NoDup (map fst (dg_insts D)) ->
  In (n, I) (dg_insts D) ->
  In q0 (inst_eqs I) ->
  q = tag_eq n q0 ->
  In q (inst_eqs (cl_out_pres op)).
Proof.
  intros Hop Hnd Hn Hq0 Hq.
  destruct (proj1 (Proofs.rel_colimit.colimit_ok_iff_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hop) as [Hcp _].
  apply (proj2 (Proofs.rel_colimit.colim_pres_eqs_iff_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcp)).
  left. exists n, I, q0. split.
  - apply Proofs.rel_colimit.first_keys_in; assumption.
  - split; [assumption | exact Hq].
Qed.

Theorem sbc3_declared_proof : Proofs.sigma_by_chase_iface3.sbc3_declared.
Proof.
  unfold Proofs.sigma_by_chase_iface3.sbc3_declared.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' H.
  unfold Proofs.sigma_by_chase_iface3.sbc3_ctx in H.
  destruct H as [_ [_ [Hstage [_ [Hround _]]]]].
  unfold Proofs.sigma_by_chase_iface2.sbc2_stage_pre in Hstage.
  cbv zeta in Hstage.
  destruct Hstage as [_ [_ [_ [_ [_ [_ Hdecl]]]]]].
  unfold Proofs.sigma_by_chase_iface2.sbc2_declared in Hdecl.
  unfold Proofs.sigma_by_chase_iface2.sbc2_declared.
  intros o0 ty0 Hr.
  unfold ch_round in Hround.
  cbv zeta in Hround.
  repeat (match type of Hround with
          | context [match ?x with _ => _ end] =>
              let E := fresh "E" in destruct x eqn:E
          end; try discriminate Hround).
  injection Hround as <- _.
  match goal with H : _ = cl_ok _ |- _ => rename H into Hop end.
  cbn [chi_pres].
  eapply sbc3_colim_eq_node with (n := chn_C)
    (I := ch_rename_pres inj_g inj_s (chi_pres J))
    (q0 := Build_inst_eq (t_obj o0 ty0) (t_obj o0 ty0))
    (q := Build_inst_eq (t_obj o0 ty0) (t_obj o0 ty0));
    [exact Hop | | | |].
  - cbn. repeat constructor; cbn; intuition discriminate.
  - cbn. right. right. left. reflexivity.
  - unfold ch_rename_pres. cbn [inst_eqs].
    apply in_map_iff. exists (Build_inst_eq (t_obj o0 ty0) (t_obj o0 ty0)).
    split; [reflexivity | exact (Hdecl o0 ty0 Hr)].
  - reflexivity.
Qed.

Print Assumptions sbc3_declared_proof.
