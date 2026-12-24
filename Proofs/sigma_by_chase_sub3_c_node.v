(* sbc3_c_node (piece sigma-by-chase).
   The pushout's presentation holds J renamed into the C node, and names
   one entity per generator and one type per null.
   Plan: re-run srs_round_out but keep the diagram (ch_pushout_diagram
   with C node = ch_rename_pres inj_g inj_s (chi_pres J)); then
   colim_pres_gens_iff / sks_iff / eqs_iff.  The first three clauses need
   keys_agree of J's gens and nulls (from inst_check, by
   inst_check_correct_proof); the uniqueness clauses need nothing of J:
   first_keys makes the keys of a node's gens and the nodes unique. *)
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
  Spec.base_schema_check Proofs.rel_colimit Proofs.base_term
  Proofs.base_instance_check Proofs.sigma_by_chase_iface3.

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* ---- first_keys facts ---- *)
Lemma sc_fk_in {K X : Type} (dec : EqDec K) (l : list (K * X)) p :
  In p (first_keys dec l) -> In p l.
Proof.
  induction l as [|[k v] l IH]; cbn; intro H.
  - exact H.
  - destruct H as [H|H]; [left; exact H|right].
    apply filter_In in H as [H _]. exact (IH H).
Qed.

Lemma sc_nodup_ka {K X : Type} (m : list (K * X)) :
  NoDup (map fst m) -> keys_agree m.
Proof.
  induction m as [|[k0 v0] m IH]; intro HN.
  - exact (@Proofs.base_instance_check.ic_ka_nil K X).
  - cbn [map] in HN. inversion HN as [|? ? Hk0 HN']; subst.
    intros k v1 v2 H1 H2.
    assert (Hs : forall v, In (k, v) ((k0, v0) :: m) -> k = k0 /\ v = v0 \/ In (k, v) m)
      by (intros v [E|E]; [left; injection E as <- <-; split; reflexivity | right; exact E]).
    destruct (Hs _ H1) as [[E1 F1]|H1'], (Hs _ H2) as [[E2 F2]|H2'].
    + congruence.
    + exfalso. apply Hk0. rewrite <- E1. exact (in_map fst _ _ H2').
    + exfalso. apply Hk0. rewrite <- E2. exact (in_map fst _ _ H1').
    + exact (IH HN' k v1 v2 H1' H2').
Qed.

Lemma sc_fk_ka {K X : Type} (dec : EqDec K) (l : list (K * X)) :
  keys_agree (first_keys dec l).
Proof.
  apply sc_nodup_ka. exact (Proofs.rel_colimit.first_keys_nodup K X dec l).
Qed.

Lemma sc_ka_fk {K X : Type} (dec : EqDec K) (l : list (K * X)) p :
  keys_agree l -> In p l -> In p (first_keys dec l).
Proof.
  induction l as [|[k0 v0] l IH]; cbn; intros Hka Hp.
  - exact Hp.
  - destruct p as [k v]. destruct Hp as [E|Hp].
    + left. exact E.
    + destruct (dec k k0) as [e|n].
      * subst k0. left. f_equal.
        exact (eq_sym (Hka k v v0 (or_intror Hp) (or_introl eq_refl))).
      * right. apply filter_In. split.
        -- apply IH; [|exact Hp].
           intros a b c H1 H2. exact (Hka a b c (or_intror H1) (or_intror H2)).
        -- cbn. destruct (dec k k0) as [e|n']; [exfalso; exact (n e) | reflexivity].
Qed.

Lemma sc_ka_map {K K' X : Type} (f : K -> K') (l : list (K * X)) :
  (forall a b, f a = f b -> a = b) -> keys_agree l ->
  keys_agree (map (fun p => (f (fst p), snd p)) l).
Proof.
  intros Hinj Hka k v1 v2 H1 H2.
  apply in_map_iff in H1 as [[a x1] [E1 I1]].
  apply in_map_iff in H2 as [[b x2] [E2 I2]].
  cbn in E1, E2. injection E1 as E1 <-. injection E2 as E2 <-.
  assert (a = b) by (apply Hinj; congruence). subst b.
  exact (Hka a _ _ I1 I2).
Qed.

(* ---- renaming then tagging ---- *)
Lemma sc_rn_tag {V Ty Sym Fk Att G1 S1 G2 S2 Obj N : Type}
    (n : N) (fg : G1 -> G2) (fs : S1 -> S2)
    (w : term V Ty Sym Fk Att G1 S1 Obj) :
  tag_term n (ch_rename fg fs w)
  = ch_rename (fun g => (n, fg g)) (fun s => (n, fs s)) w.
Proof.
  revert w.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G1 S1 Obj _
            _ _ _ _ _ _ _).
  - intro x. reflexivity.
  - intros f args HF.
    change (t_sym f (map (ch_rename fg fs) args)) with (ch_rename fg fs (t_sym f args)) in *.
    unfold tag_term, ch_rename. cbn [term_fold].
    f_equal. rewrite map_map.
    apply map_ext_in. intros a Ha.
    rewrite Forall_forall in HF. specialize (HF a Ha).
    unfold tag_term, ch_rename in HF. exact HF.
  - intros a arg IH. unfold tag_term, ch_rename in *. cbn [term_fold]. f_equal. exact IH.
  - intros a arg IH. unfold tag_term, ch_rename in *. cbn [term_fold]. f_equal. exact IH.
  - intro g. reflexivity.
  - intro s. reflexivity.
  - intros o ty. reflexivity.
Qed.

(* ---- the round, keeping its diagram ---- *)
Ltac sc_dm H :=
  repeat (match type of H with
          | context [match ?x with _ => _ end] =>
              let E := fresh "E" in destruct x eqn:E
          end; try discriminate H).

Lemma sc_round_out {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (En_eq_dec : EqDec En)
    (Sym_eq_dec : EqDec Sym) (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    o d_co d_po fuel (C : constraints V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att G S Obj) ts J' u :
  ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec inj_g inj_s o d_co
    d_po fuel C I ts = inl (J', u) ->
  exists A B j k op,
    colimit ch_node_eq_dec ch_edge_eq_dec
      (ch_gen_eq_dec Gen_eq_dec V_eq_dec) (ch_sk_eq_dec Sk_eq_dec V_eq_dec)
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec o d_po fuel (cs_schema C)
      (ch_pushout_diagram A B (ch_rename_pres inj_g inj_s (chi_pres I)) j k)
      = cl_ok op /\
    chi_pres J' = cl_out_pres op.
Proof.
  intros H. unfold ch_round in H. cbv zeta in H. sc_dm H.
  injection H as <- _.
  do 5 eexists. split; [eassumption | reflexivity].
Qed.

Lemma sc_nodes_C {A : Type} (a b c : A) :
  In (chn_C, c) (first_keys ch_node_eq_dec [(chn_A, a); (chn_B, b); (chn_C, c)]).
Proof.
  apply (@Proofs.rel_colimit.first_keys_in ch_node A ch_node_eq_dec).
  - cbn. repeat constructor; cbn; intuition discriminate.
  - cbn. tauto.
Qed.

Theorem sbc3_c_node_proof : Proofs.sigma_by_chase_iface3.sbc3_c_node.
Proof.
  unfold Proofs.sigma_by_chase_iface3.sbc3_c_node.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx.
  destruct Hctx as (Hig & His & Hst & Htr & Hr & Hc).
  destruct Hst as (Hh & Hsch & Heds & Hsh0 & Hsat & _).
  destruct Hsat as (_ & Hchk & _).
  apply Proofs.base_instance_check.inst_check_correct_proof in Hchk.
  destruct Hchk as (Hkg & Hks & _).
  destruct (sc_round_out _ _ _ _ _ _ _ _ _ _ _ inj_g inj_s _ _ _ _ _ _ _ _ _ Hr)
    as (A & B & j & k & op & Hop & HJ').
  apply Proofs.rel_colimit.colimit_ok_iff_proof in Hop as (Hp & _ & _).
  rewrite HJ'.
  pose proof (Proofs.rel_colimit.colim_pres_gens_iff_proof) as Gi.
  pose proof (Proofs.rel_colimit.colim_pres_sks_iff_proof) as Si.
  pose proof (Proofs.rel_colimit.colim_pres_eqs_iff_proof) as Qi.
  unfold colim_pres_gens_iff in Gi. unfold colim_pres_sks_iff in Si.
  unfold colim_pres_eqs_iff in Qi.
  set (Ic := ch_rename_pres inj_g inj_s (chi_pres J)).
  assert (HC : In (chn_C, Ic) (first_keys ch_node_eq_dec
            (dg_insts (ch_pushout_diagram A B Ic j k)))).
  { cbn [ch_pushout_diagram dg_insts]. apply sc_nodes_C. }
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - intros g e Hge.
    refine (proj2 (Gi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp) _).
    exists Ic. split; [exact HC|].
    apply sc_ka_fk.
    + exact (sc_ka_map inj_g _ Hig Hkg).
    + unfold Ic, ch_rename_pres. cbn [inst_gens].
      apply in_map_iff. exists (g, e). split; [reflexivity | exact Hge].
  - intros s ty Hst.
    refine (proj2 (Si _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp) _).
    exists Ic. split; [exact HC|].
    apply sc_ka_fk.
    + exact (sc_ka_map inj_s _ His Hks).
    + unfold Ic, ch_rename_pres. cbn [inst_sks].
      apply in_map_iff. exists (s, ty). split; [reflexivity | exact Hst].
  - intros q Hq.
    refine (proj2 (Qi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp) _).
    left. exists chn_C, Ic, (Build_inst_eq (ch_rename inj_g inj_s (ieq_lhs q))
                                           (ch_rename inj_g inj_s (ieq_rhs q))).
    split; [exact HC|]. split.
    + unfold Ic, ch_rename_pres. cbn [inst_eqs]. apply in_map_iff.
      exists q. split; [reflexivity | exact Hq].
    + unfold tag_eq. cbn [ieq_lhs ieq_rhs].
      rewrite !sc_rn_tag. reflexivity.
  - intros [nn g0] e e' H1 H2.
    apply (proj1 (Gi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp)) in H1 as (I1 & N1 & G1).
    apply (proj1 (Gi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp)) in H2 as (I2 & N2 & G2).
    pose proof (sc_fk_ka ch_node_eq_dec _ nn I1 I2 N1 N2) as <-.
    exact (sc_fk_ka _ _ g0 e e' G1 G2).
  - intros [nn s0] ty ty' H1 H2.
    apply (proj1 (Si _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp)) in H1 as (I1 & N1 & G1).
    apply (proj1 (Si _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp)) in H2 as (I2 & N2 & G2).
    pose proof (sc_fk_ka ch_node_eq_dec _ nn I1 I2 N1 N2) as <-.
    exact (sc_fk_ka _ _ s0 ty ty' G1 G2).
Qed.

Print Assumptions sbc3_c_node_proof.
