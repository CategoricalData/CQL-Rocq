(* Helper for piece pi-fk-sound: two rows of one part of a
   finished Pi with the same assignment, whose free-null images are
   provably equal in I (pu_eqI) to one common value each, are the same
   row. The argument is the one of Proofs.pi_nodup_unique_match's
   pi_nodup_index_proof (rows distinct, listed values distinct, a right
   decider), with provable equality in place of the decider's d_equal.
   All Qed, no axioms. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_term_type Spec.pi_repr Spec.delta_inst Spec.pi_inst
  Spec.base_transform Spec.pi_universal.
From CqlCoq Require Proofs.pi_inst Proofs.pi_nodup_unique_match.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct Spec.base_sig
  Spec.declare_monotone Spec.pi_values_sorted Spec.pi_values_distinct
  Spec.pu_eq_with_trans.
From CqlCoq Require Proofs.pi_functor Proofs.pi_values_sorted Proofs.pi_values_distinct
  Proofs.declare_monotone Proofs.pu_eq_with_trans.
From CqlCoq Require Proofs.lit_bridge Spec.lit_bridge Spec.sigma_pointwise.
Set Warnings "-register-all,-notation-for-abbreviation".

Lemma pfsw_rows_unique_lemma :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (m n : nat)
         (e e' : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj),
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI ->
    In P (Spec.pi_inst.po_parts o) ->
    nth_error (Spec.pi_inst.pp_elems P) m = Some e ->
    nth_error (Spec.pi_inst.pp_elems P) n = Some e' ->
    Spec.pi_inst.pe_assign e = Spec.pi_inst.pe_assign e' ->
    (forall g wa we,
       In g (Spec.pi_inst.pi_free _ _ _ _ _ _ _ _ (Spec.pi_inst.pp_plan P)) ->
       Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
         (Spec.pi_inst.pe_tf e) g = Some wa ->
       Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
         (Spec.pi_inst.pe_tf e') g = Some we ->
       exists v,
         Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
           (Spec.base_saturate_correct.col_theory
              (Spec.base_collage.inst_collage IP))
           (Spec.sigma_pointwise.lit_ok java_tys obj_test
              (Spec.base_instance.inst_sch IP))
           [] wa v
         /\ Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
              (Spec.base_saturate_correct.col_theory
                 (Spec.base_collage.inst_collage IP))
              (Spec.sigma_pointwise.lit_ok java_tys obj_test
                 (Spec.base_instance.inst_sch IP))
              [] we v) ->
    m = n.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P
    m n e e' H HT HdR HP Hm He' Ha Hag.
  pose proof (Proofs.pi_inst.pi_rows_distinct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H HP) as Hrd.
  apply (Proofs.pi_functor.pf_nodup_nth _ _ _ _ _ _ Hrd Hm He'). cbv beta.
  rewrite Ha. f_equal.
  destruct (proj2 (Proofs.pi_nodup_unique_match.pnu_part_names V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY
    fuel size M IP o P H HP) HT) as [NDs NDf].
  pose proof H as G. eapply Proofs.pi_nodup_unique_match.pnu_part_inv3 in G.
  destruct G as (IT & _ & G).
  destruct (G P HP) as (YT & DO & ncs & EDO & Hpr & Hnc & HE). clear G.
  rewrite EDO in NDs.
  pose proof (Proofs.pi_functor.prep_plan_keys
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpr) as Hpk.
  destruct (Proofs.pi_functor.elem_null_facts
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e
    Hnc HE Hpk NDs NDf (nth_error_In _ _ Hm)) as (che & Ne & Fe).
  destruct (Proofs.pi_functor.elem_null_facts
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e'
    Hnc HE Hpk NDs NDf (nth_error_In _ _ He')) as (cha & Na & Fa).
  rewrite Ne, Na.
  pose proof Proofs.declare_monotone.declare_monotone_sort_proof as DMS.
  unfold Spec.declare_monotone.declare_monotone_sort in DMS.
  assert (Esig : Spec.base_collage.col_sig (pi_dec_collage IP (po_declared o))
                 = Spec.base_collage.col_sig (inst_collage IP))
    by (unfold pi_dec_collage; destruct (po_declared o); reflexivity).
  refine (Proofs.pi_functor.pf_choice_eq (pi_ygen_eq_dec Att2_eq_dec) Ty_eq_dec _ _
    (fun x y => exists B,
       (forall p, In p B -> Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
          (Spec.base_sig.sig_sorts
             (Spec.base_collage.col_sig (pi_dec_collage IP (po_declared o)))) p = true)
       /\ Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
            (Spec.base_saturate_correct.col_theory
               (pi_declare (pi_dec_collage IP (po_declared o)) B)) [] x y
       /\ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
            (Spec.base_saturate_correct.col_theory
               (pi_declare (pi_dec_collage IP (po_declared o)) B)) [] x y)
    (fun x y => ask (dI fuel (pi_dec_collage IP (po_declared o))) [] x y = d_not_equal)
    _ _ _ _ _ _ _ _ _ Fe Fa).
  - intros ty L Hk.
    revert Hk. destruct (po_values o) as [vs0|] eqn:Ev; intro Hk; cbv iota in Hk.
    + exact (Proofs.pi_values_distinct.pi_values_distinct_proof
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        H Ev (Proofs.pi_functor.pf_kl_in _ _ _ _ Hk)).
    + discriminate Hk.
  - intros x y (B & HB & Hq & Hpv) Hne.
    destruct (dI fuel (pi_dec_collage IP (po_declared o))) as [q|why] eqn:Eb;
      cbn [ask] in Hne; [|discriminate Hne].
    exact (proj2 (HdR fuel _ q B Eb HB [] x y Hq) Hne Hpv).
  - intros x y (B & HB & (Hc & s & S1 & S2) & Hpv) Hne.
    destruct (dI fuel (pi_dec_collage IP (po_declared o))) as [q|why] eqn:Eb;
      cbn [ask] in Hne; [|discriminate Hne].
    refine (proj2 (HdR fuel _ q B Eb HB [] y x (conj Hc (ex_intro _ s (conj S2 S1)))) Hne _).
    apply Spec.base_decide_sound.pv_symm. exact Hpv.
  - (* two images provably equal to one value *)
    intros g wa we Hg Ia Ie.
    destruct (Proofs.pi_functor.pf_forall2_in_l _ _ _ Fe g Hg)
      as (c1 & _ & _ & (ty & L & K1 & K2 & N1) & I1).
    destruct (Proofs.pi_functor.pf_forall2_in_l _ _ _ Fa g Hg)
      as (c2 & _ & _ & (ty2 & L2 & K12 & K22 & N2) & I2).
    rewrite K1 in K12. injection K12 as <-. rewrite K2 in K22. injection K22 as <-.
    rewrite Ia in I1. injection I1 as E1. rewrite <- E1 in N1.
    rewrite Ie in I2. injection I2 as E2. rewrite <- E2 in N2.
    revert K2. destruct (po_values o) as [vs0|] eqn:Ev; intro K2; cbv iota in K2;
      [|discriminate K2].
    destruct (Hag g wa we Hg Ia Ie) as (v & Ea & Ee).
    assert (Hwe : Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage IP))
        (Spec.sigma_pointwise.lit_ok java_tys obj_test (Spec.base_instance.inst_sch IP))
        [] wa we).
    { eapply Proofs.lit_bridge.lit_provable_trans_proof; [exact Ea|].
      eapply Proofs.lit_bridge.lit_provable_sym_proof. exact Ee. }
    destruct Hwe as (B & HBok & Hpw).
    pose proof (proj2 (Proofs.lit_bridge.lit_bridge_dec_collage_provable_proof
      _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP B [] wa we) Hpw) as H1.
    rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
      _ _ _ _ _ _ _ _ _ IP B) in H1.
    pose proof (Proofs.declare_monotone.declare_monotone_provable_proof
      _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_collage.inst_collage IP)
      B (po_declared o ++ B) [] wa we
      (fun x Hx => in_or_app _ _ _ (or_intror Hx)) H1) as H2.
    assert (Pt : Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        (Spec.base_saturate_correct.col_theory
           (pi_declare (pi_dec_collage IP (po_declared o)) B)) [] wa we).
    { rewrite (Proofs.declare_monotone.declare_monotone_compose_proof
        _ _ _ _ _ _ _ _ _ IP (po_declared o) B).
      rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
        _ _ _ _ _ _ _ _ _ IP (po_declared o ++ B)).
      exact H2. }
    assert (HB : forall p, In p B -> Spec.pi_universal.pu_obj_accepted java_tys obj_test
        Ty_eq_dec (Spec.base_sig.sig_sorts
          (Spec.base_collage.col_sig (pi_dec_collage IP (po_declared o)))) p = true).
    { intros p Hp. rewrite Esig.
      exact (proj1 (Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof _ _ _ _ _ _ _ _
        java_tys obj_test Ty_eq_dec _ p) (proj1 (Forall_forall _ _) HBok p Hp)). }
    assert (Slift : forall u, In u L ->
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        (Spec.base_saturate_correct.col_theory
           (pi_declare (pi_dec_collage IP (po_declared o)) B)) [] u = Some (inl ty)).
    { intros u Hu. eapply DMS; [apply incl_nil_l|].
      rewrite Proofs.declare_monotone.declare_monotone_nil_proof.
      exact (Proofs.pi_values_sorted.pi_values_sorted_proof
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        HdR H Ev K2 Hu). }
    pose proof (Slift _ (nth_error_In _ _ N1)) as Sa.
    pose proof (Slift _ (nth_error_In _ _ N2)) as Se.
    assert (Hc : Spec.base_decide_sound.ctx_declared
      (Spec.base_saturate_correct.col_theory
         (pi_declare (pi_dec_collage IP (po_declared o)) B)) []).
    { intros x s0 []. }
    exists B. split; [exact HB|]. split.
    { split; [exact Hc|]. exists (inl ty). split; assumption. }
    exact Pt.
Qed.
