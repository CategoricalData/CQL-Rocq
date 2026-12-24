(* Proofs for pi-universal-nodup, step pun_step_onto_HE.
   Done here: pun_HE_paths, the first part of the plan (every path of J
   evaluates under pun_onto_h hg f to a row with pun_inv_e), assuming the
   step (HS) in the form pun_eval_path wants; and pun_step_onto_HE_of_ty,
   which reduces pun_step_onto_HE to its type case s10_HE_ty.
   Proofs/pi_universal_nodup_s10_core.v proves s10_HE_ty and gives
   pun_step_onto_HE_proof. Nothing admitted. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.pi_universal_nodup Spec.pi_universal
  Spec.pi_inst_complete Spec.pi_inst Spec.base_term Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_saturate Spec.base_decide
  Spec.base_collage Spec.base_term_type Spec.base_talg Spec.base_transform
  Spec.delta_inst
  Proofs.pi_universal Proofs.pi_universal_nodup_onto Proofs.pi_universal_nodup_iface
  Proofs.pi_universal_nodup_s07 Proofs.pi_universal_nodup_s09_lemmas Proofs.pi_universal_nodup_s04
  Proofs.pi_universal_nodup_claims Proofs.base_term_type Proofs.eval_id_law Proofs.base_saturate
  Proofs.pu_eq_with_trans Proofs.ent_conserv_lits Proofs.declare_monotone
  Proofs.pi_universal_nodup_yon2 Proofs.base_decide_sound
  Spec.base_instance_check Spec.base_decide_sound Spec.base_decide_cong Spec.base_saturate_correct.
Set Warnings "-register-all".


(* ------------------------------------------------------------------ *)
(* Helpers for the entity-equation case.                               *)
(* ------------------------------------------------------------------ *)
Section J10.
  Variables V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En Fk Att Obj.
  Variable JP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj.

  Local Abbreviation TH := (Spec.base_saturate_correct.col_theory
                              (Spec.base_collage.inst_collage JP)).
  Local Abbreviation SO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec TH []).
  Local Abbreviation PR := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec TH []).

  Lemma s10_sort_fk k (a b : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) :
    SO a = SO b -> SO (Spec.base_term.t_fk k a) = SO (Spec.base_term.t_fk k b).
  Proof.
    unfold Spec.base_decide_sound.sort_of. intro H.
    cbn [Spec.base_decide_cong.kb_sort]. rewrite H. reflexivity.
  Qed.

  Lemma s10_sort_fk_some k (a : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) s :
    SO (Spec.base_term.t_fk k a) = Some s -> exists s', SO a = Some s'.
  Proof.
    unfold Spec.base_decide_sound.sort_of.
    cbn [Spec.base_decide_cong.kb_sort].
    destruct (Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      as [[[|s0 [|]] r]|]; try discriminate.
    destruct (Spec.base_decide_cong.kb_sort _ _ _ _ _ _ _ _ _ _ _ a) as [s'|];
      [intros _; exists s'; reflexivity|discriminate].
  Qed.

  Lemma s10_graft_sort (w : Spec.base_term.term V Ty Sym Fk Att unit Empty_set Obj) :
    forall u1 u2 v1 v2, SO u1 = SO u2 ->
    Proofs.pi_universal_nodup_iface.pun_graft u1 w = Some v1 ->
    Proofs.pi_universal_nodup_iface.pun_graft u2 w = Some v2 ->
    SO v1 = SO v2.
  Proof.
    induction w; intros u1 u2 v1 v2 Hs H1 H2; cbn [Proofs.pi_universal_nodup_iface.pun_graft] in H1, H2;
      try discriminate H1.
    - destruct (Proofs.pi_universal_nodup_iface.pun_graft u1 w) as [a|] eqn:E1; [|discriminate H1].
      destruct (Proofs.pi_universal_nodup_iface.pun_graft u2 w) as [b|] eqn:E2; [|discriminate H2].
      injection H1 as <-. injection H2 as <-.
      apply s10_sort_fk. exact (IHw u1 u2 a b Hs E1 E2).
    - injection H1 as <-. injection H2 as <-. exact Hs.
  Qed.

  Lemma s10_graft_prov (w : Spec.base_term.term V Ty Sym Fk Att unit Empty_set Obj) :
    forall u1 u2 v1 v2, PR u1 u2 -> SO u1 = SO u2 ->
    Proofs.pi_universal_nodup_iface.pun_graft u1 w = Some v1 ->
    Proofs.pi_universal_nodup_iface.pun_graft u2 w = Some v2 ->
    (exists s, SO v1 = Some s) ->
    PR v1 v2.
  Proof.
    induction w; intros u1 u2 v1 v2 Hp Hs H1 H2 Hv; cbn [Proofs.pi_universal_nodup_iface.pun_graft] in H1, H2;
      try discriminate H1.
    - destruct (Proofs.pi_universal_nodup_iface.pun_graft u1 w) as [a|] eqn:E1; [|discriminate H1].
      destruct (Proofs.pi_universal_nodup_iface.pun_graft u2 w) as [b|] eqn:E2; [|discriminate H2].
      injection H1 as <-. injection H2 as <-.
      destruct Hv as (s & Hv).
      pose proof (s10_graft_sort w u1 u2 a b Hs E1 E2) as Hab.
      destruct (s10_sort_fk_some _ _ _ Hv) as (s' & Ha).
      apply Spec.base_decide_sound.pv_fk with (s := s).
      + exact (IHw u1 u2 a b Hp Hs E1 E2 (ex_intro _ s' Ha)).
      + exact Hv.
      + rewrite <- (s10_sort_fk k a b Hab). exact Hv.
    - injection H1 as <-. injection H2 as <-. exact Hp.
  Qed.

  (* A ground term of entity sort over J is a pun_path. *)
  Lemma s10_path_of_has_sort (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) :
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    forall e, Spec.base_instance_check.ic_has_sort java_tys obj_test JP t (Spec.base_term_type.s_en e) ->
    Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M JP t e.
  Proof.
    intros Hsch. induction t as [v| | | k u IH | g | |]; intros e H;
      unfold Spec.base_instance_check.ic_has_sort in H; inversion H; subst.
    - match goal with Hm : Spec.base_term_type.maps_to [] _ _ |- _ =>
        destruct Hm as (l1 & l2 & E & _); destruct l1; discriminate E end.
    - match goal with
      | Hm : Spec.base_term_type.maps_to _ k (?e1, e), Ha : Spec.base_term_type.has_sort _ _ _ _ u _ |- _ =>
          apply Proofs.pi_universal_nodup_onto.pun_path_fk with (t := e1);
          [exact (IH e1 Ha)|]
      end.
      apply Proofs.pi_universal_nodup_s09_lemmas.pun_s09_fks_from.
      rewrite Proofs.eval_id_law.key_lookup_assoc.
      apply (Proofs.base_term_type.assoc_lookup_correct_proof _ _ Fk_eq_dec).
      rewrite <- Hsch. assumption.
    - apply Proofs.pi_universal_nodup_onto.pun_path_gen. assumption.
  Qed.

  (* An equation of J whose sides have one sort is provable. *)
  Lemma s10_eq_ax e s :
    In e (Spec.base_instance.inst_eqs JP) ->
    SO (Spec.base_instance.ieq_lhs e) = Some s ->
    SO (Spec.base_instance.ieq_rhs e) = Some s ->
    PR (Spec.base_instance.ieq_lhs e) (Spec.base_instance.ieq_rhs e).
  Proof.
    intros He H1 H2.
    apply Spec.base_decide_sound.pv_ax with (s := s).
    - unfold Spec.base_saturate_correct.col_theory, Spec.base_collage.col_to_kb.
      cbn [Spec.base_decide_free.kb_eqs].
      apply in_map_iff. exists (Spec.base_collage.inst_eq_to_col e). split; [reflexivity|].
      unfold Spec.base_collage.inst_collage. cbn [Spec.base_collage.col_eqs].
      apply in_or_app. right. apply in_map. exact He.
    - intros x s0 [].
    - exact H1.
    - exact H2.
  Qed.

  (* pu_eq_with JP [] u' rx, rx a row's representative: pres_provable rx u'. *)
  Lemma s10_pres_of_eqJ JT x rx u' :
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP JT ->
    Spec.base_saturate.sat_repr JT x = Some rx ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP [] u' rx ->
    PR rx u' /\ exists en, SO rx = Some (inr en).
  Proof.
    intros HPr H1 Hpe.
    destruct HPr as (HN & HR & _).
    unfold Spec.base_saturate.sat_repr in H1.
    destruct (Spec.base_saturate.key_lookup PeanoNat.Nat.eq_dec x (Spec.base_saturate.sat_rows JT))
      as [[en1 r1']|] eqn:E1; [|discriminate H1].
    injection H1 as <-.
    apply Proofs.base_saturate.key_lookup_in in E1.
    pose proof (HR x en1 r1' E1) as Hs0.
    split; [|exists en1; exact Hs0].
    pose proof (Proofs.pu_eq_with_trans.pu_eq_with_symm_proof _ _ _ _ _ _ _ _ _ _
                  java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP [] u' r1' Hpe) as Hpe'.
    refine (Proofs.ent_conserv_lits.ent_conserv_lits_th_with_proof
              V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
              V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec En_eq_dec JP [] [r1'; u'] r1' u' en1 _ Hpe').
    unfold Spec.pi_universal.pu_th_with.
    rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
               _ _ _ _ _ _ _ _ _ JP).
    eapply Proofs.declare_monotone.declare_monotone_sort_proof; [apply incl_nil_l|].
    rewrite Proofs.declare_monotone.declare_monotone_nil_proof.
    exact Hs0.
  Qed.

  Lemma s10_path_sort u t :
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M JP u t ->
    SO u = Some (inr t).
  Proof.
    intros Hsch Hp.
    exact (Proofs.pi_universal_nodup_yon2.yn_path_sort V Ty En Sym Fk Att Gen Sk Obj En1 Fk1 Att1
             V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
             Obj_eq_dec En_eq_dec M JP Hsch u t Hp).
  Qed.

  Lemma s10_rows_eq_pres JT x1 x2 r1 r2 :
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP JT ->
    Spec.base_saturate.sat_repr JT x1 = Some r1 ->
    Spec.base_saturate.sat_repr JT x2 = Some r2 ->
    PR r1 r2 -> x1 = x2.
  Proof.
    intros HPr H1 H2 Hp.
    destruct HPr as (HN & HR & _ & HU & _).
    unfold Spec.base_saturate.sat_repr in H1, H2.
    destruct (Spec.base_saturate.key_lookup PeanoNat.Nat.eq_dec x1 (Spec.base_saturate.sat_rows JT))
      as [[en1 r1']|] eqn:E1; [|discriminate H1].
    destruct (Spec.base_saturate.key_lookup PeanoNat.Nat.eq_dec x2 (Spec.base_saturate.sat_rows JT))
      as [[en2 r2']|] eqn:E2; [|discriminate H2].
    injection H1 as <-. injection H2 as <-.
    apply Proofs.base_saturate.key_lookup_in in E1.
    apply Proofs.base_saturate.key_lookup_in in E2.
    exact (HU x1 x2 en1 en2 r1' r2' E1 E2 Hp).
  Qed.

  (* Grafting the two sides of an entity equation of J onto one y(t)
     term names one row of J. *)
  Lemma s10_same_row JT e t0 w u' v' x x2 rx rx2 :
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP JT ->
    In e (Spec.base_instance.inst_eqs JP) ->
    Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M JP (Spec.base_instance.ieq_lhs e) t0 ->
    Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M JP (Spec.base_instance.ieq_rhs e) t0 ->
    Proofs.pi_universal_nodup_iface.pun_graft (Spec.base_instance.ieq_lhs e) w = Some u' ->
    Proofs.pi_universal_nodup_iface.pun_graft (Spec.base_instance.ieq_rhs e) w = Some v' ->
    Spec.base_saturate.sat_repr JT x = Some rx ->
    Spec.base_saturate.sat_repr JT x2 = Some rx2 ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP [] u' rx ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP [] v' rx2 ->
    x = x2.
  Proof.
    intros Hsch HPr He Pl Pr Hg1 Hg2 Hx Hx2 E1 E2.
    destruct (s10_pres_of_eqJ JT x rx u' HPr Hx E1) as (P1 & _).
    destruct (s10_pres_of_eqJ JT x2 rx2 v' HPr Hx2 E2) as (P2 & _).
    pose proof (s10_path_sort _ _ Hsch Pl) as Sl.
    pose proof (s10_path_sort _ _ Hsch Pr) as Sr.
    pose proof (s10_eq_ax e _ He Sl Sr) as Plr.
    assert (Hs : exists s, SO u' = Some s).
    { destruct (Proofs.base_decide_sound.provable_well_sorted_proof _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                  Obj_eq_dec En_eq_dec _ _ _ _ P1) as (_ & s & _ & Hs).
      exists s. exact Hs. }
    assert (Puv : PR u' v').
    { refine (s10_graft_prov w _ _ u' v' Plr _ Hg1 Hg2 Hs).
      rewrite Sl, Sr. reflexivity. }
    apply (s10_rows_eq_pres JT x x2 rx rx2 HPr Hx Hx2).
    eapply Spec.base_decide_sound.pv_trans; [exact P1|].
    eapply Spec.base_decide_sound.pv_trans; [exact Puv|].
    apply Spec.base_decide_sound.pv_symm. exact P2.
  Qed.
End J10.

Section S10.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type}.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

Local Abbreviation tmJ := (Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj).
Local Abbreviation INVE M IP o JP JT f :=
  (Proofs.pi_universal_nodup_iface.pun_inv_e java_tys obj_test V_eq_dec Ty_eq_dec
     Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
     Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT f).

(* Every path of J evaluates under h to a row with pun_inv_e, given the
   step (HS) for pun_inv_e and pun_inv_e at every generator's row. *)
Lemma pun_HE_paths M IP o JP JT f
    (hg : list (GenJ * (En2 * nat))) :
  (forall g t,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
     exists j, Spec.base_saturate.key_lookup GenJ_eq_dec g hg = Some (t, j)
               /\ INVE M IP o JP JT f (Spec.base_term.t_gen g) (t, j)) ->
  (forall fk u t t' a,
     Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u t ->
     In (fk, t') (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec
                    (Spec.base_mapping.map_dst M) t) ->
     INVE M IP o JP JT f u a ->
     exists l a',
       Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
         a (Spec.pi_inst.po_fks o) = Some l
       /\ Spec.base_saturate.key_lookup Fk2_eq_dec fk l = Some a'
       /\ INVE M IP o JP JT f (Spec.base_term.t_fk fk u) a') ->
  forall u t, Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u t ->
  exists a,
    Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o
      (Proofs.pi_universal_nodup_onto.pun_onto_h hg f) u
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row a)
    /\ INVE M IP o JP JT f u a.
Proof.
  intros HB HS.
  refine (Proofs.pi_universal_nodup_onto.pun_eval_path En2_eq_dec Fk2_eq_dec
            Att2_eq_dec GenJ_eq_dec SkJ_eq_dec M o JP _ (INVE M IP o JP JT f) _ HS).
  intros g t Ht. destruct (HB g t Ht) as (j & H1 & H2).
  exists (t, j). split; [|exact H2].
  unfold Proofs.pi_universal_nodup_onto.pun_onto_h.
  cbn [Spec.pi_universal.ph_gens]. exact H1.
Qed.

End S10.

Print Assumptions pun_HE_paths.

(* ------------------------------------------------------------------ *)
(* The type-equation case as a named Prop: it is pun_step_onto_HE     *)
(* restricted to equations whose sides have a type sort (proved in     *)
(* Proofs/pi_universal_nodup_s10_core.v). pun_step_onto_HE_of_ty below *)
(* proves the entity case and reduces pun_step_onto_HE to it.          *)
(* ------------------------------------------------------------------ *)
Definition s10_HE_ty : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (hg : list (GenJ * (En2 * nat)))
      (e : Spec.base_instance.inst_eq V Ty Sym Fk2 Att2 GenJ SkJ Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ)) f ->
    (forall g t,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
       exists j alpha,
         Spec.base_saturate.key_lookup GenJ_eq_dec g hg = Some (t, j)
         /\ Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha
         /\ (Proofs.pi_universal_nodup_iface.pun_inv_e java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT) f (Spec.base_term.t_gen g) (t, j)) ->
    In e (Spec.base_instance.inst_eqs JP) ->
    (exists ty, Spec.base_instance_check.ic_has_sort java_tys obj_test JP (Spec.base_instance.ieq_lhs e) (Spec.base_term_type.s_ty ty)
       /\ Spec.base_instance_check.ic_has_sort java_tys obj_test JP (Spec.base_instance.ieq_rhs e) (Spec.base_term_type.s_ty ty)) ->
    exists a b,
      (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o) (Proofs.pi_universal_nodup_onto.pun_onto_h hg f)
        (Spec.base_instance.ieq_lhs e) = Spec.pi_universal.pu_ok a /\
      (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o) (Proofs.pi_universal_nodup_onto.pun_onto_h hg f)
        (Spec.base_instance.ieq_rhs e) = Spec.pi_universal.pu_ok b /\
      (Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP) a b.


Lemma pun_step_onto_HE_of_ty : s10_HE_ty -> Proofs.pi_universal_nodup_iface.pun_step_onto_HE.
Proof.
  intros HT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f hg e Henum Hpi Hn1 Hn2 HJ Hf HB He.
  pose proof HJ as (Hsch & Hwf & HdJ & HsatJ & _).
  destruct Hwf as (_ & _ & _ & _ & Heqs).
  destruct (Heqs e He) as ([ty|t0] & Hl & Hr).
  { exact (HT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f hg e Henum Hpi Hn1 Hn2 HJ Hf HB He
    (ex_intro _ ty (conj Hl Hr))). }
  (* Entity equation. *)
  pose proof (Proofs.pi_universal_nodup_s04.pun_sat_presents V Ty Sym En2 Fk2 Att2 GenJ
    SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP dJ fuelJ JT HdJ HsatJ) as HPJ.
  pose proof (s10_path_of_has_sort V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls
    java_tys obj_test Fk2_eq_dec En2_eq_dec M JP _ Hsch t0 Hl) as Pl.
  pose proof (s10_path_of_has_sort V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls
    java_tys obj_test Fk2_eq_dec En2_eq_dec M JP _ Hsch t0 Hr) as Pr.
  assert (HB' : forall g t,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
     exists j, Spec.base_saturate.key_lookup GenJ_eq_dec g hg = Some (t, j)
       /\ Proofs.pi_universal_nodup_iface.pun_inv_e java_tys obj_test V_eq_dec Ty_eq_dec
            Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
            Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT f
            (Spec.base_term.t_gen g) (t, j)).
  { intros g t Hm. destruct (HB g t Hm) as (j & alpha & H1 & _ & H3).
    exists j. split; [exact H1|exact H3]. }
  pose proof (fun fk u t t' a =>
    Proofs.pi_universal_nodup_s07.pun_step_onto_HS_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ
      JP JT JA DJ f fk u t t' a Henum Hpi Hn1 Hn2 HJ Hf) as HS.
  destruct (pun_HE_paths java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT f hg HB' HS _ _ Pl)
    as (a & Ea & Pa & Ia).
  destruct (pun_HE_paths java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT f hg HB' HS _ _ Pr)
    as (b & Eb & Pb & Ib).
  exists (Spec.pi_universal.pv_row a), (Spec.pi_universal.pv_row b).
  split; [exact Ea|]. split; [exact Eb|].
  cbn [Spec.pi_universal_nodup.pun_val_same].
  pose proof (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_path_det V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 GenJ SkJ Obj Fk2_eq_dec En2_eq_dec M JP _ _ _ Pl Pa) as Ea0.
  pose proof (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_path_det V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 GenJ SkJ Obj Fk2_eq_dec En2_eq_dec M JP _ _ _ Pr Pb) as Eb0.
  destruct a as [ta ja], b as [tb jb]. cbn [fst] in Ea0, Eb0. subst ta tb.
  destruct Ia as (P & alpha & HP & Hna & Hga & Hsa).
  destruct Ib as (P' & beta & HP' & Hnb & Hgb & Hsb).
  cbn [fst snd] in HP, HP', Hna, Hnb.
  rewrite HP in HP'. injection HP' as <-.
  f_equal.
  apply (Proofs.pi_universal_nodup_s04.pun_step_rows_unique_pic_proof V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o
    dJ fuelJ JP JT JA DJ t0 P ja jb alpha beta Henum Hpi Hn1 Hn2 HJ HP Hna Hnb).
  split.
  - intros [s x'] en Hm.
    destruct (Hga s x' en Hm) as (w & u' & x & rx & u1 & u2 & Hw & Hg1 & Hrx & Heq & Hu1 & Hu2 & Hpic).
    destruct (Hgb s x' en Hm) as (w2 & v' & x2 & rx2 & v1 & v2 & Hw2 & Hg2 & Hrx2 & Heq2 & Hv1 & Hv2 & Hpic2).
    rewrite Hw in Hw2. injection Hw2 as <-.
    assert (Ex : x = x2).
    { exact (s10_same_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        En2_eq_dec M JP JT e t0 w u' v' x x2 rx rx2 Hsch HPJ He Pl Pr Hg1 Hg2 Hrx Hrx2 Heq Heq2). }
    subst x2. rewrite Hu2 in Hv2. injection Hv2 as <-.
    exists u1, v1. split; [exact Hu1|]. split; [exact Hv1|].
    eapply Proofs.pi_universal_nodup_claims.pun_pic_trans; [exact Hpic|].
    apply Proofs.pi_universal_nodup_claims.pun_pic_symm. exact Hpic2.
  - intros [z|[x' att]] ty Hm; [destruct z|].
    destruct (Hsa x' att ty Hm) as (w & u' & x & rx & u1 & u2 & Hw & Hg1 & Hrx & Heq & Hu1 & Hu2 & Hpic).
    destruct (Hsb x' att ty Hm) as (w2 & v' & x2 & rx2 & v1 & v2 & Hw2 & Hg2 & Hrx2 & Heq2 & Hv1 & Hv2 & Hpic2).
    rewrite Hw in Hw2. injection Hw2 as <-.
    assert (Ex : x = x2).
    { exact (s10_same_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        En2_eq_dec M JP JT e t0 w u' v' x x2 rx rx2 Hsch HPJ He Pl Pr Hg1 Hg2 Hrx Hrx2 Heq Heq2). }
    subst x2. rewrite Hu2 in Hv2. injection Hv2 as <-.
    exists u1, v1. split; [exact Hu1|]. split; [exact Hv1|].
    eapply Proofs.pi_universal_nodup_claims.pun_pic_trans; [exact Hpic|].
    apply Proofs.pi_universal_nodup_claims.pun_pic_symm. exact Hpic2.
Qed.

Print Assumptions pun_step_onto_HE_of_ty.
