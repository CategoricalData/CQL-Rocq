(* Proof of the sub-step sbc2_stage_vals
   (Proofs/sigma_by_chase_iface2.v, piece sigma-by-chase).
   A finished stage read over T presents P's values.
   Route: a value term p of P that reads in the chase view (sbc_tr) has a
   theta image q in J that reads in J's full view (sat_gen, Some) to the
   same type-algebra term (tr_bridge). R4 turns lit_provable in P into
   lit_provable in J; talg_sound / talg_complete (on J, saturated over its
   own collage) turn that into sbc_talg_eq over inst_sch J = C. C and
   inst_sch P = map_dst M have the same typeside, so lit_ok and the type
   algebra's collage agree (lit_ok_ts). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2 Proofs.sigma_by_chase_step_sig_pres
  Proofs.base_term Proofs.sigma_pointwise_types_or.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.sigma_pointwise.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* Reading in the full view is the tables' normal form. *)
Lemma sbc2sv_ev_nf {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : EqDec En) (Fk_eq_dec : EqDec Fk) (Gen_eq_dec : EqDec Gen)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (q : term V Ty Sym Fk Att Gen Sk Obj) :
  sbc_ev (sbc2_full_view En_eq_dec Fk_eq_dec T A)
         (sat_gen Fk_eq_dec Gen_eq_dec T) q
  = Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec T q.
Proof.
  induction q; try reflexivity.
  cbn [sbc_ev Spec.base_saturate_correct.sat_nf].
  rewrite IHq. reflexivity.
Qed.

Lemma sbc2sv_omap {A B : Type} (f : A -> B) (o : option A) (y : B) :
  option_map f o = Some y -> exists x, o = Some x /\ f x = y.
Proof. destruct o as [x|]; cbn; intro H; [|discriminate].
  inversion H; subst. eauto. Qed.

Section Bridge.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}.
Context (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
  (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2)
  (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (G_eq_dec : EqDec G).
Context (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
  (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
         Gen Sk G S Obj).

Let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec.
Let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec.

Lemma sbc2sv_ev_bridge :
  forall (e : term V Ty Sym Fk2 Att2 Gen Sk Obj) y,
    sbc_ev (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J)
           (sbc_ch_gr Fk_eq_dec G_eq_dec Gen_eq_dec I J t) e = Some y ->
    exists q, sbc2_gsub (sbc2_ch_gimg Gen_eq_dec I t)
                        (sbc2_ch_simg Sk_eq_dec t)
                        (sbc_lift_dst (En1 := En1) e) = Some q /\
      sbc_ev (sbc2_full_view En_eq_dec Fk_eq_dec (chi_tables J) (chi_talg J))
             (sat_gen Fk_eq_dec G_eq_dec (chi_tables J)) q = Some y.
Proof.
  induction e as [x|f args|a e IH|k e IH|g|s|o ty]; intros y H.
  - cbn [sbc_ev] in H; discriminate.
  - cbn [sbc_ev] in H; discriminate.
  - cbn [sbc_ev] in H; discriminate.
  - cbn [sbc_ev] in H.
    destruct (sbc_ev _ _ e) as [y'|] eqn:E; [|discriminate].
    destruct (IH y' eq_refl) as (q & Hq & Hev).
    exists (t_fk (sbcf_dst k) q). split.
    + unfold sbc_lift_dst. cbn [sbc_term_map sbc2_gsub].
      unfold sbc_lift_dst in Hq. rewrite Hq. reflexivity.
    + cbn [sbc_ev]. rewrite Hev. exact H.
  - cbn [sbc_ev] in H.
    unfold sbc_ch_gr in H.
    destruct (sbc_lookup Gen_eq_dec g (inst_gens I)) as [e1|] eqn:E1;
      [|discriminate].
    destruct (tf_gen_img Gen_eq_dec t g) as [u|] eqn:E2; [|discriminate].
    exists (t_fk (sbcf_link e1) u). split.
    + unfold sbc_lift_dst. cbn [sbc_term_map sbc2_gsub].
      unfold sbc2_ch_gimg. rewrite E1, E2. reflexivity.
    + rewrite sbc2sv_ev_nf. exact H.
  - cbn [sbc_ev] in H; discriminate.
  - cbn [sbc_ev] in H; discriminate.
Qed.

Lemma sbc2sv_tr_bridge :
  forall (p : term V Ty Sym Fk2 Att2 Gen Sk Obj)
         (t' : talg_term V Ty Sym S (Att1 + Att2) Obj),
    sbc_tr (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J)
           (sbc_ch_gr Fk_eq_dec G_eq_dec Gen_eq_dec I J t)
           (sbc_ch_sn Sk_eq_dec t) p = Some t' ->
    exists q, sbc2_theta Gen_eq_dec Sk_eq_dec I t p = Some q /\
      sbc_tr (sbc2_full_view En_eq_dec Fk_eq_dec (chi_tables J) (chi_talg J))
             (sat_gen Fk_eq_dec G_eq_dec (chi_tables J)) (@Some S) q
      = Some t'.
Proof.
  intros p.
  refine (term_induction_proof V Ty Sym Fk2 Att2 Gen Sk Obj
    (fun p => forall t', _ -> _) _ _ _ _ _ _ _ p); clear p.
  - intros y t' H. cbn [sbc_tr] in H. inversion H; subst.
    exists (t_var y). split; reflexivity.
  - intros f args IH t' H.
    cbn [sbc_tr] in H.
    revert t' H.
    induction IH as [|a l Ha IHl]; intros t' H.
    + cbn in H. inversion H; subst.
      exists (t_sym f []). split; reflexivity.
    + cbn in H.
      destruct (sbc_tr _ _ _ a) as [a'|] eqn:Ea; [|discriminate].
      destruct ((fix go (l0 : list (term V Ty Sym Fk2 Att2 Gen Sk Obj))
             : option (list (talg_term V Ty Sym S (Att1 + Att2) Obj)) :=
            match l0 with
            | [] => Some []
            | a0 :: l' =>
                match sbc_tr (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J)
                   (sbc_ch_gr Fk_eq_dec G_eq_dec Gen_eq_dec I J t)
                   (sbc_ch_sn Sk_eq_dec t) a0, go l' with
                | Some a'0, Some r => Some (a'0 :: r)
                | _, _ => None
                end
            end) l) as [r|] eqn:Er; [|discriminate].
      inversion H; subst; clear H.
      destruct (Ha a' eq_refl) as (qa & Hqa & Hta).
      destruct (IHIHl (t_sym f r) eq_refl) as (q' & Hq' & Hq'tr).
      unfold sbc2_theta, sbc_lift_dst in Hq', Hqa.
      cbn [sbc_term_map sbc2_gsub] in Hq'.
      apply sbc2sv_omap in Hq' as (ql & Hql & Hq'e). subst q'.
      cbn [sbc_tr] in Hq'tr.
      apply sbc2sv_omap in Hq'tr as (r0 & Hr0 & Hr0e).
      injection Hr0e as <-.
      exists (t_sym f (qa :: ql)). split.
      * unfold sbc2_theta, sbc_lift_dst.
        cbn [sbc_term_map sbc2_gsub map].
        rewrite Hqa, Hql. reflexivity.
      * cbn [sbc_tr]. rewrite Hta, Hr0. reflexivity.
  - intros a e IH t' H.
    cbn [sbc_tr] in H.
    destruct (sbc_ev _ _ e) as [y|] eqn:E; [|discriminate].
    inversion H; subst; clear H.
    destruct (sbc2sv_ev_bridge e y E) as (q & Hq & Hev).
    exists (t_att (inr a) q). split.
    + unfold sbc2_theta, sbc_lift_dst in *. cbn [sbc_term_map sbc2_gsub].
      rewrite Hq. reflexivity.
    + cbn [sbc_tr]. rewrite Hev. reflexivity.
  - intros k e IH t' H. cbn [sbc_tr] in H. discriminate.
  - intros g t' H. cbn [sbc_tr] in H. discriminate.
  - intros s t' H. cbn [sbc_tr] in H.
    destruct (sbc_ch_sn Sk_eq_dec t s) as [m|] eqn:E; [|discriminate].
    inversion H; subst; clear H.
    exists (t_sk m). split.
    + unfold sbc2_theta, sbc_lift_dst. cbn [sbc_term_map sbc2_gsub].
      unfold sbc2_ch_simg. rewrite E. reflexivity.
    + cbn [sbc_tr]. reflexivity.
  - intros o ty t' H. cbn [sbc_tr] in H. inversion H; subst.
    exists (t_obj o ty). split; reflexivity.
Qed.
End Bridge.

(* Same typeside: the type-algebra equality does not depend on which of the
   two schemas is named. *)
Lemma sbc2sv_talg_eq_ts {V Ty En1 En2 Sym Fk1 Fk2 Att1 Att2 Obj Cls N A : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (Obj_eq_dec : EqDec Obj) (N_eq_dec : EqDec N) (A_eq_dec : EqDec A)
    (S1 : schema V Ty En1 Sym Fk1 Att1 Obj)
    (S2 : schema V Ty En2 Sym Fk2 Att2 Obj)
    (TA : talg V Ty Sym N A Obj) (u w : talg_term V Ty Sym N A Obj) :
  sch_ts S1 = sch_ts S2 ->
  sbc_talg_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec
    N_eq_dec A_eq_dec S1 TA u w ->
  sbc_talg_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec
    N_eq_dec A_eq_dec S2 TA u w.
Proof.
  intros Hts H. unfold sbc_talg_eq in *.
  destruct H as (L & HL & Hp).
  exists L. split.
  - eapply Forall_impl; [|exact HL].
    intro p. exact (lit_ok_ts java_tys obj_test S1 S2 Hts p).
  - rewrite Hts in Hp. exact Hp.
Qed.

Theorem sbc2_stage_vals_proof :
  Proofs.sigma_by_chase_iface2.sbc2_talg_sound ->
  Proofs.sigma_by_chase_iface2.sbc2_talg_complete ->
  Proofs.sigma_by_chase_iface2.sbc2_stage_vals.
Proof.
  intros Hs Hc.
  unfold Proofs.sigma_by_chase_iface2.sbc2_stage_vals.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out
    C eds0 igb isb J t Hok Hreads.
  destruct Hok as [Hpre _].
  unfold sbc2_stage_pre in Hpre. cbv zeta in Hpre.
  destruct Hpre as (Hh & HC & _ & Hshape & Hsat & _).
  unfold sbc_hyps in Hh. cbv zeta in Hh.
  destruct Hh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hst).
  pose proof (proj2 (sbc_step_sig_pres_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
    Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec o_s d_s fuel_s M I out Hst)) as Hsch.
  assert (HCts : sch_ts C = sch_ts (map_dst M)).
  { unfold sbc_schema in HC.
    destruct (sbc_all _ _) as [links|e]; [|discriminate].
    injection HC as <-. reflexivity. }
  unfold sbc2_shape in Hshape. cbv zeta in Hshape.
  destruct Hshape as (HQC & _).
  assert (Hts : sch_ts (inst_sch (chi_pres J))
                = sch_ts (inst_sch (sgt_out_pres out))).
  { rewrite HQC, Hsch. exact HCts. }
  unfold sbc2_reads in Hreads. cbv zeta in Hreads.
  destruct Hreads as (_ & _ & _ & R4).
  unfold sbc_vvals.
  intros p p' t' u' Ht Hu.
  destruct (sbc2sv_tr_bridge En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec
    Gen_eq_dec Sk_eq_dec G_eq_dec I J t p t' Ht) as (q & Hq & Hqtr).
  destruct (sbc2sv_tr_bridge En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec
    Gen_eq_dec Sk_eq_dec G_eq_dec I J t p' u' Hu) as (q' & Hq' & Hq'tr).
  pose proof (R4 p p' q q' Hq Hq') as R.
  split.
  - intro HL.
    apply (proj2 R) in HL.
    eapply sbc2sv_talg_eq_ts; [exact Hts|].
    exact (Hs V Ty (En1 + En2)%type Sym _ _ G S Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec _ _ G_eq_dec S_eq_dec Obj_eq_dec _
      (chi_pres J) (chi_tables J) (chi_talg J)
      (inst_collage (chi_pres J)) Hsat q q' t' u' Hqtr Hq'tr HL).
  - intro HE.
    apply (proj1 R).
    eapply (Hc V Ty (En1 + En2)%type Sym _ _ G S Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec _ _ G_eq_dec S_eq_dec Obj_eq_dec _
      (chi_pres J) (chi_tables J) (chi_talg J)
      (inst_collage (chi_pres J)) Hsat q q' t' u' Hqtr Hq'tr).
    eapply sbc2sv_talg_eq_ts; [symmetry; exact Hts|].
    exact HE.
Qed.

Print Assumptions sbc2_stage_vals_proof.
