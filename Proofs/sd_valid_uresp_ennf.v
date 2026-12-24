(* Piece sd-valid: proof of the step
   sdvur_step_en_nf of Proofs.sd_valid_uresp_iface.  The two sides of an
   entity-sorted equation of I translate to two terms of sigma's
   presentation J that are provably equal there; the saturated tables
   present J (sigma_sat_presents_proof), so they get one row. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_unit Spec.base_instance_check.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.sigma_pw_trans_sort.
From CqlCoq Require Proofs.sigma_sat_presents Proofs.sd_base
  Proofs.sd_valid_uresp_iface Proofs.pi_values_complete_lemmas Spec.sd_valid.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Lemma sdvurn_forall2_in_l {A B : Type} (R : A -> B -> Prop) (l : list A)
    (l' : list B) (a : A) :
  Forall2 R l l' -> In a l -> exists b, In b l' /\ R a b.
Proof.
  intros H. induction H as [|x y l l' Hxy _ IH]; intros Ha; [destruct Ha|].
  destruct Ha as [<-|Ha].
  - exists y. split; [left; reflexivity|exact Hxy].
  - destruct (IH Ha) as [b [Hb Rb]]. exists b. split; [right; exact Hb|exact Rb].
Qed.

(* Copy of the proof of sdvur_step_en_sort (Proofs.sd_valid_uresp_sorts). *)
Lemma sdvurn_en_sort_proof : Proofs.sd_valid_uresp_iface.sdvur_step_en_sort.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    P t en H.
  pose proof (Proofs.pi_values_complete_lemmas.pvc_hs_so java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec P [] t (Spec.base_term_type.s_en en) H) as H1.
  assert (Hno : Spec.base_collage.term_objs t = []).
  { exact (Proofs.pi_values_complete_lemmas.pvc_en_no_objs obj_test _ t en H). }
  unfold Spec.base_saturate_correct.pres_en_term.
  refine (H1 _). intros p Hp. rewrite Hno in Hp. destruct Hp.
Qed.

Lemma sdvurn_en_declared {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
    (t : term V Ty Sym Fk Att Gen Sk Obj) (en : En) :
  has_sort obj_test D [] [] t (s_en en) -> In en (td_ens D).
Proof.
  intros H. inversion H; subst; assumption.
Qed.

Lemma sdvur_step_en_nf_proof : Proofs.sd_valid_uresp_iface.sdvur_step_en_nf.
Proof.
  unfold Proofs.sd_valid_uresp_iface.sdvur_step_en_nf.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dv d fuel M I u e Hmok Hmrl HsI Hiwf Hdec Hsdu Hin
    en t1 t2 x1 x2 Hs1 Hsr Htr1 Htr2 Hnf1 Hnf2.
  destruct Hmok as (_ & _ & _ & Hwf).
  (* What sd_unit ran. *)
  assert (Hsgt :
    sigma_tables Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
      dv d fuel M I = sgt_ok (sdu_out_sigma u)).
  { clear - Hsdu. unfold sd_unit in Hsdu.
    destruct (sigma_tables Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend
                Skd Objd dv d fuel M I) as [so|w] eqn:E1; [|discriminate].
    cbv beta iota zeta in Hsdu.
    destruct (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M
                (sgt_out_tables so) (sgt_out_talg so)) as [K|w] eqn:E2;
      [|discriminate].
    repeat match type of Hsdu with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsdu as <-. cbn [sdu_out_sigma].
    first [reflexivity|exact E1]. }
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd En1d Fk1d Att1d M I
                = Spec.sigma_pres.sp_ok (sgt_out_pres (sdu_out_sigma u))).
  { clear - Hsgt. unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd En1d Fk1d Att1d M I) as [J|w];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  destruct (Proofs.sigma_sat_presents.sigma_sat_presents_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
              dv d fuel M I (sdu_out_sigma u) Hdec Hsgt)
    as (_ & _ & EvJ & Huniq & _).
  set (J := sgt_out_pres (sdu_out_sigma u)) in *.
  (* The entity en is an entity of the schema, so M has an image of it. *)
  assert (Hen : In en (sch_ens (map_src M))).
  { rewrite <- HsI.
    exact (sdvurn_en_declared obj_test _ _ en Hs1). }
  pose proof Hwf as (_ & _ & _ & _ & _ & _ & W7 & _).
  destruct (has_key_lookup En1d _ _ (W7 en Hen)) as [s2 Hs2].
  assert (Hpe1 : pres_en_term Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d I en
                   (ieq_lhs e)).
  { exact (sdvurn_en_sort_proof
             V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls java_tys obj_test
             Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d I _ en Hs1). }
  assert (Hpe2 : pres_en_term Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d I en
                   (ieq_rhs e)).
  { exact (sdvurn_en_sort_proof
             V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls java_tys obj_test
             Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d I _ en Hsr). }
  destruct (sigma_pw_trans_sort_pres_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var M I J Hwf HsI Hsp en s2 _ Hs2 Hpe1)
    as [u1 [Htr1' Hq1]].
  destruct (sigma_pw_trans_sort_pres_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var M I J Hwf HsI Hsp en s2 _ Hs2 Hpe2)
    as [u2 [Htr2' Hq2]].
  rewrite Htr1 in Htr1'. injection Htr1' as <-.
  rewrite Htr2 in Htr2'. injection Htr2' as <-.
  (* e translated is an equation of J. *)
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
                     V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                     Vd En1d Fk1d Att1d M I J) Hsp)
    as (_ & _ & _ & HF).
  destruct (sdvurn_forall2_in_l _ _ _ e HF Hin) as [q' [Hq'in [Hl Hr]]].
  rewrite Htr1 in Hl. injection Hl as Hl.
  rewrite Htr2 in Hr. injection Hr as Hr.
  assert (Hpv : pres_provable Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d J
                  t1 t2).
  { unfold pres_provable.
    apply pv_ax with (s := inr s2).
    - unfold col_theory, col_to_kb. cbn [kb_eqs].
      apply in_map_iff.
      exists (inst_eq_to_col q').
      split; [rewrite Hl, Hr; reflexivity|].
      unfold inst_collage. cbn zeta. cbn [col_eqs].
      apply in_or_app. right. apply in_map. exact Hq'in.
    - intros ? ? [].
    - exact Hq1.
    - exact Hq2. }
  destruct (EvJ s2 t1 Hq1) as (y1 & r1 & Hy1 & Hin1 & Hp1).
  destruct (EvJ s2 t2 Hq2) as (y2 & r2 & Hy2 & Hin2 & Hp2).
  rewrite Proofs.sd_base.sdb_talg_nf_sat_nf in Hnf1, Hnf2.
  rewrite Hnf1 in Hy1. injection Hy1 as <-.
  rewrite Hnf2 in Hy2. injection Hy2 as <-.
  refine (Huniq x1 x2 s2 s2 r1 r2 Hin1 Hin2 _).
  unfold pres_provable in *.
  apply pv_trans with (t' := t1); [apply pv_symm; exact Hp1|].
  apply pv_trans with (t' := t2); [exact Hpv|exact Hp2].
Qed.

Print Assumptions sdvur_step_en_nf_proof.
