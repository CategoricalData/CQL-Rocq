(* Proofs for pi-universal-nodup, step pun_step_onto_HB.
   pun6_assemble derives
   pun_step_onto_HB from the five part Props of
   Proofs/pi_universal_nodup_s06_parts.v (part, build, fkeqs, atteqs,
   taeqs). Proofs/pi_universal_nodup_s06_HB.v applies it to the five
   proved parts to give pun_step_onto_HB_proof. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_yon1
  Proofs.pi_universal_nodup_yon2 Proofs.pi_universal_nodup_yon3
  Proofs.pi_universal_nodup_s06_parts Proofs.pi_universal_nodup_s03_cls
  Proofs.pi_universal_nodup_claims Proofs.pi_fk_path_comp_reduce
  Proofs.pi_inst_complete Proofs.pi_universal_nodup_onto
  Spec.base_term.
Set Warnings "-register-all".

(* Grafting the one generator of y(t) gives the path u itself. *)
Lemma pun6_graft_gen {V Ty Sym Fk2 Att2 GenJ SkJ Obj : Type}
    (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) :
  Proofs.pi_universal_nodup_iface.pun_graft u
    (@Spec.base_term.t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt) = Some u.
Proof. reflexivity. Qed.

(* The reduction: the five parts give pun_step_onto_HB. *)
Theorem pun6_assemble :
  Proofs.pi_universal_nodup_s06_parts.pun6_HB_part ->
  Proofs.pi_universal_nodup_s06_parts.pun6_HB_build ->
  Proofs.pi_universal_nodup_s06_parts.pun6_HB_fkeqs ->
  Proofs.pi_universal_nodup_s06_parts.pun6_HB_atteqs ->
  Proofs.pi_universal_nodup_s06_parts.pun6_HB_taeqs ->
  Proofs.pi_universal_nodup_iface.pun_step_onto_HB.
Proof.
  intros Hpart Hbuild Hfk Hat Hta.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t
    Henum Hset Hnd1 Hnd2 HsJ Hf Hg.
  destruct (Hpart V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t
    Henum Hset Hnd1 Hnd2 HsJ Hf Hg) as [P HP].
  destruct (Hbuild V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P
    Henum Hset Hnd1 Hnd2 HsJ Hf Hg HP) as (T & Hsrc & Hdst & HTg & HTs).
  pose proof Hset as Hset'.
  destruct Hset' as (_&_&_&_&_&_&_&_&_&Hpi).
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts _ _ _ _ _ _ _ _ _ _ _ _ _
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpi HP)
    as (_ & HinP & _ & YA & HDI).
  assert (Hv : Spec.pi_universal.pu_tf_valid
      (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
      (Spec.pi_inst_complete.pic_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP)
      (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP)
      (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)) IP T).
  { split; [exact Hsrc|]. split; [exact Hdst|]. split; [|split].
    - intros [s x'] en Hm.
      destruct (HTg s x' en Hm) as (e&w&u'&x&rx&u2&_&_&_&_&_&_&HmJ&HfI&HTI).
      destruct Hf as (_&_&Hfg&_&_).
      destruct (Hfg (s, x) en HmJ) as (u & Hu & Hsrt).
      rewrite HfI in Hu. injection Hu as <-.
      exists u2. split; [exact HTI | exact Hsrt].
    - intros [es|[x' att]] ty Hm; [destruct es|].
      destruct (HTs x' att ty Hm) as (e&w&u'&x&rx&u2&_&_&_&_&_&_&HmJ&HfI&HTI).
      destruct Hf as (_&_&_&Hfs&_).
      destruct (Hfs (inr (x, att)) ty HmJ) as (u & Hu & Hsrt).
      rewrite HfI in Hu. injection Hu as <-.
      exists u2. split; [exact HTI | exact Hsrt].
    - eapply Proofs.pi_universal_nodup_s03_cls.s03_resp_of_cases;
        [exact HDI | exact Hsrc | | | ].
      + intros r en k e2 r' H1 H2 H3.
        exact (Hfk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
          cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
          Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
          dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P YA T
          Henum Hset Hnd1 Hnd2 HsJ Hf Hg HP HDI Hsrc Hdst HTg HTs r en k e2 r' H1 H2 H3).
      + intros r en att ty v em H1 H2 H3 H4.
        exact (Hat V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
          cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
          Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
          dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P YA T
          Henum Hset Hnd1 Hnd2 HsJ Hf Hg HP HDI Hsrc Hdst HTg HTs r en att ty v em H1 H2 H3 H4).
      + intros a b ea eb H1 H2 H3.
        exact (Hta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
          cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
          Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
          dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P YA T
          Henum Hset Hnd1 Hnd2 HsJ Hf Hg HP HDI Hsrc Hdst HTg HTs a b ea eb H1 H2 H3). }
  destruct (Proofs.pi_inst_complete.pi_inst_complete_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
              Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o P T Henum Hset HinP Hv)
    as (a & Ha & Hsame).
  destruct (In_nth_error _ _ Ha) as [j Hj].
  exists j, a. split.
  - unfold Spec.pi_universal.pu_row. cbn [fst snd]. rewrite HP. exact Hj.
  - split.
    + cbn [fst]. constructor. exact Hg.
    + exists P, a. split; [exact HP|]. split; [exact Hj|]. split.
      * intros s x' en Hm.
        destruct (HTg s x' en Hm) as (e&w&u'&x&rx&u2&_&Hw&Hgr&_&Hrx&Heq&_&HfI&HTI).
        destruct Hsame as [Hsg _].
        destruct (Hsg (s, x') en Hm) as (v1 & v2 & H1 & H2 & H12).
        assert (E : Some v1 = Some u2) by (rewrite <- H1, <- HTI; reflexivity).
        injection E as E. subst v1.
        exists w, u', x, rx, v2, u2.
        refine (conj Hw (conj Hgr (conj Hrx (conj Heq (conj H2 (conj HfI _)))))).
        apply Proofs.pi_universal_nodup_claims.pun_pic_symm. exact H12.
      * intros x' att ty Hm.
        destruct (HTs x' att ty Hm) as (e&w&u'&x&rx&u2&_&Hw&Hgr&_&Hrx&Heq&_&HfI&HTI).
        destruct Hsame as [_ Hss].
        destruct (Hss (inr (x', att)) ty Hm) as (v1 & v2 & H1 & H2 & H12).
        rewrite HTI in H1. injection H1 as <-.
        exists w, u', x, rx, v2, u2.
        refine (conj Hw (conj Hgr (conj Hrx (conj Heq (conj H2 (conj HfI _)))))).
        apply Proofs.pi_universal_nodup_claims.pun_pic_symm. exact H12.
Qed.

Print Assumptions pun6_assemble.
