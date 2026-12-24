(* sbc5_qeqs_glue (piece sigma-by-chase):
   sqe_split from the pieces S4 (eqs_cls), S6 (aaa_at), K (q_key), T3
   (round_rules), B (rule_back) and L1 (litp_kit). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2 Proofs.sigma_by_chase_iface3.
From CqlCoq Require Spec.base_saturate_correct Spec.base_instance_check
  Spec.base_schema_check Spec.base_decide_sound Spec.sigma_pointwise
  Proofs.base_term Proofs.sigma_by_chase_iface5 Proofs.sigma_by_chase_sub3_qeqs.

Local Abbreviation EqDec X := (forall x y : X, {x = y} + {x <> y}).
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* Reading back a renamed term is reading back with the composed witnesses
   (no sort hypothesis needed: the read-back is structural). *)
Section BackRen2.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S G2 S2 Obj : Type}.
  Variables (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1).
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Variable isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Variable igb2 : G2 -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Variable isb2 : S2 -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Variables (fg : G -> G2) (fs : S -> S2).
  Hypothesis Hg : forall g, igb2 (fg g) = igb g.
  Hypothesis Hs : forall s, isb2 (fs s) = isb s.

  Lemma qg_back_ren (w : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb2 isb2 (ch_rename fg fs w)
    = sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb w.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym (sbc_fk En1 Fk1 Fk2)
      (Att1 + Att2)%type G S Obj
      (fun w =>
        sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb2 isb2 (ch_rename fg fs w)
        = sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb w)
      _ _ _ _ _ _ _ w); clear w.
    - intros y. reflexivity.
    - intros f args IH.
      change (ch_rename fg fs (t_sym f args)) with (t_sym f (map (ch_rename fg fs) args)).
      rewrite !Proofs.sigma_by_chase_sub3_qeqs.sqe_back_sym. f_equal.
      induction IH as [|a l Ha _ IH'].
      + reflexivity.
      + cbn [map]. rewrite !Proofs.sigma_by_chase_sub3_qeqs.sqe_go_cons.
        rewrite Ha, IH'. reflexivity.
    - intros a arg IH.
      change (ch_rename fg fs (t_att a arg)) with (t_att a (ch_rename fg fs arg)).
      destruct a as [a|a]; cbn [sbc2_back]; rewrite IH; reflexivity.
    - intros k arg IH.
      change (ch_rename fg fs (t_fk k arg)) with (t_fk k (ch_rename fg fs arg)).
      destruct k as [k|k|k]; cbn [sbc2_back]; rewrite IH; reflexivity.
    - intros g. exact (Hg g).
    - intros k. exact (Hs k).
    - intros o ty. reflexivity.
  Qed.
End BackRen2.

Theorem sbc5_qeqs_glue_proof : Proofs.sigma_by_chase_iface5.sbc5_qeqs_glue.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_qeqs_glue.
  intros Heqs Haaa Hkey Hrr Hback Hkit.
  unfold Proofs.sigma_by_chase_sub3_qeqs.sqe_split.
  intros Hps Hcn V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx q Hq.
  destruct (Hps V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as (ps & Hpsd & _ & _).
  set (aaa := sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec
          (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
          (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec
          inj_g inj_s J ts).
  set (igb' := sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb isb
          inj_g inj_s J aaa).
  set (isb' := sbc3_isb' Sk_eq_dec V_eq_dec inj_s J isb).
  assert (Hcommon : forall p s r e0, In p ps ->
    Proofs.sigma_by_chase_iface5.sbc5_part V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec
      Obj_eq_dec x M C eds0 J inj_g inj_s p s r e0 ->
    exists pp,
      sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb' isb'
        (t_gen (chn_A, chg_new (chp_pos p) x)) = Some pp /\
      sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb' isb'
        (t_gen (chn_B, chg_new (chp_pos p) x)) = Some pp /\
      sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb' isb'
        (sbc3_up inj_g inj_s r) = Some pp /\
      sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out) pp pp).
  { intros p s r e0 Hp Hpart.
    pose proof (Haaa Hps V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
      java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
      eds0 igb isb J t inj_g inj_s ts J' u t' Hctx ps Hpsd p s r e0 Hp Hpart) as Haa.
    destruct Hpart as (_ & _ & _ & Hpen & _).
    destruct (Hkey Hrr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
      java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
      eds0 igb isb J t inj_g inj_s ts J' u t' Hctx s r Hpen)
      as (pp & e2 & Hbk & _ & Hsort & _).
    exists pp. split; [|split; [|split]].
    - cbn [sbc2_back]. unfold igb', sbc3_igb'. cbn [fst snd]. unfold aaa. rewrite Haa. exact Hbk.
    - cbn [sbc2_back]. unfold igb', sbc3_igb'. cbn [fst snd]. unfold aaa. rewrite Haa. exact Hbk.
    - unfold sbc3_up.
      rewrite (qg_back_ren V_eq_dec Fk1_eq_dec Att1_eq_dec M
        (fun g => sbc3_igbC Gen_eq_dec V_eq_dec inj_g J igb (inj_g g))
        (fun k => sbc3_isbC Sk_eq_dec V_eq_dec inj_s J isb (inj_s k))
        igb' isb' (fun g => (chn_C, inj_g g)) (fun k => (chn_C, inj_s k))
        (fun g => eq_refl) (fun k => eq_refl)).
      rewrite <- (qg_back_ren V_eq_dec Fk1_eq_dec Att1_eq_dec M
        (fun g => sbc3_igbC Gen_eq_dec V_eq_dec inj_g J igb (inj_g g))
        (fun k => sbc3_isbC Sk_eq_dec V_eq_dec inj_s J isb (inj_s k))
        (sbc3_igbC Gen_eq_dec V_eq_dec inj_g J igb)
        (sbc3_isbC Sk_eq_dec V_eq_dec inj_s J isb) inj_g inj_s
        (fun g => eq_refl) (fun k => eq_refl)).
      exact Hbk.
    - destruct (Hkit V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls java_tys obj_test V_eq_dec
        Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        En2_eq_dec (sgt_out_pres out)) as (_ & Hrefl & _).
      exact (Hrefl pp (inr e2) Hsort). }
  destruct (Heqs Hps V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx ps Hpsd q Hq)
    as [(q0 & Hq0 & ->)|[(p & s & r & e0 & l & r' & Hp & Hpart & Hlr & ->)
      |[(p & s & r & e0 & Hp & Hpart & ->)|(p & s & r & e0 & Hp & Hpart & ->)]]].
  - left. exists q0. split; [exact Hq0|reflexivity].
  - right.
    exact (Hback Hps Haaa Hkey Hrr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
      java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
      eds0 igb isb J t inj_g inj_s ts J' u t' Hctx ps Hpsd p s r e0 l r' Hp Hpart Hlr).
  - right. destruct (Hcommon p s r e0 Hp Hpart) as (pp & HA & HB & _ & HL).
    exists pp, pp. cbn [ieq_lhs ieq_rhs]. exact (conj HA (conj HB HL)).
  - right. destruct (Hcommon p s r e0 Hp Hpart) as (pp & HA & _ & HU & HL).
    exists pp, pp. cbn [ieq_lhs ieq_rhs]. exact (conj HA (conj HU HL)).
Qed.

Print Assumptions sbc5_qeqs_glue_proof.

