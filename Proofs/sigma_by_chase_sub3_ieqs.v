(* sbc3_ieqs (piece sigma-by-chase).
   I's equations hold in the pushout read through t'.
   Plan: theta_src t' (lift p) = option_map up (theta_src t (lift p)) for a
   well-sorted term p of I (generators and nulls of p are I's, on which
   t' = up o t by compose_img), then sbc3_rename_lit carries the old LQ
   into the pushout (c_node gives its hypotheses). *)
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
  Proofs.rel_colimit Proofs.base_term Proofs.base_instance_check
  Proofs.sigma_by_chase_iface3 Proofs.sigma_by_chase_sub_sig_inst_check
  Proofs.sigma_by_chase_sub_round_stage.

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section GsubUp.
  Context {V Ty En Sym Fk Att FkB AttB Gen Sk Obj Cls G S G2 S2 : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att Gen Sk Cls.
  Variables (ff : Fk -> FkB) (fa : Att -> AttB).
  Variable gi : Gen -> option (term V Ty Sym FkB AttB G S Obj).
  Variable si : Sk -> option (term V Ty Sym FkB AttB G S Obj).
  Variable gi2 : Gen -> option (term V Ty Sym FkB AttB G2 S2 Obj).
  Variable si2 : Sk -> option (term V Ty Sym FkB AttB G2 S2 Obj).
  Variables (fg : G -> G2) (fs : S -> S2).
  Hypothesis Hgi : forall g e, maps_to (td_gens D) g e ->
    gi2 g = option_map (ch_rename fg fs) (gi g).
  Hypothesis Hsi : forall s ty, maps_to (td_sks D) s ty ->
    si2 s = option_map (ch_rename fg fs) (si s).

  Lemma sbup_gsub ct ce (t : term V Ty Sym Fk Att Gen Sk Obj) :
    forall s, has_sort obj_test D ct ce t s ->
    sbc2_gsub gi2 si2 (sbc_term_map ff fa t)
    = option_map (ch_rename fg fs) (sbc2_gsub gi si (sbc_term_map ff fa t)).
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, has_sort obj_test D ct ce t s ->
        sbc2_gsub gi2 si2 (sbc_term_map ff fa t)
        = option_map (ch_rename fg fs) (sbc2_gsub gi si (sbc_term_map ff fa t)))
      _ _ _ _ _ _ _ t); clear t.
    - intros y s H. reflexivity.
    - intros f args IH s H.
      destruct (Proofs.sigma_by_chase_sub_sig_inst_check.inv_sym _ _ _ _ _ _ _ H)
        as (dom & cod & -> & Hm & Hf & Hd).
      cbn [sbc_term_map sbc2_gsub].
      match goal with
      | |- option_map _ (?G2' ?L) = option_map _ (option_map _ (?G1' ?L)) =>
          enough (Hg : G2' L = option_map (map (ch_rename fg fs)) (G1' L))
      end.
      + rewrite Hg. match goal with |- context [option_map (map _) ?X] => destruct X end; reflexivity.
      + clear Hm Hd H. revert dom Hf. induction IH as [|a l Ha _ IH']; intros dom Hf.
        * reflexivity.
        * inversion Hf as [|? d ? dl Ha1 Hrest]; subst.
          cbn [map]. cbn.
          rewrite (Ha _ Ha1), (IH' _ Hrest).
          destruct (sbc2_gsub gi si (sbc_term_map ff fa a)); [|reflexivity].
          match goal with |- context [option_map (map _) ?X] => destruct X end;
            reflexivity.
    - intros a arg IH s H.
      destruct (Proofs.sigma_by_chase_sub_sig_inst_check.inv_att _ _ _ _ _ _ _ H)
        as (en & ty & -> & Hm & Ha & Hd).
      cbn [sbc_term_map sbc2_gsub]. rewrite (IH _ Ha).
      destruct (sbc2_gsub gi si (sbc_term_map ff fa arg)); reflexivity.
    - intros k arg IH s H.
      destruct (Proofs.sigma_by_chase_sub_sig_inst_check.inv_fk _ _ _ _ _ _ _ H)
        as (e1 & e2 & -> & Hm & Ha & Hd).
      cbn [sbc_term_map sbc2_gsub]. rewrite (IH _ Ha).
      destruct (sbc2_gsub gi si (sbc_term_map ff fa arg)); reflexivity.
    - intros g s H.
      destruct (Proofs.sigma_by_chase_sub_sig_inst_check.inv_gen _ _ _ _ _ _ H)
        as (en & -> & Hm & Hd).
      cbn [sbc_term_map sbc2_gsub]. exact (Hgi _ _ Hm).
    - intros k s H.
      destruct (Proofs.sigma_by_chase_sub_sig_inst_check.inv_sk _ _ _ _ _ _ H)
        as (ty & -> & Hm & Hd).
      cbn [sbc_term_map sbc2_gsub]. exact (Hsi _ _ Hm).
    - intros o ty s H. reflexivity.
  Qed.
End GsubUp.

Lemma sbie_maps_in {K X : Type} (l : list (K * X)) k v : maps_to l k v -> In (k, v) l.
Proof.
  intros (l1 & l2 & -> & _). apply in_or_app. right. left. reflexivity.
Qed.

Theorem sbc3_ieqs_proof : Proofs.sigma_by_chase_iface3.sbc3_ieqs.
Proof.
  unfold Proofs.sigma_by_chase_iface3.sbc3_ieqs.
  intros _ Hci Hcn Hrl.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' H q Hq.
  pose proof (Hci V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' H) as Hc.
  pose proof (Hcn V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' H) as Hn.
  unfold Proofs.sigma_by_chase_iface3.sbc3_ctx in H.
  destruct H as [Hinjg [Hinjs [Hstage [_ [Hr _]]]]].
  unfold Proofs.sigma_by_chase_iface2.sbc2_stage_pre in Hstage.
  cbv zeta in Hstage.
  destruct Hstage as [Hh [_ [_ [Hshape _]]]].
  unfold sbc_hyps in Hh. cbv zeta in Hh.
  destruct Hh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hichk & _).
  apply Proofs.base_instance_check.inst_check_correct_proof in Hichk.
  destruct Hichk as (Hkg & Hks & _ & _ & E5).
  unfold Proofs.sigma_by_chase_iface2.sbc2_shape in Hshape.
  cbv zeta in Hshape.
  destruct Hshape as [HschJ [Hgens [Hsks [Heqs [_ [_ [_ [[Hsg Hss] _]]]]]]]].
  destruct (Heqs q Hq) as (l0 & r0 & Hl0 & Hr0 & Hlit).
  destruct (E5 q Hq) as (srt & Hs1 & Hs2).
  destruct Hc as (_ & Hgimg & Hsimg & _).
  destruct Hn as (Ng & Ns & Ne & Ug & Us).
  set (fg := fun g => (chn_C, inj_g g) : ch_g Gen V).
  set (fs := fun s => (chn_C, inj_s s) : ch_s Sk V).
  assert (Hgi : forall g e, maps_to (td_gens (Spec.base_instance_check.ic_decls java_tys I)) g e ->
            tf_gen_img Gen_eq_dec t' g = option_map (ch_rename fg fs) (tf_gen_img Gen_eq_dec t g)).
  { intros g e Hm. apply sbie_maps_in in Hm. cbn [Spec.base_instance_check.ic_decls td_gens] in Hm.
    apply Hgimg. rewrite Hsg. cbn [sbc_place inst_gens]. apply in_map_iff.
    exists (g, inl e). split; [reflexivity|]. apply in_map_iff. exists (g, e).
    split; [reflexivity|exact Hm]. }
  assert (Hsi : forall s ty, maps_to (td_sks (Spec.base_instance_check.ic_decls java_tys I)) s ty ->
            sbc2_ch_simg Sk_eq_dec t' s = option_map (ch_rename fg fs) (sbc2_ch_simg Sk_eq_dec t s)).
  { intros s ty Hm. apply sbie_maps_in in Hm. cbn [Spec.base_instance_check.ic_decls td_sks] in Hm.
    destruct (Hsks s ty Hm) as (s0 & Hsn & _).
    unfold sbc2_ch_simg. rewrite Hsn.
    unfold sbc_ch_sn in Hsn |- *.
    destruct (tf_sk_img Sk_eq_dec t s) as [w|] eqn:Ew; [|discriminate].
    destruct w; try discriminate. injection Hsn as <-.
    assert (Hin : In s (map fst (inst_sks (tf_src t)))).
    { rewrite Hss. apply in_map_iff. exists (s, ty). split; [reflexivity|exact Hm]. }
    rewrite (Hsimg s Hin), Ew. reflexivity. }
  assert (Hth : forall p, Spec.base_term_type.has_sort obj_test
              (Spec.base_instance_check.ic_decls java_tys I) [] [] p srt ->
            sbc2_theta_src (En2 := En2) Gen_eq_dec Sk_eq_dec t' p
            = option_map (ch_rename fg fs) (sbc2_theta_src (En2 := En2) Gen_eq_dec Sk_eq_dec t p)).
  { intros p Hp. unfold sbc2_theta_src, sbc_lift_src.
    exact (sbup_gsub obj_test _ _ _ (fun g => tf_gen_img Gen_eq_dec t g) _
             (fun g => tf_gen_img Gen_eq_dec t' g) _ fg fs Hgi Hsi [] [] p srt Hp). }
  pose proof (Hth _ Hs1) as Th1. pose proof (Hth _ Hs2) as Th2.
  rewrite Hl0 in Th1. rewrite Hr0 in Th2.
  exists (ch_rename fg fs l0), (ch_rename fg fs r0).
  refine (conj Th1 (conj Th2 _)).
  destruct (Proofs.sigma_by_chase_sub_round_stage.srs_round_out
              _ _ _ _ _ _ _ _ _ _ _ inj_g inj_s _ _ _ _ _ _ _ _ _ Hr)
    as (D & op & Hop & HJ').
  apply Proofs.rel_colimit.colimit_ok_iff_proof in Hop as (Hp & _ & _).
  pose proof (Proofs.rel_colimit.colim_pres_sch_proof _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ Hp) as Hpsch.
  cbn [cs_schema] in Hpsch.
  assert (HschJ' : inst_sch (chi_pres J') = inst_sch (chi_pres J)).
  { rewrite HJ'. cbn [chi_pres]. rewrite HschJ. exact Hpsch. }
  pose proof (Hrl V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S
    (ch_g Gen V) (ch_s Sk V) Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
    (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec
    (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec
    (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) fg fs (chi_pres J) (chi_pres J')
    HschJ' Ng Ns Ne Ug Us) as Hres.
  exact (proj2 Hres l0 r0 Hlit).
Qed.

Print Assumptions sbc3_ieqs_proof.
