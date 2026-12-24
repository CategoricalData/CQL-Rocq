(* sbc3_igens (piece sigma-by-chase).  I's generators through
   t': the old image w becomes up w (compose_img), still of entity inl e
   (rename_lit with c_node), and reads back through sbc3_igb' to what w
   read back to (sbc3_back_up: renaming a well-sorted term of J into the
   C node does not change its read-back, as igb' (C, inj g) = igb g). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_cong Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2 Proofs.sigma_by_chase_iface3.
From CqlCoq Require Spec.base_saturate_correct Spec.base_instance_check
  Spec.base_schema_check Spec.base_decide_sound Spec.sigma_pointwise
  Proofs.rel_colimit Proofs.base_term Proofs.base_instance_check
  Proofs.base_inst_model_sound_lookup.

Local Abbreviation EqDec X := (forall x y : X, {x = y} + {x <> y}).
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Ltac sig_dm H :=
  repeat (match type of H with
          | context [match ?x with _ => _ end] =>
              let E := fresh "E" in destruct x eqn:E
          end; try discriminate H).

Lemma sig_round_out {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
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
  intros H. unfold ch_round in H. cbv zeta in H. sig_dm H.
  injection H as <- _.
  do 5 eexists. split; [eassumption | reflexivity].
Qed.

Lemma sig_lookup_inj {G X E R : Type} (dec : EqDec X) (inj : G -> X)
    (gs : list (G * E)) (f : G -> option R) g e :
  (forall a b, inj a = inj b -> a = b) -> In (g, e) gs ->
  sbc3_lookup dec inj gs f (inj g) = f g.
Proof.
  intros Hinj Hin. unfold sbc3_lookup.
  induction gs as [|[a b] gs IH]; [destruct Hin|].
  cbn. destruct (dec (inj a) (inj g)) as [Eq|NE].
  - rewrite (Hinj _ _ Eq). reflexivity.
  - destruct Hin as [Eq|Hin].
    + injection Eq as -> ->. exfalso. exact (NE eq_refl).
    + exact (IH Hin).
Qed.

Lemma sig_kl_in {K X : Type} (Kd : EqDec K)
    (k : K) (l : list (K * X)) (v : X) :
  key_lookup Kd k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (Kd k k') as [<-|N].
  - intro H. injection H as <-. left. reflexivity.
  - intro H. right. exact (IH H).
Qed.

Lemma sig_place_fst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) :
  map fst (inst_gens (sbc_place (En2 := En2) C I)) = map fst (inst_gens I).
Proof.
  unfold sbc_place. cbn [inst_gens]. rewrite map_map. apply map_ext.
  intros [a b]. reflexivity.
Qed.

(* ---------------- sorts of terms mention only declared names ---------------- *)

Section Back.
  Context {V Ty Sym En Fk Att Gen Sk Obj : Type}.
  Variables (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att) (Gen_eq_dec : EqDec Gen)
    (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj) (En_eq_dec : EqDec En).
  Local Abbreviation KS := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation SL := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma sig_ks_sym syms c f args s :
    KS syms c (t_sym f args) = Some s ->
    Forall (fun a => exists s', KS syms c a = Some s') args.
  Proof.
    intro H. cbn [kb_sort] in H.
    destruct (SL (h_sym f) syms) as [[ss r]|]; [|discriminate H].
    match type of H with context [if ?b then _ else _] =>
      destruct b eqn:E; [|discriminate H] end.
    clear H. revert ss E.
    induction args as [|a args IH]; intros ss E; [constructor|].
    destruct ss as [|s0 ss]; [discriminate E|].
    cbn in E.
    destruct (KS syms c a) as [s'|] eqn:Ea; [|discriminate E].
    apply andb_prop in E as [_ E].
    constructor; [exists s'; exact Ea|exact (IH _ E)].
  Qed.

  Lemma sig_ks_att syms c a u s :
    KS syms c (t_att a u) = Some s -> exists s', KS syms c u = Some s'.
  Proof.
    intro H. cbn [kb_sort] in H.
    destruct (SL (h_att a) syms) as [[ss r]|]; [|discriminate H].
    destruct ss as [|s0 [|s1 ss]]; try discriminate H.
    destruct (KS syms c u) as [s'|] eqn:E; [|discriminate H].
    exists s'. reflexivity.
  Qed.

  Lemma sig_ks_fk syms c k u s :
    KS syms c (t_fk k u) = Some s -> exists s', KS syms c u = Some s'.
  Proof.
    intro H. cbn [kb_sort] in H.
    destruct (SL (h_fk k) syms) as [[ss r]|]; [|discriminate H].
    destruct ss as [|s0 [|s1 ss]]; try discriminate H.
    destruct (KS syms c u) as [s'|] eqn:E; [|discriminate H].
    exists s'. reflexivity.
  Qed.
End Back.

Section BackUp.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S G2 S2 Obj : Type}.
  Variables (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
    (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (FkB_eq_dec : EqDec (sbc_fk En1 Fk1 Fk2))
    (AttB_eq_dec : EqDec (Att1 + Att2)) (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (Obj_eq_dec : EqDec Obj) (EnB_eq_dec : EqDec (En1 + En2)).
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variables (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
            (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
            (igb2 : G2 -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
            (isb2 : S2 -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj)).
  Variables (fg : G -> G2) (fs : S -> S2).
  Variable syms : list (head Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj *
                        (list (Ty + (En1 + En2)) * (Ty + (En1 + En2)))).
  Variable c : dp_ctx V Ty (En1 + En2).
  Local Abbreviation KSB := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec FkB_eq_dec
    AttB_eq_dec G_eq_dec S_eq_dec Obj_eq_dec EnB_eq_dec).

  Lemma sig_back_up
      (Hg : forall g s, KSB syms c (t_gen g) = Some s -> igb2 (fg g) = igb g)
      (Hs : forall k s, KSB syms c (t_sk k) = Some s -> isb2 (fs k) = isb k) :
    forall u s, KSB syms c u = Some s ->
      sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb2 isb2 (ch_rename fg fs u)
      = sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb u.
  Proof.
    intro u.
    refine (Proofs.base_term.term_induction_proof V Ty Sym _ _ G S Obj
      (fun u => forall s, KSB syms c u = Some s ->
        sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb2 isb2 (ch_rename fg fs u)
        = sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb u)
      _ _ _ _ _ _ _ u); clear u.
    - intros y s H. reflexivity.
    - intros f args IH s H.
      pose proof (sig_ks_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HF.
      clear H.
      change (ch_rename fg fs (t_sym f args)) with (t_sym f (map (ch_rename fg fs) args)).
      cbn [sbc2_back].
      match goal with
      | |- option_map _ (?G2' ?L2) = option_map _ (?G1' ?L1) =>
          enough (Hgo : G2' L2 = G1' L1) by (rewrite Hgo; reflexivity)
      end.
      revert IH HF. induction args as [|a args IHl]; intros IH HF; [reflexivity|].
      inversion IH as [|? ? Ha IH']; subst. inversion HF as [|? ? [s' Hs'] HF']; subst.
      cbn [map].
      rewrite (Ha _ Hs').
      rewrite (IHl IH' HF').
      reflexivity.
    - intros a arg IH s H.
      destruct (sig_ks_att _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [s' Hs'].
      change (ch_rename fg fs (t_att a arg)) with (t_att a (ch_rename fg fs arg)).
      destruct a as [a|a]; cbn [sbc2_back]; rewrite (IH _ Hs'); reflexivity.
    - intros k arg IH s H.
      destruct (sig_ks_fk _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [s' Hs'].
      change (ch_rename fg fs (t_fk k arg)) with (t_fk k (ch_rename fg fs arg)).
      destruct k as [k|k|e]; cbn [sbc2_back]; rewrite (IH _ Hs'); reflexivity.
    - intros g s H. exact (Hg g s H).
    - intros k s H. exact (Hs k s H).
    - intros o ty s H. reflexivity.
  Qed.
End BackUp.

Theorem sbc3_igens_proof : Proofs.sigma_by_chase_iface3.sbc3_igens.
Proof.
  unfold Proofs.sigma_by_chase_iface3.sbc3_igens.
  intros _ Hci Hcn Hrl.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx g e Hge.
  pose proof (Hci V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx) as HCI.
  pose proof (Hcn V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx) as (Cg & Cs & Ce & Ug & Us).
  unfold sbc3_ctx in Hctx.
  destruct Hctx as (Hig & His & Hst & Htr & Hr & Hc).
  unfold sbc2_stage_pre in Hst. cbv zeta in Hst.
  destruct Hst as (Hh & Hsch & Heds & Hsh0 & Hsat & Hdec & Hdecl).
  unfold sbc2_shape in Hsh0. cbv zeta in Hsh0.
  destruct Hsh0 as (Sh1 & Sh2 & Sh3 & Sh4 & Sh5 & Sh6 & Sh7 & [Sh8g Sh8s] & Sh9).
  destruct (Sh2 g e Hge) as (w & Hw & Hpe & p & Hback & Hlit).
  destruct HCI as (_ & HCg & _).
  assert (Hin0 : In g (map fst (inst_gens (tf_src t)))).
  { rewrite Sh8g, sig_place_fst. apply in_map_iff. exists (g, e).
    split; [reflexivity|exact Hge]. }
  (* schemas of J and J' agree *)
  destruct (sig_round_out _ _ _ _ _ _ _ _ _ _ _
              inj_g inj_s _ _ _ _ _ _ _ _ _ Hr)
    as (A & B & j & k & op & Hop & HJ').
  apply Proofs.rel_colimit.colimit_ok_iff_proof in Hop as (Hp & _ & _).
  assert (HschJ' : inst_sch (chi_pres J') = C).
  { rewrite HJ'. exact (Proofs.rel_colimit.colim_pres_sch_proof _ _ _ _ _ _ _ _ _ _ _
                          _ _ _ _ _ _ _ Hp). }
  assert (Hs12 : inst_sch (chi_pres J') = inst_sch (chi_pres J)) by congruence.
  destruct (Hrl V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S
              (ch_g Gen V) (ch_s Sk V) Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
              Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
              (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec
              (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
              Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec)
              (fun g0 => (chn_C, inj_g g0)) (fun s0 => (chn_C, inj_s s0))
              (chi_pres J) (chi_pres J') Hs12 Cg Cs Ce Ug Us) as [HS _].
  exists (sbc3_up inj_g inj_s w). split.
  { rewrite (HCg g Hin0), Hw. reflexivity. }
  split.
  { exact (HS _ _ Hpe). }
  exists p. split; [|exact Hlit].
  rewrite <- Hback.
  refine (sig_back_up V_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
            (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
            (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec
            (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) M igb isb _ _
            (fun g0 => (chn_C, inj_g g0)) (fun s0 => (chn_C, inj_s s0))
            (Spec.base_decide_free.kb_syms
               (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J))))
            [] _ _ w _ Hpe).
  - intros g0 s0 H0.
    cbn [kb_sort] in H0.
    match type of H0 with context [match ?x with _ => _ end] =>
      destruct x as [[ss r]|] eqn:E; [|discriminate H0] end.
    change (Spec.base_decide_free.kb_syms
              (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J))))
      with (kb_syms_of (inst_collage (chi_pres J))) in E.
    rewrite Proofs.base_inst_model_sound_lookup.gen_lk in E.
    change (col_gens (inst_collage (chi_pres J))) with (inst_gens (chi_pres J)) in E.
    destruct (key_lookup G_eq_dec g0 (inst_gens (chi_pres J))) as [e0|] eqn:E2;
      cbn in E; [|discriminate E].
    pose proof (sig_kl_in _ _ _ _ E2) as Hin.
    unfold sbc3_igb', sbc3_igbC. cbn [fst snd].
    exact (sig_lookup_inj _ inj_g _ igb g0 e0 Hig Hin).
  - intros g0 s0 H0.
    cbn [kb_sort] in H0.
    match type of H0 with context [match ?x with _ => _ end] =>
      destruct x as [[ss r]|] eqn:E; [|discriminate H0] end.
    change (Spec.base_decide_free.kb_syms
              (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J))))
      with (kb_syms_of (inst_collage (chi_pres J))) in E.
    rewrite Proofs.base_inst_model_sound_lookup.sk_lk in E.
    change (col_sks (inst_collage (chi_pres J))) with (inst_sks (chi_pres J)) in E.
    destruct (key_lookup S_eq_dec g0 (inst_sks (chi_pres J))) as [e0|] eqn:E2;
      cbn in E; [|discriminate E].
    pose proof (sig_kl_in _ _ _ _ E2) as Hin.
    unfold sbc3_isb', sbc3_isbC. cbn [fst snd].
    exact (sig_lookup_inj _ inj_s _ isb g0 e0 His Hin).
Qed.

Print Assumptions sbc3_igens_proof.
