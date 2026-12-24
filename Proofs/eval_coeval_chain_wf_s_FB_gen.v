(* Step cwf_FB_gen of eval-coeval-chain-wf (adapted from
   eval_comp_law_coeval_s_FB_gen.v).  Helpers cv_FB_gen_*, main proof at
   the end. *)
From Stdlib Require Import List PeanoNat ZArith Permutation Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.rel_query Spec.eval_inst
  Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.eval_query_comp Spec.base_transform Spec.eval_coeval_chain
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_decide_cong
  Spec.base_decide_free Spec.eval_query_check.
From CqlCoq Require Proofs.base_saturate Proofs.eval_coeval_chain_pres
  Proofs.eval_coeval_chain_tf Proofs.eval_coeval_sat_presents
  Proofs.base_term Proofs.base_decide_sound
  Proofs.eval_query_check Proofs.eval_query_comp_decl
  Proofs.eval_comp_law_s_split Proofs.eval_comp_law_coeval_s_round_c
  Proofs.eval_comp_law_coeval_s_tr_prov_cong Proofs.pi_universal_nodup_s08 Proofs.eval_comp_law_coeval_s_tr_sort.
From CqlCoq Require Import Proofs.base_inst_model_sound_lookup
  Proofs.eval_comp_law_coeval_iface Proofs.eval_comp_law_coeval_kit
  Proofs.eval_coeval_chain_wf_iface.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---- (a) the forward iso lookup finds a member ---- *)

Lemma cv_FB_gen_fwd_in {V : Type} (dec : forall x y : V, {x = y} + {x <> y})
    (L : list ((V * V) * V)) v u w :
  Spec.eval_query_comp.qc_iso_fwd V dec L v u = Some w -> In ((v, u), w) L.
Proof.
  induction L as [|[[a b] w'] L IH]; simpl; intro H; [discriminate H|].
  destruct (dec a v) as [Ea|Ea].
  - destruct (dec b u) as [Eb|Eb].
    + injection H as <-. left. subst. reflexivity.
    + right. exact (IH H).
  - right. exact (IH H).
Qed.

Lemma cv_FB_gen_iso_nodup {V Ty En1 : Type} (nm : nat -> V)
    (Hinj : forall i j, nm i = nm j -> i = j)
    (ps : list ((V * V) * (En1 + Ty))) :
  NoDup (map snd (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps)).
Proof.
  assert (Hlen : length (map fst ps) = length (Spec.eval_query_comp.qc_names V nm (length ps))).
  { unfold Spec.eval_query_comp.qc_names. rewrite length_map, length_map, length_seq. reflexivity. }
  unfold Spec.eval_query_comp.qc_iso_of. rewrite map_rev. apply NoDup_rev.
  rewrite Proofs.eval_comp_law_coeval_s_round_c.cv_round_c_map_snd_combine; [|exact Hlen].
  unfold Spec.eval_query_comp.qc_names.
  apply Proofs.eval_comp_law_s_split.ecs_nodup_map_inj; [exact Hinj | apply seq_NoDup].
Qed.


(* ---- DEDUP_NODUP, proved here (not a premise of this step) ---- *)

Lemma cwf_FB_mem_false {V : Type} (dec : forall x y : V, {x = y} + {x <> y}) x (l : list V) :
  Spec.base_term_type.mem_dec dec x l = false -> ~ In x l.
Proof.
  induction l as [|a l IH]; simpl; [intros _ []|].
  destruct (dec x a) as [E|E]; [discriminate|].
  intros H [Hi|Hi]; [apply E; symmetry; exact Hi | exact (IH H Hi)].
Qed.

Lemma cwf_dedup_nodup_proved : cwf_dedup_nodup.
Proof.
  unfold cwf_dedup_nodup. intros V X dec l.
  induction l as [|[x s] l IH]; intro seen; simpl.
  - split; [constructor | intros z []].
  - destruct (Spec.base_term_type.mem_dec dec x seen) eqn:Em.
    + apply IH.
    + assert (Hx : ~ In x seen).
      { exact (cwf_FB_mem_false dec x seen Em). }
      destruct (IH (x :: seen)) as [H1 H2].
      split.
      * constructor; [|exact H1].
        intro Hi. apply (H2 x Hi). left. reflexivity.
      * intros z [<-|Hz]; [exact Hx|].
        intro Hi. apply (H2 z Hz). right. exact Hi.
Qed.

(* ---- (b) the composite block of t3 at (v2, u) ---- *)

Lemma cv_FB_gen_struct
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec : forall x z : V, {x = z} + {x <> z})
    (Ty_eq_dec : forall x z : Ty, {x = z} + {x <> z})
    (En2_eq_dec : forall x z : En2, {x = z} + {x <> z})
    (Sym_eq_dec : forall x z : Sym, {x = z} + {x <> z})
    (Fk2_eq_dec : forall x z : Fk2, {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec : forall x z : En3, {x = z} + {x <> z})
    (Fk3_eq_dec : forall x z : Fk3, {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z})
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
    (Hinj : forall i j, nm i = nm j -> i = j)
    (HQC : Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q)
    (DI : cwf_dedup_in) (QVP : cwf_q1_vars_perm) (ST : cwf_struct)
    (Hs1 : forall e b, q_block_of En2_eq_dec Q1 e = Some b -> qb_sks_of (qb_from b) = [])
    (Hf1 : forall e b, q_block_of En2_eq_dec Q1 e = Some b ->
       forall (v : V) (s s' : En1 + Ty), In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s = s')
    (Hs2 : forall e b, q_block_of En3_eq_dec Q2 e = Some b -> qb_sks_of (qb_from b) = [])
    (Hf2 : forall e b, q_block_of En3_eq_dec Q2 e = Some b ->
       forall (v : V) (s s' : En2 + Ty), In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s = s')
    (t : En3) (b : q_block V Ty En1 Sym Fk1 Att1 Obj)
    (b2 : q_block V Ty En2 Sym Fk2 Att2 Obj) (v2 : V) (e2 : En2)
    (b1 : q_block V Ty En1 Sym Fk1 Att1 Obj) (u : V) (en : En1) :
  q_block_of En3_eq_dec Q t = Some b ->
  q_block_of En3_eq_dec Q2 t = Some b2 ->
  In (v2, e2) (qb_gens_of (qb_from b2)) ->
  q_block_of En2_eq_dec Q1 e2 = Some b1 ->
  In (u, inl en) (qb_from b1) ->
  exists ps w,
    Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
      Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
      En2_eq_dec En3_eq_dec Q1 Q2 t = inl ps /\
    Spec.eval_query_comp.qc_iso_fwd V V_eq_dec
      (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v2 u = Some w /\
    Spec.eval_query_comp.qc_iso_bwd V V_eq_dec
      (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) w = Some (v2, u) /\
    In (w, en) (qb_gens_of (qb_from b)).
Proof.
  intros Hb Hb2 Hv2 Hb1 Hu.
  pose proof (Proofs.eval_query_comp_decl.query_comp_blocks_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Q1 Q2 Q t b HQC Hb) as Hd.
  unfold Spec.eval_query_comp.qc_block_decl in Hd.
  match type of Hd with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [c|er2] eqn:G2; [|discriminate]
  end.
  match type of Hd with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [ps|er3] eqn:G3; [|discriminate]
  end.
  match type of Hd with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [w1|er4] eqn:G4; [|discriminate]
  end.
  match type of Hd with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [w2|er5] eqn:G5; [|discriminate]
  end.
  injection Hd as <-.
  unfold Spec.eval_query_comp.qc_q2_block in G2.
  match type of G2 with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [c'|] eqn:Gq2; [|discriminate]
  end.
  injection G2 as Ec. subst c.
  assert (Ec2 : c' = b2) by congruence. subst c'.
  apply Proofs.eval_comp_law_s_split.ecs_gens_in in Hv2.
  destruct (ST DI cwf_dedup_nodup_proved V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
    En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec
    En3_eq_dec Q1 Q2 t b2 ps Gq2 G3 (Hf2 _ _ Gq2) (Hs2 _ _ Gq2))
    as (gbs & Hpsg & Hgnd & Hgb & Hall).
  destruct (Hall _ _ Hv2) as [b1' Hpb].
  destruct (Hgb _ Hpb) as [Hq1 _]. simpl in Hq1.
  assert (Eb1 : b1' = b1) by congruence. subst b1'.
  assert (HpsN : NoDup (map fst ps)).
  { rewrite Hpsg. apply Proofs.eval_comp_law_s_split.ecs_psA_nodup; [exact Hgnd|].
    intros pb Hp. destruct (Hgb pb Hp) as [Hq _].
    apply (Permutation_NoDup (l := map fst (Spec.eval_query_comp.qc_dedup V_eq_dec []
                                              (qb_from (snd pb))))).
    - apply Permutation_map. apply Permutation_sym.
      exact (QVP V Ty En1 Sym Fk1 Att1 Obj ent1_cmp entT_cmp V_eq_dec _ (Hs1 _ _ Hq)).
    - exact (proj1 (cwf_dedup_nodup_proved V (sum En1 Ty) V_eq_dec (qb_from (snd pb)) [])). }
  assert (Hps : In ((v2, u), inl en) ps).
  { rewrite Hpsg. unfold Proofs.eval_query_comp_decl.qcd_psA.
    apply (proj2 (Proofs.eval_comp_law_s_split.ecs_psA_in _ _ _ _ _)).
    exists ((v2, e2), b1). split; [exact Hpb|]. split; [reflexivity|].
    cbn [fst snd].
    eapply Permutation_in; [|exact (proj2 (DI V (sum En1 Ty) V_eq_dec (qb_from b1) [] u (inl en)
        (Hf1 _ _ Hb1)) (conj Hu (@in_nil _ u)))].
    apply Permutation_sym.
    exact (QVP V Ty En1 Sym Fk1 Att1 Obj ent1_cmp entT_cmp V_eq_dec _ (Hs1 _ _ Hb1)). }
  destruct (Proofs.eval_comp_law_s_split.ecs_pos_fwd_gen V Ty En1 nm V_eq_dec ps
    HpsN snd v2 u (inl en) Hps) as [w [Hw Hfwd]].
  cbn [snd] in Hw.
  exists ps, w. split; [first [exact G3|reflexivity]|]. split; [exact Hfwd|]. split.
  - apply Proofs.eval_comp_law_coeval_s_round_c.cv_round_c_bwd_in.
    + apply cv_FB_gen_iso_nodup. exact Hinj.
    + apply cv_FB_gen_fwd_in with (dec := V_eq_dec). exact Hfwd.
  - cbn [qb_from]. apply Proofs.eval_comp_law_s_split.ecs_gens_in.
    unfold Spec.eval_query_comp.qc_from_of. exact Hw.
Qed.

(* ---- (c) a foreign key term of entity sort; equations are provable ---- *)

Section FkInv.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Lemma cv_FB_gen_fk_inv (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      k (u : term V Ty Sym Fk Att Gen Sk Obj) e2 :
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P e2 (t_fk k u) ->
    exists e1, key_lookup Fk_eq_dec k (sch_fks (inst_sch P)) = Some (e1, e2) /\
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P e1 u.
  Proof.
    unfold Spec.base_saturate_correct.pres_en_term,
      Spec.base_decide_sound.sort_of.
    intro H. apply ks_fk_inv in H. destruct H as (s0 & Hs & Hu).
    cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
      col_to_kb] in Hs.
    rewrite fk_lk in Hs.
    change (col_fks (inst_collage P)) with (sch_fks (inst_sch P)) in Hs.
    destruct (key_lookup Fk_eq_dec k (sch_fks (inst_sch P))) as [[e1 e2']|];
      cbn in Hs; [|discriminate Hs].
    injection Hs as E1 E2. subst. exists e1. split; [reflexivity|exact Hu].
  Qed.

  Lemma cv_FB_gen_ax (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (l r : term V Ty Sym Fk Att Gen Sk Obj) en :
    In (Build_inst_eq l r) (inst_eqs P) ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P en l ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P en r ->
    Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P l r.
  Proof.
    intros H Hl Hr. unfold Spec.base_saturate_correct.pres_provable.
    eapply Spec.base_decide_sound.pv_ax; [|intros ? ? []|exact Hl|exact Hr].
    cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory col_to_kb].
    apply in_map_iff. exists (inst_eq_to_col (En:=En) (Build_inst_eq l r)).
    split; [reflexivity|]. unfold inst_collage. cbn [col_eqs].
    apply in_or_app. right. apply in_map. exact H.
  Qed.
End FkInv.
Arguments cv_FB_gen_fk_inv {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec Ty_eq_dec
  Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
  P k u e2 _.
Arguments cv_FB_gen_ax {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec Ty_eq_dec
  Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
  P l r en _ _ _.

(* ---- (d) ce_ent_image is a substitution by generators ---- *)

Lemma cv_FB_gen_ent_image {V Ty Sym Fk Att Gen' Sk' Obj : Type}
    (fg : V -> Gen') (s : term V Ty Sym Fk Att V V Obj)
    (rhs : term V Ty Sym Fk Att Gen' Sk' Obj) :
  Spec.eval_coeval_pres.ce_ent_image fg s = Some rhs ->
  rhs = ecl_cv_subst (fun x => t_gen (fg x)) s.
Proof.
  revert rhs.
  induction s as [x|f args|b u IH|k u IH|v|z|o ty]; intros rhs H;
    cbn [Spec.eval_coeval_pres.ce_ent_image] in H; try discriminate H.
  - injection H as <-. reflexivity.
  - destruct (Spec.eval_coeval_pres.ce_ent_image fg u) as [a|] eqn:E;
      [|discriminate H].
    injection H as <-. rewrite cv_kit_subst_fk. rewrite <- (IH a eq_refl).
    reflexivity.
  - injection H as <-. reflexivity.
Qed.

(* ---- (e) the generator equations of ce_fk_eqs ---- *)

Section FkEqs.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma cv_FB_gen_fk_eqs
      (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (t : En2) (j : nat) (fk : Fk2) (tt : En2) es T v0 en0 :
    Spec.eval_coeval_pres.ce_fk_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JT Q t j fk tt = inl es ->
    q_fk_transform En2_eq_dec Fk2_eq_dec Q fk = inl T ->
    In (v0, en0) (inst_gens (Spec.base_transform.tf_src T)) ->
    exists u rhs j',
      Spec.base_transform.tf_gen_img V_eq_dec T v0 = Some u /\
      Spec.eval_coeval_pres.ce_ent_image
        (Sk' := Spec.eval_coeval_pres.ce_sk V En2 Sk Att2)
        (fun x => (x, j, t) : Spec.eval_coeval_pres.ce_gen V En2) u
        = Some rhs /\
      sat_fk Fk2_eq_dec JT fk j = Some j' /\
      (t_gen ((v0, j', tt) : Spec.eval_coeval_pres.ce_gen V En2) = rhs \/
       In (Build_inst_eq
             (t_gen ((v0, j', tt) : Spec.eval_coeval_pres.ce_gen V En2)) rhs) es).
  Proof.
    unfold Spec.eval_coeval_pres.ce_fk_eqs. intros H HT Hin.
    rewrite HT in H. cbv zeta in H.
    match type of H with match Spec.eval_coeval_pres.ce_all ?f ?l with _ => _ end = _ =>
      destruct (Spec.eval_coeval_pres.ce_all f l) as [gs|er] eqn:Eg; [|discriminate H] end.
    match type of H with match Spec.eval_coeval_pres.ce_all ?f ?l with _ => _ end = _ =>
      destruct (Spec.eval_coeval_pres.ce_all f l) as [ss|er] eqn:Es; [|discriminate H] end.
    injection H as <-.
    destruct (Proofs.eval_coeval_chain_pres.cep_all_ok _ _ _ Eg (v0, en0) Hin)
      as [bs [Hf Hb]].
    cbn [fst] in Hf.
    destruct (Spec.base_transform.tf_gen_img V_eq_dec T v0) as [u|] eqn:Eu;
      [|discriminate Hf].
    destruct (Spec.eval_coeval_pres.ce_ent_image _ u) as [rhs|] eqn:Er;
      [|discriminate Hf].
    destruct (sat_fk Fk2_eq_dec JT fk j) as [j'|] eqn:Ej; [|discriminate Hf].
    injection Hf as Hf. subst bs.
    exists u, rhs, j'. split; [reflexivity|]. split; [exact Er|].
    split; [reflexivity|].
    unfold Spec.eval_coeval_pres.ce_eq_if, Spec.eval_coeval_pres.ce_term_eqb in Hb.
    match type of Hb with context [if ?b then _ else _] =>
      destruct b eqn:E end.
    - left. eapply Proofs.base_term.term_eqb_correct_proof. exact E.
    - right. apply in_or_app. left. apply Hb. left. reflexivity.
  Qed.
End FkEqs.
Arguments cv_FB_gen_fk_eqs {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
  Att2_eq_dec Sk_eq_dec Obj_eq_dec JT Q t j fk tt es T v0 en0 _ _ _.

(* ---- (f) the generators a sorted query term uses are declared ---- *)

Lemma cv_FB_gen_fsort_gens {V Ty Sym Fk Att Obj En : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (Vd : forall x y : V, {x = y} + {x <> y})
    (fks : list (Fk * (En * En))) (gens : list (V * En))
    (s : term V Ty Sym Fk Att V V Obj) en v :
  cv_kit_fsort Fkd End Vd fks gens s = Some en ->
  In v (Proofs.eval_comp_law_coeval_s_tr_prov_cong.cv_tr_prov_gens s) ->
  exists e, Spec.base_term_type.assoc_lookup Vd v gens = Some e.
Proof.
  revert en. induction s as [x|f args|b u IH|k u IH|w|z|o ty]; intros en Hs Hv;
    try (simpl in Hs; discriminate Hs).
  - apply cv_kit_fsort_fk in Hs. destruct Hs as (e1 & Hu & _).
    exact (IH e1 Hu Hv).
  - change (In v [w]) in Hv. destruct Hv as [<-|[]].
    exists en. exact Hs.
Qed.

(* ---- (g) TR at a foreign key ---- *)

Lemma cv_FB_gen_tr_fk (Cls : Type)
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (k : Fk2)
    (a : term V Ty Sym Fk2 Att2 (Spec.eval_coeval_pres.ce_gen V En3)
           (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
    (u : V) c s :
  q_fk_of Fk2_eq_dec Q1 k = Some c ->
  Spec.base_term_type.assoc_lookup V_eq_dec u (qk_gens c) = Some s ->
  ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
    nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 (t_fk k a) u
  = ecl_cv_subst (ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
      En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 a) s.
Proof.
  intros H1 H2. unfold ecl_cv_tr. simpl. unfold q_fk_of in *.
  rewrite H1, H2. reflexivity.
Qed.

(* ---- (h) TR and F at a generator ---- *)

Lemma cv_FB_gen_tr_gen (Cls : Type)
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (v2 : V) (j3 : nat) (t3 : En3) (u : V) ps w :
  Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
    Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
    En2_eq_dec En3_eq_dec Q1 Q2 t3 = inl ps ->
  Spec.eval_query_comp.qc_iso_fwd V V_eq_dec
    (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v2 u = Some w ->
  ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
    nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 (t_gen (v2, j3, t3)) u
  = t_gen (w, j3, t3).
Proof.
  intros H1 H2. unfold ecl_cv_tr. simpl. rewrite H1, H2. reflexivity.
Qed.

Lemma cv_FB_gen_F_gen (Cls : Type)
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (T2 : sat_tables V Ty En2 Sym Fk2 Att2
            (Spec.eval_coeval_pres.ce_gen V En3)
            (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
    (w : V) (j3 : nat) (t3 : En3) ps (v2 v1 : V) (j2 : nat) (e2 : En2) rr :
  Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
    Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
    En2_eq_dec En3_eq_dec Q1 Q2 t3 = inl ps ->
  Spec.eval_query_comp.qc_iso_bwd V V_eq_dec
    (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) w = Some (v2, v1) ->
  sat_gen Fk2_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec)
    T2 (v2, j3, t3) = Some j2 ->
  key_lookup Nat.eq_dec j2 (sat_rows T2) = Some (e2, rr) ->
  ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
    nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 (w, j3, t3) = t_gen (v1, j2, e2).
Proof.
  intros H1 H2 H3 H4. unfold ecl_cv_F. cbv beta iota.
  rewrite H1. cbv beta iota. rewrite H2. cbv beta iota. rewrite H3.
  cbv beta iota. rewrite H4. reflexivity.
Qed.

Theorem cwf_FB_gen_proof : cwf_FB_gen.
Proof.
  unfold cwf_FB_gen.
  intros DI QVP ST GU.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx.
  cbv zeta.
  unfold cwf_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hef1 & Hef2 & Hts1 & Hts2 & Hts3
    & Hsch & Hinst & Hsks & Hdj & Hsatj & Hta & Hd2 & Hco2 & HPc & HP1 & Hskc & Hsk1).
  pose proof (cv_kit_ok_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hco2) as HP2.
  pose proof (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2) as Hsch2.
  rewrite Hsrc in Hsch2.
  pose proof (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1) as Hsch1.
  pose proof (Proofs.eval_coeval_sat_presents.eval_coeval_sat_presents_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec
    o d2 fuel order2 reduction require fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 o2
    Hd2 Hco2) as SP2.
  cbv zeta in SP2.
  destruct Hqok1 as (_ & _ & Hwf1d & _ & Hchk1 & Hs1 & Hf1).
  destruct Hwf1d as (_ & _ & _ & _ & Hfkw & _).
  destruct Hqok2 as (_ & _ & _ & _ & _ & Hs2 & Hf2).
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1
    En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of1 q1fuel
    fk_dv1 false Q1 (or_introl Hchk1)) as (Htot & _).
  try (unfold Spec.eval_query_check.q_total in Htot); cbv zeta in Htot.
  pose (G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec).
  pose (K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec).
  pose (G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  pose (K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec K3D Att2_eq_dec).
  pose (T2 := Spec.eval_coeval.cv_out_tables o2).
  pose (FHx := Spec.base_transform.tf_apply G3D K3D
                 (Spec.eval_coeval_chain.ccc_transform Pc P1
                    (ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
                       nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2))).
  pose (TRf := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                 En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2).
  pose (PV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec En1_eq_dec P1).
  assert (HE : forall e b, q_block_of En2_eq_dec Q1 e = Some b ->
            In e (sch_ens (inst_sch (Spec.eval_coeval.cv_out_pres o2)))).
  { intros e b Hb. rewrite Hsch2. apply (proj1 (proj2 Htot)).
    apply (proj2 (Proofs.eval_query_check.has_key_iff_lookup En2_eq_dec _ _)).
    exists b. exact Hb. }
  assert (GOS : forall v j t b en0,
      In t (sch_ens (inst_sch (Spec.eval_coeval.cv_out_pres o2))) ->
      In j (sat_en En2_eq_dec T2 t) ->
      q_block_of En2_eq_dec Q1 t = Some b ->
      In (v, en0) (qb_gens_of (qb_from b)) ->
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec En1_eq_dec P1 en0
        (t_gen ((v, j, t) : Spec.eval_coeval_pres.ce_gen V En2))).
  { intros v j t b en0 Ht Hj Hb Hv.
    pose proof (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ HP1 v j t b en0 Ht Hj Hb Hv) as Hi.
    apply cv_kit_gen_sort; [|exact Hi].
    intros e' H'.
    exact (GU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1 Hf1 _ _ _ H' Hi). }
  intros e2 r. revert e2.
  induction r as [x|f args|bb a IH|k a IH|g|z|ob ty];
    intros e2 j2 b1 u en He2 Hsat Hbl Hin;
    try (simpl in Hsat; discriminate Hsat).
  - (* foreign key *)
    destruct (cv_kit_sat_nf _ _ _ _ _ _ _ _ _ _ _ SP2 _ _ He2)
      as (x2 & rr2 & Hx2 & _ & _ & _ & Hj2in & _ & _).
    assert (E2 : x2 = j2) by congruence. subst x2.
    destruct (cv_FB_gen_fk_inv _ _ _ _ _ _ _ _ _ _ k a e2 He2) as (e1 & Hkl & Ha).
    pose proof Hkl as Hka. rewrite cv_kit_assoc_kl, Hsch2 in Hka.
    destruct (Proofs.eval_comp_law_coeval_s_tr_sort.cv_tr_sort_blk1 java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec d_of1 q1fuel fk_dv1 Q1 Hchk1 k e1 e2 Hka) as [b1' Hb1'].
    destruct (cv_kit_fk_fsort java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec d_of1 q1fuel fk_dv1 Q1 Hchk1 k e1 e2 b1' b1 Hka Hb1' Hbl)
      as (c & Hc & Hcg).
    pose proof (proj2 (Proofs.eval_comp_law_s_split.ecs_gens_in _ _ _) Hin) as Hu_g.
    destruct (Hcg u en Hu_g) as (s & Hs & Hfs).
    simpl in Hsat.
    match type of Hsat with
    | (match ?m with _ => _ end) = _ => destruct m as [ja|] eqn:Hja; [|discriminate Hsat]
    end.
    destruct (cv_kit_sat_nf _ _ _ _ _ _ _ _ _ _ _ SP2 _ _ Ha)
      as (xa & rra & Hxa & _ & _ & _ & Hja_in & _ & _).
    assert (Ea : xa = ja) by congruence. subst xa.
    pose proof (HE e1 b1' Hb1') as He1.
    destruct (Proofs.eval_coeval_chain_pres.cep_eqs_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1 e1 ja He1 Hja_in)
      as (es & Hrow & Hes).
    unfold Spec.eval_coeval_pres.ce_row_eqs, Spec.eval_coeval_pres.ce_block in Hrow.
    rewrite Hb1' in Hrow. cbv beta iota zeta in Hrow.
    match type of Hrow with
    | (match ?m with _ => _ end) = _ => destruct m as [fes|er] eqn:Efes; [|discriminate Hrow]
    end.
    match type of Hrow with
    | (match ?m with _ => _ end) = _ => destruct m as [aes|er] eqn:Eaes; [|discriminate Hrow]
    end.
    injection Hrow as Hrow. subst es.
    pose proof (Proofs.pi_universal_nodup_s08.s08_fks_from_of_lookup En2_eq_dec
      Fk2_eq_dec _ k e1 e2 Hkl) as Hkfs.
    destruct (Proofs.eval_coeval_chain_pres.cep_all_ok _ _ _ Efes (k, e2) Hkfs)
      as (bs & Hfb & Hbs).
    cbv beta in Hfb. cbn [fst snd] in Hfb.
    assert (HT : exists T, q_fk_transform En2_eq_dec Fk2_eq_dec Q1 k = inl T /\
              inst_gens (Spec.base_transform.tf_src T) = qb_gens_of (qb_from b1) /\
              Spec.base_transform.tf_gen_img V_eq_dec T u = Some s).
    { unfold q_fk_transform. rewrite Hka, Hbl, Hb1', Hc.
      eexists. split; [reflexivity|]. split; [reflexivity|]. exact Hs. }
    destruct HT as (T & HT1 & HT2 & HT3).
    assert (Hu_src : In (u, en) (inst_gens (Spec.base_transform.tf_src T)))
      by (rewrite HT2; exact Hu_g).
    destruct (cv_FB_gen_fk_eqs _ _ _ _ _ _ _ _ _ _ _ Q1 e1 ja k e2 bs T u en
      Hfb HT1 Hu_src) as (s' & rhs & j' & Hs' & Hrhs & Hj' & Heq).
    assert (Es : s' = s) by congruence. subst s'.
    assert (Ej : j' = j2) by congruence. subst j'.
    apply cv_FB_gen_ent_image in Hrhs. subst rhs.
    rewrite (cv_FB_gen_tr_fk Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
      nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 k a u c s Hc Hs).
    pose (Dflt := cv_kit_dflt FHx (TRf a)).
    assert (Hpt : forall x e',
              Spec.base_term_type.assoc_lookup V_eq_dec x (qb_gens_of (qb_from b1')) = Some e' ->
              FHx (TRf a x) = inl (Dflt x) /\ PV1 (Dflt x) (t_gen (x, ja, e1))).
    { intros x e' Hx.
      destruct (IH e1 ja b1' x e' Ha ltac:(first [exact Hja|reflexivity]) Hb1'
        (proj1 (Proofs.eval_comp_law_s_split.ecs_gens_in _ _ _) (cv_kit_assoc_in _ _ _ _ Hx)))
        as (t0 & Ht0 & Hp0).
      assert (Ht0' : FHx (TRf a x) = inl t0) by exact Ht0.
      assert (Hd : Dflt x = t0).
      { unfold Dflt, cv_kit_dflt. cbv beta. rewrite Ht0'. reflexivity. }
      rewrite Hd. split; [exact Ht0'|exact Hp0]. }
    exists (ecl_cv_subst Dflt s). split.
    + exact (cv_kit_subst_tf Fk1_eq_dec En1_eq_dec V_eq_dec G3D K3D _ _ _
        (TRf a) Dflt s en Hfs (fun x e' Hx => proj1 (Hpt x e' Hx))).
    + match type of Heq with
      | _ \/ In (Build_inst_eq _ (ecl_cv_subst ?G s)) _ => set (Gf := G) in Heq
      end.
      assert (HFS1 : cv_kit_fsort Fk1_eq_dec En1_eq_dec V_eq_dec
                (sch_fks (inst_sch P1)) (qb_gens_of (qb_from b1')) s = Some en).
      { rewrite Hsch1. exact Hfs. }
      assert (Hgs : forall x e',
                Spec.base_term_type.assoc_lookup V_eq_dec x (qb_gens_of (qb_from b1')) = Some e' ->
                Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec En1_eq_dec P1 e' (Gf x)).
      { intros x e' Hx.
        exact (GOS x ja e1 b1' e'
          He1 Hja_in Hb1' (cv_kit_assoc_in _ _ _ _ Hx)). }
      pose proof (cv_kit_subst_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec G2D K2D Obj_eq_dec En1_eq_dec P1 Gf _ s en HFS1 Hgs) as HsortG.
      assert (Hcong : PV1 (ecl_cv_subst Gf s) (ecl_cv_subst Dflt s)).
      { unfold PV1, Spec.base_saturate_correct.pres_provable.
        eapply Proofs.eval_comp_law_coeval_s_tr_prov_cong.cv_tr_prov_cong; [|exact HsortG].
        intros v Hv.
        destruct (cv_FB_gen_fsort_gens _ _ _ _ _ s en v Hfs Hv) as [e' Hx].
        apply Spec.base_decide_sound.pv_symm. exact (proj2 (Hpt v e' Hx)). }
      destruct Heq as [Heq|Heq].
      * rewrite <- Heq in Hcong. unfold Spec.base_saturate_correct.pres_provable.
        apply Spec.base_decide_sound.pv_symm. exact Hcong.
      * assert (Hsort_gen : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec En1_eq_dec P1 en
            (t_gen (u, j2, e2))).
        { exact (GOS u j2 e2 b1 en
            (HE e2 b1 Hbl) Hj2in Hbl Hu_g). }
        pose proof (cv_FB_gen_ax _ _ _ _ _ _ _ _ _ P1 _ _ en
          (Hes _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (Hbs _ Heq))))))
          Hsort_gen HsortG) as Hax.
        unfold Spec.base_saturate_correct.pres_provable.
        eapply Spec.base_decide_sound.pv_trans.
        -- apply Spec.base_decide_sound.pv_symm. exact Hcong.
        -- apply Spec.base_decide_sound.pv_symm. exact Hax.
  - (* generator *)
    destruct (cv_kit_cv_gen_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 _ _ He2)
      as (v2 & j3 & t3 & b2 & -> & Ht3 & Hj3 & Hb2 & Hv2).
    assert (Ht' : In t3 (sch_ens (q_dst Q2))) by (rewrite <- Hsch; exact Ht3).
    destruct (Proofs.eval_comp_law_coeval_s_tr_sort.cv_tr_sort_blk_ex java_tys obj_test
      nm y ent1_cmp ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hqc t3 Ht')
      as [bQ HbQ].
    destruct (cv_FB_gen_struct java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
      hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hnm Hqc DI QVP ST Hs1 Hf1 Hs2 Hf2 t3 bQ b2 v2 e2
      b1 u en HbQ Hb2 Hv2 Hbl Hin) as (ps & w & Hbp & Hfwd & Hbwd & Hwg).
    pose proof (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HPc w j3 t3 bQ en Ht3 Hj3 HbQ Hwg) as Hgc.
    destruct (cv_kit_sat_gen _ _ _ _ _ _ _ _ _ _ _ SP2 _ _ He2)
      as (x & rr & Hsg & _ & Hkl & _ & Hxin & _ & _).
    assert (Ex : Some x = Some j2) by (rewrite <- Hsg; exact Hsat).
    injection Ex as Ex. subst x.
    unfold ecl_cv_tr. cbn [Spec.base_term.term_fold]. rewrite Hbp, Hfwd.
    exists (t_gen (u, j2, e2)). split.
    { etransitivity;
        [exact (Proofs.eval_coeval_chain_tf.ccc_tf_apply_gen _ _ _ _ _ _ en Hgc)|].
      f_equal.
      exact (cv_FB_gen_F_gen Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
        nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 _ w j3 t3 ps v2 u j2 e2 rr Hbp Hbwd Hsg Hkl). }
    unfold Spec.base_saturate_correct.pres_provable.
    eapply Spec.base_decide_sound.pv_refl;
      [apply Proofs.base_decide_sound.ctx_decl_nil |
       exact (GOS u j2 e2 b1 en
         (HE e2 b1 Hbl) Hxin Hbl (proj2 (Proofs.eval_comp_law_s_split.ecs_gens_in _ _ _) Hin))].
Qed.

Print Assumptions cwf_FB_gen_proof.
