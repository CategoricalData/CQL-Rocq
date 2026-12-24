(* Proofs for piece eval-simp-raw-iso: the three claims esr_same_rows,
   esr_fwd_builds and esr_bwd_fwd_id, kept in their own file so the
   assembly can import them.
   Statement: Spec/eval_simp_raw_iso.v. Each <thm>_proof: <thm>. *)
From Stdlib Require Import List ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.eval_simp_raw_iso.
From CqlCoq Require Spec.eval_inst Spec.eval_inst_simp Spec.eval_trans.
From CqlCoq Require Import Proofs.eval_simp_raw_iso_nv Proofs.base_talg_simplify.
From CqlCoq Require Spec.base_term_type.
Set Warnings "-register-all".
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* A bind that gave a value: both steps gave values. *)
Lemma ev_bind_ok_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (r : Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
    (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (b : B) :
  Spec.eval_inst.ev_bind r f = Spec.eval_inst.ev_ok b ->
  exists a, r = Spec.eval_inst.ev_ok a /\ f a = Spec.eval_inst.ev_ok b.
Proof.
  destruct r as [a | w]; cbn.
  - intro H. exists a. split; [reflexivity | exact H].
  - discriminate.
Qed.

Lemma esr_same_rows_proof : esr_same_rows.
Proof.
  unfold esr_same_rows.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2.
  cbn zeta.
  intros H1 H2.
  unfold Spec.eval_inst.eval_inst in H1.
  unfold Spec.eval_inst_simp.eval_inst_simp in H2.
  apply ev_bind_ok_inv in H1 as (ens1 & E1 & H1).
  apply ev_bind_ok_inv in H2 as (ens2 & E2 & H2).
  rewrite E2 in E1.
  injection E1 as <-.
  apply ev_bind_ok_inv in H1 as (fks1 & _ & H1).
  apply ev_bind_ok_inv in H1 as (atts1 & _ & H1).
  apply ev_bind_ok_inv in H2 as (fks2 & _ & H2).
  apply ev_bind_ok_inv in H2 as (atts2 & _ & H2).
  injection H1 as <-.
  injection H2 as <-.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Core lemmas.                                                        *)
(* ------------------------------------------------------------------ *)

Section Core.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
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
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation row :=
    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Sk Att1).
  Local Abbreviation ttm := (Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation rtm :=
    (Spec.base_term.term V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation simp := (Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj).
  Local Abbreviation row_dec :=
    (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ygen_dec :=
    (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec).

  Lemma run_facts Q T A q (R : simp) o1 o2 :
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
      = Spec.eval_inst.ev_ok o1 ->
    Spec.eval_inst_simp.eval_inst_simp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R q
      = Spec.eval_inst.ev_ok o2 ->
    Spec.eval_inst.evo_talg o1 = A /\
    Spec.eval_inst.evo_talg o2 = Spec.base_talg_simplify.ts_talg R /\
    Spec.eval_inst.evo_ens o1 = Spec.eval_inst.evo_ens o2.
  Proof.
    intros H1 H2.
    unfold Spec.eval_inst.eval_inst in H1.
    unfold Spec.eval_inst_simp.eval_inst_simp in H2.
    apply ev_bind_ok_inv in H1 as (ens1 & E1 & H1).
    apply ev_bind_ok_inv in H2 as (ens2 & E2 & H2).
    rewrite E2 in E1. injection E1 as <-.
    apply ev_bind_ok_inv in H1 as (fks1 & _ & H1).
    apply ev_bind_ok_inv in H1 as (atts1 & _ & H1).
    apply ev_bind_ok_inv in H2 as (fks2 & _ & H2).
    apply ev_bind_ok_inv in H2 as (atts2 & _ & H2).
    injection H1 as <-. injection H2 as <-.
    repeat split; reflexivity.
  Qed.

  (* assoc lookups *)
  Lemma al_map_img {K X Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
      (f : K -> X) (l : list (K * Y)) k :
    Spec.base_term_type.has_key l k ->
    Spec.base_term_type.assoc_lookup dec k
      (map (fun p : K * Y => (fst p, f (fst p))) l) = Some (f k).
  Proof.
    intros [v Hv]. induction l as [|[k' y] l IH]; [destruct Hv|].
    cbn [map Spec.base_term_type.assoc_lookup fst].
    destruct (dec k k') as [->|Hne]; [reflexivity|].
    apply IH. destruct Hv as [Hv|Hv]; [|exact Hv].
    injection Hv as Hk _. congruence.
  Qed.

  (* images of nulls *)
  Lemma sk_image_ok (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj) (reduction : Z)
      (R : simp) y :
    Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
      Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction
      = Spec.base_talg_simplify.ts_ok R ->
    NvEqs V Ty Sym Sk Att1 Obj (Spec.base_talg.talg_eqs A) ->
    In y (map fst (Spec.base_talg.talg_sks A)) ->
    exists u : rtm,
      esr_sk_image (Fk2 := Fk2) (Att2 := Att2) (En2 := En2) (Gen := Gen) (Fk1 := Fk1)
        Att1_eq_dec Sk_eq_dec R y = inl u.
  Proof.
    intros Hs HE Hy.
    pose proof (talg_simplify_partition_proof V Ty Sym Sk Att1 Obj V_eq_dec
      Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction R y Hs) as Hp.
    pose proof (nv_simplify V Ty Sym Sk Att1 Obj Att1_eq_dec Sk_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec A reduction R HE Hs) as Hn.
    apply (proj2 (tsp_mem_iff Ty Sk Att1 Att1_eq_dec Sk_eq_dec y
                    (Spec.base_talg.talg_sks A))) in Hy.
    destruct (proj1 Hp Hy) as [Hm | Hl].
    - unfold esr_sk_image, Spec.base_talg_simplify.ts_value.
      destruct (Spec.base_talg_simplify.ts_lookup Att1_eq_dec Sk_eq_dec
                  (Spec.base_talg_simplify.ts_defs R) y) as [t|] eqn:E.
      + apply tsp_lookup_some in E.
        destruct (nv_reprT_inl V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj t (Hn _ _ E)) as [u Hu].
        rewrite Hu. eexists; reflexivity.
      + rewrite Hm. cbn [Spec.eval_trans.eval_reprT]. eexists; reflexivity.
    - unfold esr_sk_image, Spec.base_talg_simplify.ts_value.
      destruct (Spec.base_talg_simplify.ts_lookup Att1_eq_dec Sk_eq_dec
                  (Spec.base_talg_simplify.ts_defs R) y) as [t|] eqn:E.
      + apply tsp_lookup_some in E.
        destruct (nv_reprT_inl V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj t (Hn _ _ E)) as [u Hu].
        rewrite Hu. eexists; reflexivity.
      + congruence.
  Qed.

  Lemma sk_image_kept (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj) (reduction : Z)
      (R : simp) y :
    Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
      Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction
      = Spec.base_talg_simplify.ts_ok R ->
    In y (map fst (Spec.base_talg.talg_sks (Spec.base_talg_simplify.ts_talg R))) ->
    esr_sk_image (Fk2 := Fk2) (Att2 := Att2) (En2 := En2) (Gen := Gen) (Fk1 := Fk1)
      (Ty := Ty) (Sym := Sym) (V := V) (Obj := Obj)
      Att1_eq_dec Sk_eq_dec R y = inl (Spec.base_term.t_sk y)
    /\ In y (map fst (Spec.base_talg.talg_sks A)).
  Proof.
    intros Hs Hy.
    pose proof (talg_simplify_partition_proof V Ty Sym Sk Att1 Obj V_eq_dec
      Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction R y Hs) as Hp.
    pose proof (proj2 (tsp_mem_iff Ty Sk Att1 Att1_eq_dec Sk_eq_dec y
                    (Spec.base_talg.talg_sks (Spec.base_talg_simplify.ts_talg R))) Hy) as Hm.
    split.
    - unfold esr_sk_image, Spec.base_talg_simplify.ts_value.
      destruct (Spec.base_talg_simplify.ts_lookup Att1_eq_dec Sk_eq_dec
                  (Spec.base_talg_simplify.ts_defs R) y) as [t|] eqn:E.
      + exfalso.
        pose proof (talg_simplify_removed_gone_proof V Ty Sym Sk Att1 Obj V_eq_dec
          Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction R y Hs
          ltac:(rewrite E; discriminate)) as Hg.
        destruct Hg as [Hg _]. congruence.
      + rewrite Hm. reflexivity.
    - exact (proj1 (tsp_mem_iff Ty Sk Att1 Att1_eq_dec Sk_eq_dec y _) (proj2 Hp (or_introl Hm))).
  Qed.

  Local Abbreviation img R y := (esr_sk_image (V:=V) (Ty:=Ty) (Sym:=Sym) (Fk1:=Fk1)
    (Att1:=Att1) (En2:=En2) (Fk2:=Fk2) (Att2:=Att2) (Gen:=Gen) (Sk:=Sk) (Obj:=Obj)
    Att1_eq_dec Sk_eq_dec R y).
  Local Abbreviation imgs R ss := (esr_sk_images (V:=V) (Ty:=Ty) (Sym:=Sym) (Fk1:=Fk1)
    (Att1:=Att1) (En2:=En2) (Fk2:=Fk2) (Att2:=Att2) (Gen:=Gen) (Sk:=Sk) (Obj:=Obj)
    Att1_eq_dec Sk_eq_dec R ss).

  Lemma images_ok (R : simp) (ss : list (ygen * Ty)) :
    (forall y, In y (map fst ss) -> exists u, img R y = inl u) ->
    exists l, imgs R ss = inl l.
  Proof.
    induction ss as [|[y t] ss IH]; intro H; cbn [esr_sk_images].
    - eexists; reflexivity.
    - destruct (H y (or_introl eq_refl)) as [u Hu]. rewrite Hu.
      destruct (IH (fun y0 Hy0 => H y0 (or_intror Hy0))) as [l Hl]. rewrite Hl.
      eexists; reflexivity.
  Qed.

  Lemma images_lookup (R : simp) (ss : list (ygen * Ty)) l y u :
    imgs R ss = inl l ->
    Spec.base_term_type.assoc_lookup ygen_dec y l = Some u ->
    img R y = inl u.
  Proof.
    revert l. induction ss as [|[y0 t] ss IH]; intros l H Hl; cbn [esr_sk_images] in H.
    - injection H as <-. discriminate.
    - destruct (img R y0) as [u0|e] eqn:E0; [|discriminate].
      destruct (imgs R ss) as [l'|e] eqn:E1; [|discriminate].
      injection H as <-.
      cbn [Spec.base_term_type.assoc_lookup] in Hl.
      destruct (ygen_dec y y0) as [->|Hne].
      + injection Hl as <-. exact E0.
      + exact (IH l' eq_refl Hl).
  Qed.

  Lemma images_has (R : simp) (ss : list (ygen * Ty)) l y :
    imgs R ss = inl l -> In y (map fst ss) ->
    Spec.base_term_type.has_key l y.
  Proof.
    revert l. induction ss as [|[y0 t] ss IH]; intros l H Hy; cbn [esr_sk_images map In fst] in *.
    - destruct Hy.
    - destruct (img R y0) as [u0|e] eqn:E0; [|discriminate].
      destruct (imgs R ss) as [l'|e] eqn:E1; [|discriminate].
      injection H as <-.
      destruct Hy as [<-|Hy].
      + exists u0. left. reflexivity.
      + destruct (IH l' eq_refl Hy) as [v Hv]. exists v. right. exact Hv.
  Qed.

  Lemma fwd_gens_lookup (gs : list (row * En2)) r :
    Spec.base_term_type.has_key gs r ->
    Spec.base_term_type.assoc_lookup row_dec r
      (map (fun p : row * En2 => (fst p, Spec.base_term.t_gen (fst p))) gs)
    = Some (Spec.base_term.t_gen (V:=V) (Ty:=Ty) (Sym:=Sym) (Fk:=Fk2) (Att:=Att2)
              (Sk:=ygen) (Obj:=Obj) r).
  Proof.
    exact (al_map_img row_dec (fun r => Spec.base_term.t_gen (V:=V) (Ty:=Ty) (Sym:=Sym) (Fk:=Fk2) (Att:=Att2)
              (Sk:=ygen) (Obj:=Obj) r) gs r).
  Qed.

  Local Abbreviation pres :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation tf :=
    (Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 row ygen row ygen Obj).

  Lemma has_key_lookup {K X Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
      (l : list (K * Y)) (k : K) :
    Spec.base_term_type.has_key l k ->
    exists u, Spec.base_term_type.assoc_lookup dec k l = Some u.
  Proof.
    intros [v Hv]. induction l as [|[k' y] l IH]; [destruct Hv|].
    cbn [Spec.base_term_type.assoc_lookup fst].
    destruct (dec k k') as [->|Hne]; [eexists; reflexivity|].
    apply IH. destruct Hv as [Hv|Hv]; [|exact Hv].
    injection Hv as Hk _. congruence.
  Qed.

  Lemma bwd_gens_comp (P2 P1 : pres) (F : tf) (gs : list (row * En2)) :
    (forall g, In g (map fst gs) ->
       Spec.base_term_type.has_key (Spec.base_instance.inst_gens P2) g /\
       Spec.base_transform.tf_gen_img row_dec F g
         = Some (Spec.base_term.t_gen (V:=V) (Ty:=Ty) (Sym:=Sym) (Fk:=Fk2)
              (Att:=Att2) (Sk:=ygen) (Obj:=Obj) g)) ->
    Spec.base_transform_id_comp.tc_gens row_dec row_dec ygen_dec
      (esr_bwd P2 P1) F gs
    = inl (map (fun p : row * En2 => (fst p, Spec.base_term.t_gen (V:=V) (Ty:=Ty)
              (Sym:=Sym) (Fk:=Fk2) (Att:=Att2) (Sk:=ygen) (Obj:=Obj) (fst p))) gs).
  Proof.
    induction gs as [|[g e] gs IH]; intro H; cbn [Spec.base_transform_id_comp.tc_gens].
    - reflexivity.
    - destruct (H g (or_introl eq_refl)) as [Hk Hi].
      assert (Hb : Spec.base_transform.tf_gen_img row_dec (esr_bwd P2 P1) g
        = Some (Spec.base_term.t_gen (V:=V) (Ty:=Ty) (Sym:=Sym) (Fk:=Fk2)
              (Att:=Att2) (Sk:=ygen) (Obj:=Obj) g)).
      { unfold Spec.base_transform.tf_gen_img. cbn [Spec.base_transform.tf_gens esr_bwd].
        exact (al_map_img row_dec _ _ g Hk). }
      rewrite Hb. cbn [Spec.base_transform.tf_apply]. rewrite Hi.
      rewrite (IH (fun g0 Hg0 => H g0 (or_intror Hg0))). reflexivity.
  Qed.

  Lemma bwd_sks_comp (P2 P1 : pres) (F : tf) (ss : list (ygen * Ty)) :
    (forall y, In y (map fst ss) ->
       Spec.base_term_type.has_key (Spec.base_instance.inst_sks P2) y /\
       Spec.base_transform.tf_sk_img ygen_dec F y
         = Some (Spec.base_term.t_sk (V:=V) (Ty:=Ty) (Sym:=Sym) (Fk:=Fk2)
              (Att:=Att2) (Gen:=row) (Obj:=Obj) y)) ->
    Spec.base_transform_id_comp.tc_sks ygen_dec row_dec ygen_dec
      (esr_bwd P2 P1) F ss
    = inl (map (fun p : ygen * Ty => (fst p, Spec.base_term.t_sk (V:=V) (Ty:=Ty)
              (Sym:=Sym) (Fk:=Fk2) (Att:=Att2) (Gen:=row) (Obj:=Obj) (fst p))) ss).
  Proof.
    induction ss as [|[g e] ss IH]; intro H; cbn [Spec.base_transform_id_comp.tc_sks].
    - reflexivity.
    - destruct (H g (or_introl eq_refl)) as [Hk Hi].
      assert (Hb : Spec.base_transform.tf_sk_img ygen_dec (esr_bwd P2 P1) g
        = Some (Spec.base_term.t_sk (V:=V) (Ty:=Ty) (Sym:=Sym) (Fk:=Fk2)
              (Att:=Att2) (Gen:=row) (Obj:=Obj) g)).
      { unfold Spec.base_transform.tf_sk_img. cbn [Spec.base_transform.tf_sks esr_bwd].
        exact (al_map_img ygen_dec _ _ g Hk). }
      rewrite Hb. cbn [Spec.base_transform.tf_apply]. rewrite Hi.
      rewrite (IH (fun g0 Hg0 => H g0 (or_intror Hg0))). reflexivity.
  Qed.

End Core.

Lemma esr_fwd_builds_proof : esr_fwd_builds.
Proof.
  unfold esr_fwd_builds.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2.
  cbn zeta.
  intros Hsimp Hraw Hsrun Heq1 Heq2.
  destruct (run_facts V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q R o1 o2 Hraw Hsrun)
    as (Ht1 & Ht2 & Hens).
  pose proof (eqs_nv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 e1 Heq1) as HE.
  rewrite Ht1 in HE.
  destruct ((images_ok V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Att1_eq_dec Sk_eq_dec) R
    (Spec.base_instance.inst_sks (Spec.eval_trans.eval_inst_pres Q o1 e1)))
    as [l Hl].
  { intros y Hy. cbn in Hy. rewrite Ht1 in Hy.
    exact ((sk_image_ok V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec Obj_eq_dec) A reduction R y Hsimp HE Hy). }
  eexists. split.
  - unfold esr_fwd. rewrite Hl. reflexivity.
  - intros r en Hr. cbn [Spec.base_transform.tf_gen_img Spec.base_transform.tf_gens].
    apply (fwd_gens_lookup V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec). exists en. exact Hr.
Qed.

Lemma esr_bwd_fwd_id_proof : esr_bwd_fwd_id.
Proof.
  unfold esr_bwd_fwd_id.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2 F PE_eq_dec.
  cbn zeta.
  intros Hsimp Hraw Hsrun Heq1 Heq2 Hfwd.
  destruct (run_facts V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q R o1 o2 Hraw Hsrun)
    as (Ht1 & Ht2 & Hens).
  unfold esr_fwd in Hfwd.
  destruct (esr_sk_images Att1_eq_dec Sk_eq_dec R
    (Spec.base_instance.inst_sks (Spec.eval_trans.eval_inst_pres Q o1 e1)))
    as [ss|e] eqn:Hss; [|discriminate].
  injection Hfwd as Hfwd. subst F.
  assert (Hg : Spec.base_instance.inst_gens (Spec.eval_trans.eval_inst_pres Q o1 e1)
             = Spec.base_instance.inst_gens (Spec.eval_trans.eval_inst_pres Q o2 e2)).
  { cbn [Spec.eval_trans.eval_inst_pres Spec.base_instance.inst_gens].
    unfold Spec.eval_trans.eval_inst_gens. rewrite Hens. reflexivity. }

  assert (Hs1 : Spec.base_instance.inst_sks (Spec.eval_trans.eval_inst_pres Q o1 e1)
             = Spec.base_talg.talg_sks A).
  { cbn [Spec.eval_trans.eval_inst_pres Spec.base_instance.inst_sks]. rewrite Ht1. reflexivity. }
  assert (Hs2 : Spec.base_instance.inst_sks (Spec.eval_trans.eval_inst_pres Q o2 e2)
             = Spec.base_talg.talg_sks (Spec.base_talg_simplify.ts_talg R)).
  { cbn [Spec.eval_trans.eval_inst_pres Spec.base_instance.inst_sks]. rewrite Ht2. reflexivity. }
  assert (Hin : forall (K X : Type) (l : list (K * X)) k, In k (map fst l) ->
                  Spec.base_term_type.has_key l k).
  { intros K X l k Hk. apply in_map_iff in Hk. destruct Hk as [[k' x] [Hk Hx]].
    cbn in Hk. subst k'. exists x. exact Hx. }
  exists (Spec.base_transform_id_comp.tf_id (Spec.eval_trans.eval_inst_pres Q o2 e2)).
  split.
  - unfold Spec.base_transform_id_comp.tf_comp.
    cbn [Spec.base_transform.tf_dst Spec.base_transform.tf_src].
    destruct (PE_eq_dec _ _) as [_|n]; [|exfalso; apply n; reflexivity].
    rewrite (bwd_gens_comp V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.eval_trans.eval_inst_pres Q o2 e2) (Spec.eval_trans.eval_inst_pres Q o1 e1)).
    + rewrite (bwd_sks_comp V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        (Spec.eval_trans.eval_inst_pres Q o2 e2) (Spec.eval_trans.eval_inst_pres Q o1 e1)).
      * reflexivity.
      * intros y Hy. split.
        -- exact (Hin _ _ _ _ Hy).
        -- unfold Spec.base_transform.tf_sk_img. cbn [Spec.base_transform.tf_sks].
           assert (Hy2 : In y (map fst (Spec.base_instance.inst_sks (Spec.eval_trans.eval_inst_pres Q o2 e2)))) by exact Hy.
           clear Hy. rename Hy2 into Hy. rewrite Hs2 in Hy.
           destruct (sk_image_kept V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction R y Hsimp Hy) as [Hi HA].
           assert (HA' : In y (map fst (Spec.base_instance.inst_sks (Spec.eval_trans.eval_inst_pres Q o1 e1)))).
           { rewrite Hs1. exact HA. }
           destruct (@has_key_lookup _ unit _ (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) ss y
             (images_has V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Att1_eq_dec Sk_eq_dec R _ ss y Hss HA')) as [u Hu].
           
           pose proof (images_lookup V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Att1_eq_dec Sk_eq_dec R _ ss y u Hss Hu) as Hl.
           rewrite Hi in Hl. injection Hl as <-. exact Hu.
    + intros g Hgk. split.
      * exact (Hin _ _ _ _ Hgk).
      * cbn [Spec.base_transform.tf_gen_img Spec.base_transform.tf_gens].
        apply (fwd_gens_lookup V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
        change (Spec.base_term_type.has_key (Spec.base_instance.inst_gens (Spec.eval_trans.eval_inst_pres Q o1 e1)) g).
        rewrite Hg. exact (Hin _ _ _ _ Hgk).
  - repeat split; reflexivity.
Qed.
