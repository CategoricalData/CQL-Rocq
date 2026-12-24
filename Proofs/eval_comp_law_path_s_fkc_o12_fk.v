(* Piece eval-comp-law: proof of the step ecl_fkc_o12_fk of
   eval_comp_law_path_iface.v. Statement unchanged. Route as in
   eval_comp_law_o12_s_entry.v (evf_fk_of_row), then evf_fk_decomp. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_term_type Spec.base_transform.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.eval_query_comp Spec.base_schema_check Spec.eval_inst_valid.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_inst_valid_fks
  Proofs.eval_comp_law_path_iface.

Lemma ecl_fkc_o12_fk_klk {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = Spec.base_term_type.assoc_lookup dec k l.
Proof.
  induction l as [|[k' x] l IH]; cbn; [reflexivity|].
  destruct (dec k k') as [_|_]; [reflexivity | exact IH].
Qed.

Lemma ecl_fkc_o12_fk_key_of_evv {R X : Type}
    (dec : forall x y : R, {x = y} + {x <> y})
    (eqb : R -> R -> bool) (Heqb : forall r s, eqb r s = true <-> r = s)
    (r : R) (l : list (R * X)) (x : X) :
  Spec.eval_inst_valid.evv_row_lookup eqb r l = Some x ->
  Spec.base_saturate.key_lookup dec r l = Some x.
Proof.
  induction l as [|[r' v] l IH]; cbn; [discriminate|].
  destruct (eqb r r') eqn:E.
  - intro H. injection H as <-.
    destruct (dec r r') as [_|Hn].
    + reflexivity.
    + exfalso. apply Heqb in E. exact (Hn E).
  - destruct (dec r r') as [Hd|_].
    + exfalso. assert (eqb r r' = true) as E' by (apply Heqb; exact Hd).
      congruence.
    + exact IH.
Qed.

Lemma ecl_fkc_o12_fk_f2map {A B C : Type} (R : B -> C -> Prop) (S : A -> C -> Prop)
    (f : A -> B) (l : list A) (cs : list C) :
  Forall2 R (map f l) cs ->
  (forall a c, In a l -> R (f a) c -> S a c) -> Forall2 S l cs.
Proof.
  revert cs. induction l as [|a l IH]; intros cs HF Hs; cbn in HF.
  - inversion HF. constructor.
  - inversion HF as [|x y l' cs' Hxy HF' E1 E2]; subst.
    constructor.
    + apply Hs; [left; reflexivity|exact Hxy].
    + apply IH; [exact HF'|]. intros a' c Ha Hr. apply Hs; [right; exact Ha|exact Hr].
Qed.

Lemma ecl_fkc_o12_fk_mem {V Ty En1 : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (l : list (V * (En1 + Ty))) v :
  qb_sks_of l = [] -> In v (map fst l) ->
  existsb (fun y => if V_eq_dec v y then true else false) (map fst (qb_gens_of l)) = true.
Proof.
  induction l as [|[x [en|ty]] l IH]; cbn; intros Hs Hin; [contradiction| |discriminate Hs].
  destruct (V_eq_dec v x) as [_|Hn]; [reflexivity|].
  cbn. destruct Hin as [->|Hin]; [contradiction Hn; reflexivity|].
  apply IH; assumption.
Qed.

Lemma ecl_fkc_o12_fk_src {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) k t e1 e2 b2 :
  q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl t ->
  Spec.base_term_type.assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e1, e2) ->
  q_block_of En2_eq_dec Q e2 = Some b2 ->
  Spec.base_transform.tf_src t = qb_frozen (q_src Q) b2.
Proof.
  unfold q_fk_transform. intros H Hk Hb. rewrite Hk, Hb in H.
  destruct (q_block_of En2_eq_dec Q e1); [|discriminate H].
  destruct (q_fk_of Fk2_eq_dec Q k); [|discriminate H].
  injection H as <-. reflexivity.
Qed.

Theorem ecl_fkc_o12_fk_proof : ecl_fkc_o12_fk.
Proof.
  unfold ecl_fkc_o12_fk.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1
    d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12.
  intros Hctx k e e' R b2' t2 Hk He HR Hb2 Ht2.
  unfold ecl_pth_ctx in Hctx.
  destruct Hctx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  unfold ecl_out_view in HR |- *.
  cbn [vw_rows vw_fk] in HR |- *.
  rewrite ecl_fkc_o12_fk_klk in HR.
  pose proof Hk as Hk0.
  rewrite ecl_fkc_o12_fk_klk in Hk.
  destruct (Spec.base_term_type.assoc_lookup En3_eq_dec e
              (Spec.eval_inst.evo_ens o12)) as [[vs rs]|] eqn:Hl;
    cbn in HR; [|contradiction].
  destruct (evf_fk_of_row V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
              (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
              (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec
              _ _ _ _ _ H16
              e vs rs R k e' Hl HR Hk) as [fl [yv [Efl [Ey Heval]]]].
  destruct (evf_fk_decomp V_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
              (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Q2 T2 A2 k R yv e e' Heval Hk)
    as [t [b2 [cells [Et [Eb [HF Eyv]]]]]].
  pose proof Ht2 as Et'.
  rewrite Et in Ht2. injection Ht2 as <-.
  pose proof Hb2 as Hb2c.
  rewrite Eb in Hb2. injection Hb2 as <-.
  exists cells. split.
  - rewrite (ecl_fkc_o12_fk_key_of_evv _ _
               (evf_row_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                  Att2_eq_dec En3_eq_dec
                  (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                     Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
                  (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec)
               _ _ _ Efl).
    cbn beta iota.
    rewrite ecl_fkc_o12_fk_klk. rewrite Ey. rewrite Eyv. reflexivity.
  - unfold ecl_query_ok in H4.
    destruct H4 as (_ & _ & _ & _ & _ & Hsks & _).
    pose proof (Hsks _ _ Hb2c) as Hs0.
    refine (ecl_fkc_o12_fk_f2map _ _ fst _ _ HF _).
    intros [v s] c Hin Hc. cbn [fst] in Hc.
    unfold evf_cell_ok in Hc. destruct Hc as [Hfc [u [Hu Htr]]].
    split; [exact Hfc|].
    intros img Himg.
    assert (Hm : Spec.eval_inst.ev_mem V V_eq_dec v
                   (map fst (inst_gens (Spec.base_transform.tf_src t))) = true).
    { unfold Spec.eval_inst.ev_mem.
      rewrite (ecl_fkc_o12_fk_src En3_eq_dec Fk3_eq_dec Q2 k t e e' b2 Et' Hk Hb2c).
      unfold qb_frozen. cbn [inst_gens].
      apply ecl_fkc_o12_fk_mem; [exact Hs0|].
      apply in_map_iff. exists (v, s). split; [reflexivity|exact Hin]. }
    rewrite Hm in Hu.
    unfold Spec.base_transform.tf_gen_img in Himg. cbn [fst] in Himg. rewrite Himg in Hu. injection Hu as <-.
    exact Htr.
Qed.

Print Assumptions ecl_fkc_o12_fk_proof.
