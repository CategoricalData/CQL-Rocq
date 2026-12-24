(* Step ecl_oe_where_val of eval-comp-law: the WHERE
   equations of a row's block hold on the row under VAL. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_query_check Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_collage Spec.base_transform
  Spec.pi_inst Spec.base_typeside Spec.base_sig.
From CqlCoq Require Proofs.base_term Proofs.base_term_type Proofs.eval_query_check
  Proofs.sort_with_check_agree Proofs.check_sort_to_sort_of
  Proofs.eval_inst_valid_where.
From CqlCoq Require Import Proofs.eval_inst_valid_rows Proofs.eval_inst_valid_parta
  Proofs.eval_comp_law_s_where_q2 Proofs.eval_comp_law_s_where_q_sat.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_loop
  Proofs.eval_comp_law_o12_iface Proofs.eval_comp_law_path_iface
  Proofs.eval_comp_law_o1eqs_iface.
From CqlCoq Require Proofs.eval_comp_law_s_rows_o Proofs.eval_comp_law_s_rows_o1
  Proofs.eval_comp_law_s_block Proofs.eval_comp_law_s_where_q1.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma oe_where_val_kl_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (dec k k') as [->|_]; intro H.
  - injection H as ->. left. reflexivity.
  - right. exact (IH H).
Qed.

(* the row of a representative *)
Lemma oe_where_val_repr_nf {V Ty Sym En Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T ->
  forall n u, sat_repr T n = Some u ->
    Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec T u = Some n.
Proof.
  intros (_ & H2 & H3 & H4 & _) n u Hr.
  unfold sat_repr in Hr.
  destruct (key_lookup Nat.eq_dec n (sat_rows T)) as [[en u']|] eqn:Hk;
    [|discriminate].
  assert (Hu : u' = u) by congruence. subst u'.
  pose proof (oe_where_val_kl_in _ _ _ _ Hk) as Hin.
  destruct (H3 en u (H2 n en u Hin)) as (x & rr & Hx & Hxin & Hp).
  rewrite Hx. f_equal. symmetry.
  exact (H4 n x en en u rr Hin Hxin Hp).
Qed.

(* provably equal entity terms have one row *)
Lemma oe_where_val_prov_nf {V Ty Sym En Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T ->
  forall en l r',
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I))
      [] l = Some (inr en) ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I))
      [] r' = Some (inr en) ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I))
      [] l r' ->
    Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec T l
    = Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec T r'.
Proof.
  intros (_ & _ & H3 & H4 & _) en l r' Hl Hr Hp.
  destruct (H3 en l Hl) as (x & rl & Hx & Hxin & Hpl).
  destruct (H3 en r' Hr) as (y & rr & Hy & Hyin & Hpr).
  rewrite Hx, Hy. f_equal.
  refine (H4 x y en en rl rr Hxin Hyin _).
  unfold Spec.base_saturate_correct.pres_provable in *.
  eapply Spec.base_decide_sound.pv_trans.
  - apply Spec.base_decide_sound.pv_symm. exact Hpl.
  - eapply Spec.base_decide_sound.pv_trans; [exact Hp|exact Hpr].
Qed.

(* VAL on a row without cells *)
Lemma oe_where_val_nil {V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) :
  er_cells r = [] ->
  forall t, ecl_oe_val V_eq_dec Fk_eq_dec T r t = None.
Proof.
  intro H. induction t as [x|f args|a arg IH|k arg IH|g|s|o ty]; try reflexivity.
  - unfold ecl_oe_val in *. cbn [term_fold]. rewrite IH. reflexivity.
  - unfold ecl_oe_val. cbn [term_fold]. rewrite H. reflexivity.
Qed.

(* a term of a type sort has no value *)
Lemma oe_where_val_ty_none {V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 Cls : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En1 Sym Fk1 Att1 V V Cls)
    (t : term V Ty Sym Fk1 Att1 V V Obj) ty :
  has_sort obj_test D [] [] t (s_ty ty) ->
  ecl_oe_val V_eq_dec Fk_eq_dec T r t = None.
Proof.
  intro H. inversion H; subst; reflexivity.
Qed.

(* VAL is sat_nf of the reading *)
Lemma oe_where_val_trans {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (done : list V)
    (Hnf : forall n u, sat_repr T n = Some u ->
             Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec T u = Some n)
    (Hcells : forall g c, assoc_lookup V_eq_dec g (er_cells r) = Some c ->
                exists n, c = inl n) :
  forall (t : term V Ty Sym Fk1 Att1 V V Obj) u,
    E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r done t
      = E.ev_ok (Some u) ->
    ecl_oe_val V_eq_dec Fk_eq_dec T r t
    = Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec T u.
Proof.
  intro t.
  induction t as [x|f args|a arg IH|k arg IH|g|s|o ty]; intros u H;
    cbn [E.ev_trans1] in H.
  - discriminate H.
  - unfold E.ev_bind in H.
    lazymatch type of H with
    | context [match ?X with _ => _ end] =>
        destruct X as [o|w] eqn:E1
    end; cbn [E.ev_bind] in H; [|discriminate H].
    destruct o as [args'|]; [|discriminate H].
    injection H as <-. reflexivity.
  - destruct (E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                V_eq_dec T r done arg) as [o|w] eqn:E1; cbn [E.ev_bind] in H;
      [|discriminate H].
    destruct o as [u'|]; [|discriminate H].
    injection H as <-. reflexivity.
  - destruct (E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                V_eq_dec T r done arg) as [o|w] eqn:E1; cbn [E.ev_bind] in H;
      [|discriminate H].
    destruct o as [u'|]; [|discriminate H].
    injection H as <-.
    unfold ecl_oe_val in *. cbn [term_fold Spec.base_saturate_correct.sat_nf].
    rewrite (IH u' eq_refl). reflexivity.
  - destruct (E.ev_mem V V_eq_dec g done); [|discriminate H].
    unfold E.ev_cell_row, E.ev_cell, E.ev_repr in H.
    destruct (assoc_lookup V_eq_dec g (er_cells r)) as [c|] eqn:Hc;
      cbn in H; [|discriminate H].
    destruct c as [n|tt]; cbn in H; [|discriminate H].
    destruct (sat_repr T n) as [u0|] eqn:Hu; cbn in H; [|discriminate H].
    injection H as <-.
    unfold ecl_oe_val. cbn [term_fold]. rewrite Hc. rewrite (Hnf n u0 Hu).
    reflexivity.
  - destruct (E.ev_mem V V_eq_dec s done); [|discriminate H].
    unfold E.ev_cell in H.
    destruct (assoc_lookup V_eq_dec s (er_cells r)) as [c|] eqn:Hc;
      cbn in H; [|discriminate H].
    destruct (Hcells _ _ Hc) as [n ->]. cbn in H. discriminate H.
  - injection H as <-. reflexivity.
Qed.

Section Qok.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj Cls : Type}.
  Context (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
          (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
          (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
          (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
          (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
          (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
          (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
          (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
          (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
          (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
          (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
          (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).
  Context (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
          (D1 : term_decls Ty En Sym Fk Att Gen1 Sk1 Cls)
          (h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj).

  Local Abbreviation ap := (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h).

  Lemma oe_where_val_qok
      (Hsig : td_sig D1 = Spec.base_typeside.ts_sig
                            (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch I)))
      (Hatts : td_atts D1 = Spec.base_schema.sch_atts (Spec.base_instance.inst_sch I))
      (Hfks : td_fks D1 = Spec.base_schema.sch_fks (Spec.base_instance.inst_sch I))
      (Hsk : td_sks D1 = [])
      (Hsorts : Spec.base_sig.sig_sorts (Spec.base_typeside.ts_sig
                  (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch I))) = [])
      (Hg : forall g en, maps_to (td_gens D1) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u
                /\ Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     (Spec.base_saturate_correct.col_theory
                        (Spec.base_collage.inst_collage I)) [] u = Some (inr en)) :
    forall lhs rhs s l r,
      has_sort obj_test D1 [] [] lhs s -> has_sort obj_test D1 [] [] rhs s ->
      ap lhs = inl l -> ap rhs = inl r ->
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I))
        [] l = Some (Proofs.check_sort_to_sort_of.csso_osw s)
      /\ Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I))
        [] r = Some (Proofs.check_sort_to_sort_of.csso_osw s).
  Proof.
    intros lhs rhs s l r Hl Hr El Er.
    pose proof (Proofs.check_sort_to_sort_of.csso_tbl_inst java_tys Ty_eq_dec Sym_eq_dec
                  Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec I
                  (@nil (Obj * Ty)))
      as (Tsym & Tatt & Tfk & _ & _ & Tobj).
    assert (Hg' : forall g en, maps_to (td_gens D1) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u
                /\ Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     (Spec.base_collage.kb_syms_of
                        (Spec.pi_inst.pi_dec_collage I []))
                     [] u = Some (inr en)).
    { intros g en Hm. destruct (Hg g en Hm) as (u & Hu1 & Hu2). exists u.
      split; [exact Hu1|exact Hu2]. }
    assert (Hinc : forall t : term V Ty Sym Fk Att Gen1 Sk1 Obj, has_sort obj_test D1 [] [] t s ->
              incl (Spec.base_collage.term_objs t) []).
    { intros t Ht p Hp. exfalso.
      destruct (Proofs.eval_inst_valid_where.evw_objs_ok obj_test D1 t s Ht p Hp)
        as (Hs & _).
      rewrite Hsig, Hsorts in Hs. exact Hs. }
    assert (Hsym : forall f dom cod,
              maps_to (Spec.base_sig.sig_syms (td_sig D1)) f (dom, cod) -> _)
      by (intros f dom cod Hm; rewrite Hsig in Hm; exact (Tsym f dom cod Hm)).
    assert (Hatt : forall a en ty, maps_to (td_atts D1) a (en, ty) -> _)
      by (intros a en ty Hm; rewrite Hatts in Hm; exact (Tatt a en ty Hm)).
    assert (Hfk : forall k en1 en2, maps_to (td_fks D1) k (en1, en2) -> _)
      by (intros k en1 en2 Hm; rewrite Hfks in Hm; exact (Tfk k en1 en2 Hm)).
    pose proof (Proofs.eval_inst_valid_where.evw_sort obj_test V_eq_dec Ty_eq_dec
                  En_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec D1 h
                  _ (@nil (Obj * Ty)) Hsym Hatt Hfk Tobj Hsk Hg') as HS.
    pose proof (HS lhs s Hl (Hinc lhs Hl) l El) as Sl.
    pose proof (HS rhs s Hr (Hinc rhs Hr) r Er) as Sr.
    unfold Spec.base_decide_sound.sort_of. cbn. split; assumption.
  Qed.
End Qok.

Lemma oe_where_val_assoc_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (c : X) (l : list (K * X)) :
  assoc_lookup dec k l = Some c -> In (k, c) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (dec k k') as [->|_]; intro H.
  - injection H as ->. left. reflexivity.
  - right. exact (IH H).
Qed.

Lemma oe_where_val_cells {V Ty Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (ks : list V) (xs : list nat) g c :
  assoc_lookup V_eq_dec g (rev (combine ks
     (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk Att Gen Sk Obj)) xs)))
    = Some c -> exists n, c = inl n.
Proof.
  intro H. apply oe_where_val_assoc_in in H.
  apply in_rev in H. apply in_combine_r in H.
  apply in_map_iff in H as (n & Hn & _). exists n. symmetry. exact Hn.
Qed.

Theorem ecl_oe_where_val_proof : ecl_oe_where_val.
Proof.
  unfold ecl_oe_where_val.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hctx e b r weq Hb Hrin Hweq.
  destruct Hctx as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hts1 & Hts2 & Hts3 & Hsks
    & Hsch & Hinst & Hans & Ho & Ho1 & Hread & Ho12).
  (* the entity is an entity of Q1's target *)
  assert (Hent : In e (sch_ens (q_dst Q1))).
  { unfold E.eval_inst in Ho1.
    apply ecl_bind_inv in Ho1 as [ens [Hens Ho1]]. cbn zeta beta in Ho1.
    apply ecl_bind_inv in Ho1 as [fks [_ Ho1]]. cbn beta in Ho1.
    apply ecl_bind_inv in Ho1 as [atts [_ Ho1]]. cbn beta in Ho1.
    inversion Ho1; subst.
    unfold E.ev_ens in Hens.
    cbn [Spec.eval_comp_law.ecl_out_view Spec.eval_comp_law.vw_rows
         Spec.eval_inst.evo_ens] in Hrin.
    destruct (key_lookup En2_eq_dec e ens) as [p|] eqn:Hkl; [|contradiction].
    pose proof (oe_where_val_kl_in _ _ _ _ Hkl) as Hkin.
    destruct (ecl_map_in _ _ _ Hens (e, p) Hkin) as [a [Ha Hfa]].
    pose proof (Proofs.eval_comp_law_s_rows_o.ro_ens_fst V_eq_dec En1_eq_dec En2_eq_dec T q Q1 a (e, p) Hfa)
      as Hfa'.
    cbn in Hfa'. subst a. exact Ha. }
  pose proof (Proofs.eval_comp_law_s_rows_o1.ecl_s_rows_o1_proof
    Proofs.eval_comp_law_s_block.ecl_s_block_proof
    Proofs.eval_comp_law_s_where_q1.ecl_s_where_q1_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2
    qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12
    Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12 e Hent) as (b' & Hb' & Hiff).
  rewrite Hb in Hb'. injection Hb' as <-.
  destruct (proj1 (Hiff r) Hrin) as (Hfit & Hcase).
  pose proof Hfit as (xs & _ & Hrr).
  assert (Hcells : forall g c, assoc_lookup V_eq_dec g (er_cells r) = Some c ->
                    exists n, c = inl n).
  { intros g c. rewrite Hrr. cbn [er_cells]. apply oe_where_val_cells. }
  assert (Hc : qb_from b = [] \/ qb_from b <> []).
  { destruct (qb_from b); [left; reflexivity|right; discriminate]. }
  destruct Hc as [Hnil|Hne].
  { assert (Hn0 : er_cells r = []).
    { rewrite Hrr. cbn [er_cells]. rewrite Hnil. reflexivity. }
    rewrite (oe_where_val_nil V_eq_dec Fk1_eq_dec T r Hn0 (ieq_lhs weq)).
    rewrite (oe_where_val_nil V_eq_dec Fk1_eq_dec T r Hn0 (ieq_rhs weq)).
    reflexivity. }
  destruct Hcase as [Hc|Hhold]; [exfalso; exact (Hne Hc)|].
  pose proof (ecl_where_q_sat_presents java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec d fuel I T A Hinst) as Hsat.
  pose proof (oe_where_val_repr_nf V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec I T Hsat) as Hnf.
  assert (Hmain : forall w, In w (qb_where b) ->
            ecl_oe_val V_eq_dec Fk1_eq_dec T r (ieq_lhs w)
            = ecl_oe_val V_eq_dec Fk1_eq_dec T r (ieq_rhs w)).
  2:{ exact (Hmain weq Hweq). }
  unfold ecl_query_ok in Hqok1.
  destruct Hqok1 as (Hts & Hwf1 & Hwf2 & Hdr & Hchk & Hsks1 & Hnd1).
  destruct (ecl_where_q_sat_presents java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              d fuel I T A Hinst) as (Hndr & Hen & _).
  pose proof (Hsorted := proj1 (proj2
    (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1 En2
       Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
       Att2_eq_dec d_of1 qfuel fk_dv1 false Q1 (or_introl Hchk)))).
  destruct (Hsorted e b Hb) as (_ & _ & Hws).
  pose proof (Hsk' := Hsks1 e b Hb).
  pose proof (Hnd' := Hnd1 e b Hb).
  set (D1 := Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls
               java_tys (q_src Q1) b).
  assert (Hdg : td_gens D1 = qb_gens_of (qb_from b)) by reflexivity.
  (* representatives of the cells *)
  assert (Hrep : forall g en, In (g, inl en) (qb_from b) ->
            exists x u, assoc_lookup V_eq_dec g (er_cells r)
                          = Some (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)
              /\ sat_repr T x = Some u /\ In (x, (en, u)) (sat_rows T)).
  { intros g en Hin.
    destruct (wq_cells V_eq_dec En1_eq_dec T (qb_from b) e r Hnd' Hfit g en Hin)
      as (x & Hc & Hx).
    destruct (evp_sat_en_row En1_eq_dec T en x Hx) as [u Hrow].
    exists x, u. split; [exact Hc|]. split; [|exact Hrow].
    exact (evp_sat_repr T x en u Hndr Hrow). }
  destruct (Proofs.eval_comp_law_s_where_q1.wq1_choice V_eq_dec (qb_gens_of (qb_from b))
              (fun g u => exists x, assoc_lookup V_eq_dec g (er_cells r)
                  = Some (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)
                  /\ sat_repr T x = Some u)) as [l Hl].
  { intros g en Hin. destruct (Hrep g en (wq_gens_in _ _ _ Hin)) as (x & u & Hc & Hr & _).
    exists u, x. split; assumption. }
  set (h := Spec.base_transform.Build_transform (qb_frozen (q_src Q1) b) I l []).
  assert (Hgv : forall g en, maps_to (td_gens D1) g en ->
            exists u, E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                        V_eq_dec T r (rev (map fst (qb_from b))) (t_gen g) = E.ev_ok (Some u)
              /\ Spec.base_transform.tf_gen_img V_eq_dec h g = Some u
              /\ Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                   (Spec.base_saturate_correct.col_theory
                      (Spec.base_collage.inst_collage I)) [] u = Some (inr en)).
  { intros g en Hm. rewrite Hdg in Hm.
    pose proof (wq_gens_in _ _ _ (wq_maps_in _ _ _ Hm)) as Hin.
    destruct (Hrep g en Hin) as (x & u & Hc & Hr & Hrow).
    destruct (Hl g en (wq_maps_in _ _ _ Hm)) as (u' & Hlk & x' & Hc' & Hr').
    rewrite Hc in Hc'. injection Hc' as Hxx. subst x'. rewrite Hr in Hr'.
    injection Hr' as Hu. subst u'.
    exists u. split; [|split].
    - cbn [E.ev_trans1]. unfold E.ev_mem, E.ev_cell_row, E.ev_cell, E.ev_repr.
      rewrite (evp_mem_in V_eq_dec g (rev (map fst (qb_from b)))).
      2:{ apply -> in_rev. exact (in_map fst _ _ Hin). }
      rewrite Hc. cbn [E.ev_bind E.ev_of_option].
      first [rewrite Hr | (unfold sat_repr in Hr; rewrite Hr)]. reflexivity.
    - exact Hlk.
    - exact (Hen _ _ _ Hrow). }
  assert (Hsorts : Spec.base_sig.sig_sorts (Spec.base_typeside.ts_sig
            (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch I))) = []).
  { rewrite Hsch. rewrite (proj1 Hts1). reflexivity. }
  intros w Hw.
  destruct (Hws w Hw) as (s0 & Hsl & Hsr).
  unfold Spec.eval_query_check.q_frozen_type in Hsl, Hsr.
  pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsl) as Tl.
  pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsr) as Tr.
  fold D1 in Tl, Tr.
  assert (Htr : forall t s', has_sort obj_test D1 [] [] t s' ->
            exists u, E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                        V_eq_dec T r (rev (map fst (qb_from b))) t = E.ev_ok (Some u)
              /\ Spec.base_transform.tf_apply V_eq_dec V_eq_dec h t = inl u).
  { intros t s' Ht.
    refine (Proofs.eval_inst_valid_where.evw_trans (Fk2:=Fk2) (Att2:=Att2) obj_test
              V_eq_dec D1 T r (rev (map fst (qb_from b))) h Hsk' _ t s' Ht).
    intros g en Hm. destruct (Hgv g en Hm) as (u & H1 & H2 & _).
    exists u. split; assumption. }
  destruct (Htr _ _ Tl) as (ul & Etl & Eal).
  destruct (Htr _ _ Tr) as (ur & Etr & Ear).
  destruct (s0) as [ty|en0].
  { rewrite (oe_where_val_ty_none V_eq_dec Fk1_eq_dec T r obj_test D1 _ ty Tl).
    rewrite (oe_where_val_ty_none V_eq_dec Fk1_eq_dec T r obj_test D1 _ ty Tr).
    reflexivity. }
  destruct (Hhold w Hw) as (l' & r' & El & Er & Hp).
  rewrite Etl in El. rewrite Etr in Er.
  injection El as <-. injection Er as <-.
  assert (Hsig : td_sig D1 = Spec.base_typeside.ts_sig
                            (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch I)))
    by (cbn; rewrite Hsch; reflexivity).
  assert (Hatts : td_atts D1 = Spec.base_schema.sch_atts (Spec.base_instance.inst_sch I))
    by (cbn; rewrite Hsch; reflexivity).
  assert (Hfks : td_fks D1 = Spec.base_schema.sch_fks (Spec.base_instance.inst_sch I))
    by (cbn; rewrite Hsch; reflexivity).
  assert (Hg : forall g en, maps_to (td_gens D1) g en ->
              exists u, Spec.base_transform.tf_gen_img V_eq_dec h g = Some u
                /\ Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                     Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                     (Spec.base_saturate_correct.col_theory
                        (Spec.base_collage.inst_collage I)) [] u = Some (inr en)).
  { intros g en Hm. destruct (Hgv g en Hm) as (u & _ & H2 & H3).
    exists u. split; assumption. }
  pose proof (oe_where_val_qok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Gen_eq_dec Sk_eq_dec
            Obj_eq_dec I D1 h Hsig Hatts Hfks Hsk' Hsorts Hg (ieq_lhs w) (ieq_rhs w) (s_en en0)
            ul ur Tl Tr Eal Ear) as Hq.
  rewrite (oe_where_val_trans V_eq_dec Fk1_eq_dec Gen_eq_dec T r _ Hnf Hcells _ _ Etl).
  rewrite (oe_where_val_trans V_eq_dec Fk1_eq_dec Gen_eq_dec T r _ Hnf Hcells _ _ Etr).
  destruct Hq as (Sl & Sr). cbn in Sl, Sr.
  exact (oe_where_val_prov_nf V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
           Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec I T Hsat en0 ul ur Sl Sr Hp).
Qed.

Print Assumptions ecl_oe_where_val_proof.
