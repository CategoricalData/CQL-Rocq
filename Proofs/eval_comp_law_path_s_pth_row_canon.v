(* Step ecl_pth_row_canon of eval-comp-law.
   A row X of o1 at en is the tuple of its cells at the FROM variables of
   Q1's block of en, read back in order: X's cells are the reversed
   combine of the FROM names with the ecl_fits values, and the lookup of
   each name in them returns its own value (names are NoDup). *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law
  Spec.base_transform.
From CqlCoq Require Spec.base_term_type Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_instance_check
  Spec.eval_query_check Spec.eval_query_comp Spec.sd_natural.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_loop
  Proofs.eval_comp_law_s_rows_o.
From CqlCoq Require Import Proofs.eval_comp_law_path_iface.
Import CqlCoq.Proofs.eval_comp_law_path_iface.
Set Warnings "-register-all".

(* A first-match lookup of a key that occurs once returns its value. *)
Lemma ecl_pth_row_canon_assoc {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) :
  NoDup (map fst l) -> forall k v, In (k, v) l ->
  Spec.base_term_type.assoc_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; intros Hnd k v Hin; [destruct Hin|].
  cbn in Hnd. inversion Hnd as [|? ? Hnotin Hnd']; subst.
  cbn [map fst] in Hnotin.
  destruct Hin as [Heq|Hin].
  - injection Heq as <- <-. cbn [Spec.base_term_type.assoc_lookup].
    destruct (dec k' k') as [_|Hne]; [reflexivity|].
    exfalso; apply Hne; reflexivity.
  - cbn [Spec.base_term_type.assoc_lookup].
    destruct (dec k k') as [Heq|Hne].
    + exfalso. subst k'. apply Hnotin.
      exact (in_map fst l (k, v) Hin).
    + exact (IH Hnd' k v Hin).
Qed.

(* A key lookup returns a value whose pair is in the list. *)
Lemma ecl_pth_row_canon_kl_in {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; intro H; [discriminate H|].
  destruct (dec k k') as [Heq|Hne].
  - inversion H; subst. left. reflexivity.
  - right. apply IH. exact H.
Qed.

(* The cells of a row built from distinct FROM names and their values:
   reading each name back from the reversed cells gives the cells again. *)
Lemma ecl_pth_row_canon_cells {V C : Type}
    (dec : forall x y : V, {x = y} + {x <> y})
    (ks : list V) (xs : list nat) :
  NoDup ks -> length ks = length xs ->
  map (fun u : V => (u, (inl (ecl_cell_at dec
          (rev (combine ks (map (fun x : nat => (inl x : nat + C)) xs))) u)
          : nat + C)))
      ks
  = combine ks (map (fun x : nat => (inl x : nat + C)) xs).
Proof.
  intros Hnd Hlen.
  set (M := combine ks (map (fun x : nat => (inl x : nat + C)) xs)) in *.
  assert (HM : map fst M = ks).
  { unfold M. apply ro_fst_combine. rewrite length_map. exact Hlen. }
  assert (HMin : forall u c, In (u, c) M -> exists x, c = (inl x : nat + C)).
  { intros u c Hi. unfold M in Hi. apply in_combine_r in Hi.
    apply in_map_iff in Hi as [x [Hx _]]. exists x. symmetry. exact Hx. }
  assert (HNDr : NoDup (map fst (rev M))).
  { rewrite map_rev, HM. apply NoDup_rev. exact Hnd. }
  assert (Hcell : forall u x, In (u, (inl x : nat + C)) M ->
                    ecl_cell_at dec (rev M) u = x).
  { intros u x Hi.
    assert (Hr : In (u, (inl x : nat + C)) (rev M)).
    { rewrite <- in_rev. exact Hi. }
    unfold ecl_cell_at.
    rewrite (ecl_pth_row_canon_assoc dec (rev M) HNDr u _ Hr).
    reflexivity. }
  rewrite <- HM.
  rewrite map_map.
  transitivity (map (fun p : V * (nat + C) => p) M).
  - apply map_ext_in. intros [u c] Hi.
    destruct (HMin u c Hi) as [x ->].
    cbn [fst]. rewrite (Hcell u x Hi). reflexivity.
  - apply map_id.
Qed.

Theorem ecl_pth_row_canon_proof : ecl_pth_row_canon.
Proof.
  unfold ecl_pth_row_canon.
  intros Hrows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2
    qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12.
  intros Hctx en b1 X Hb1 HX.
  unfold ecl_pth_ctx in Hctx.
  destruct Hctx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11
                    & H12 & H13 & H14 & H15 & H16).
  pose proof (Hrows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj
    Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp
    entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q
    o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16)
    as HR.
  unfold ecl_rows_char in HR.
  (* the block of en and its FROM names are distinct *)
  assert (Hnd : NoDup (map fst (qb_from b1))).
  { unfold ecl_query_ok in H3.
    destruct H3 as (_ & _ & _ & _ & _ & _ & Hn). exact (Hn en b1 Hb1). }
  (* the run of Q1 gives o1's rows as eval_out's entries *)
  unfold Spec.eval_inst.eval_inst in H14.
  apply ecl_bind_inv in H14 as [ens [Hens H14]]. cbn zeta beta in H14.
  apply ecl_bind_inv in H14 as [fks [_ H14]]. cbn beta in H14.
  apply ecl_bind_inv in H14 as [atts [_ H14]]. cbn beta in H14.
  inversion H14; subst.
  (* en is an entity of Q1's target *)
  assert (Hsch : In en (sch_ens (q_dst Q1))).
  { pose proof HX as HX2.
    cbn [Spec.eval_comp_law.ecl_out_view Spec.eval_comp_law.vw_rows
         Spec.eval_inst.evo_ens] in HX2.
    destruct (Spec.base_saturate.key_lookup En2_eq_dec en ens) as [p|]
      eqn:Ek; [|contradiction].
    pose proof (ecl_pth_row_canon_kl_in _ _ _ _ Ek) as Hin.
    unfold Spec.eval_inst.ev_ens in Hens.
    destruct (ecl_map_in _ _ _ Hens (en, p) Hin) as [a [Ha Hfa]].
    pose proof (ro_ens_fst V_eq_dec En1_eq_dec En2_eq_dec T q Q1 a (en, p)
      Hfa) as Hfst.
    cbn in Hfst. subst a. exact Ha. }
  destruct (HR en Hsch) as [b [Hbq Hiff]].
  assert (Hbb : b = b1) by congruence.
  subst b.
  apply Hiff in HX.
  destruct HX as [Hfit _].
  destruct Hfit as [xs [HF HXeq]].
  assert (Hlen : length (map fst (qb_from b1)) = length xs).
  { rewrite length_map. apply Forall2_length in HF. exact HF. }
  rewrite HXeq.
  cbn [Spec.eval_inst.er_cells].
  f_equal. f_equal.
  symmetry.
  exact (ecl_pth_row_canon_cells V_eq_dec (map fst (qb_from b1)) xs Hnd Hlen).
Qed.

Print Assumptions ecl_pth_row_canon_proof.
