(* Proofs for piece delta-null-types. Statements: Spec/delta_null_types.v.
   Proved: delta_null_types_gen_proof, delta_null_types_proof.
   Plan: inst_sks D = talg_sks A (delta_types) = talg_gens (talg_of); every
   entry of talg_gens is declared (Proofs.talg_gens_exact), the declared type
   is determined by the key, so keys_agree holds and every entry is read
   correctly by maps_to, key_lookup and assoc_lookup. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_term_type Spec.pi_repr Spec.delta_inst Spec.pi_inst
  Spec.delta_null_types.
From CqlCoq Require Proofs.pi_inst Proofs.pi_repr Proofs.talg_gens_exact.
Set Warnings "-register-all".

(* A list whose keys agree reads every entry correctly. *)
Lemma dnt_of_agree {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) (g : K) (ty : X) :
  keys_agree l -> In (g, ty) l -> dnt_typed l g ty.
Proof.
  revert g ty. induction l as [|[k v] l IH]; intros g ty HK HI; [destruct HI|].
  assert (HK' : keys_agree l).
  { intros k' v1 v2 H1 H2. apply (HK k' v1 v2); right; assumption. }
  destruct (dec g k) as [E|N].
  - subst k. assert (Hv : v = ty).
    { apply (HK g v ty); [left; reflexivity|assumption]. }
    subst v. unfold dnt_typed. split.
    + exists [], l. split; [reflexivity|]. intros v; intros [].
    + intros dec'. cbn. destruct (dec' g g) as [_|n]; [|contradiction].
      destruct (dec g g) as [_|n]; [|contradiction].
      split; reflexivity.
  - assert (HI' : In (g, ty) l).
    { destruct HI as [HI|HI]; [inversion HI; subst; contradiction|exact HI]. }
    destruct (IH g ty HK' HI') as [HM HL]. unfold dnt_typed. split.
    + destruct HM as (l1 & l2 & -> & HN). exists ((k, v) :: l1), l2.
      split; [reflexivity|]. intros v0 [H|H]; [inversion H; subst; apply N; reflexivity|].
      exact (HN v0 H).
    + intros dec'. destruct (HL dec') as [H1 H2]. cbn.
      destruct (dec' g k) as [E|N'].
      * subst k. contradiction.
      * destruct (dec g k) as [E|N'']; [contradiction|]. split; assumption.
Qed.

Section Gens.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (sc : schema V Ty En Sym Fk Att Obj)
  (C : collage V Ty En Sym Fk Att Gen Sk Obj)
  (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj).

Lemma dnt_gens_agree :
  keys_agree (talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T).
Proof.
  intros g t1 t2 H1 H2.
  apply Proofs.talg_gens_exact.tge_gens_declared in H1.
  apply Proofs.talg_gens_exact.tge_gens_declared in H2.
  destruct g as [s|[x att]]; cbn in H1, H2.
  - destruct H1 as [_ K1], H2 as [_ K2]. rewrite K1 in K2. inversion K2. reflexivity.
  - destruct H1 as (en & _ & _ & _ & K1), H2 as (en' & _ & _ & _ & K2).
    rewrite K1 in K2. inversion K2. reflexivity.
Qed.

Lemma dnt_gens_forward g ty :
  In (g, ty) (talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T) ->
  (exists s, g = inl s /\ In (s, ty) (first_keys Sk_eq_dec (col_sks C)))
  \/ (exists en x att, g = inr (x, att) /\ In en (sch_ens sc)
        /\ In x (sat_en En_eq_dec T en)
        /\ In (att, ty) (atts_from En_eq_dec Att_eq_dec sc en)).
Proof.
  intro H. apply Proofs.talg_gens_exact.tge_gens_declared in H.
  destruct g as [s|[x att]]; cbn in H.
  - left. exists s. split; [reflexivity|]. exact (proj1 H).
  - right. destruct H as (en & H1 & H2 & H3 & _). exists en, x, att.
    repeat split; try assumption.
    unfold atts_from. apply in_map_iff. exists (att, (en, ty)). split; [reflexivity|].
    apply filter_In. split; [exact H3|]. cbn. destruct (En_eq_dec en en) as [_|n];
      [reflexivity|contradiction].
Qed.

Lemma dnt_gens_inl s ty :
  In (s, ty) (first_keys Sk_eq_dec (col_sks C)) ->
  In (inl s, ty) (talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T).
Proof.
  intro H. unfold talg_gens. apply in_or_app. left.
  apply in_map_iff. exists (s, ty). split; [reflexivity|exact H].
Qed.

Lemma dnt_gens_inr en x att ty :
  In en (sch_ens sc) -> In x (sat_en En_eq_dec T en) ->
  In (att, ty) (atts_from En_eq_dec Att_eq_dec sc en) ->
  In (inr (x, att), ty) (talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T).
Proof.
  intros H1 H2 H3. unfold talg_gens. apply in_or_app. right.
  apply in_flat_map. exists en. split; [exact H1|].
  apply in_flat_map. exists x. split; [exact H2|].
  apply in_map_iff. exists (att, ty). split; [reflexivity|exact H3].
Qed.

End Gens.

(* Delta's result: its schema and its nulls. *)
Lemma dnt_delta_out {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
  M J A DO :
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
    = dl_ok DO ->
  inst_sch (dlo_pres DO) = map_src M /\ inst_sks (dlo_pres DO) = talg_sks A.
Proof.
  intro H.
  unfold Spec.delta_inst.delta_inst, dl_bind in H.
  destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M J) as [rows|w]; [|discriminate].
  destruct (dl_map _ rows) as [data|w]; [|discriminate].
  destruct (dl_map _ (talg_eqs A)) as [e1|w]; [|discriminate].
  destruct (dl_map _ (talg_sks A)) as [e2|w]; [|discriminate].
  injection H as <-. split; reflexivity.
Qed.

Lemma dnt_talg_sks {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
  sc C T A :
  talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = ta_ok A ->
  talg_sks A = talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T.
Proof.
  intro H. unfold talg_of in H.
  destruct (talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec T (col_eqs C)); [|discriminate].
  destruct (talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T (sch_eqs sc)); [|discriminate].
  inversion H; subst. reflexivity.
Qed.

Theorem delta_null_types_gen_proof : delta_null_types_gen.
Proof.
  unfold delta_null_types_gen.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec M sc C J A DO HA HD.
  destruct (dnt_delta_out V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec _ _ Obj_eq_dec _ _ _ _ HD) as [Hsch Hsks].
  rewrite (dnt_talg_sks _ _ _ _ _ _ _ _ _ _ _ _ _ HA) in Hsks.
  rewrite Hsks.
  assert (HK := dnt_gens_agree En2_eq_dec Att2_eq_dec Sk_eq_dec sc C J).
  refine (conj Hsch (conj _ (conj _ (conj _ HK)))).
  - intros en x att ty H1 H2 H3.
    apply (dnt_of_agree (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) _ _ _ HK).
    exact (dnt_gens_inr En2_eq_dec Att2_eq_dec Sk_eq_dec sc C J en x att ty H1 H2 H3).
  - intros s ty H1.
    apply (dnt_of_agree (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) _ _ _ HK).
    exact (dnt_gens_inl En2_eq_dec Att2_eq_dec Sk_eq_dec sc C J s ty H1).
  - intros g ty H1. exact (dnt_gens_forward En2_eq_dec Att2_eq_dec Sk_eq_dec sc C J g ty H1).
Qed.

Theorem delta_null_types_proof : delta_null_types.
Proof.
  unfold delta_null_types.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Obj_eq_dec dY fuel size M t YT DO pl H.
  unfold Spec.pi_inst.pi_prep in H. cbv zeta in H.
  destruct (repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
              (map_dst M) tt t) as [YT0|w] eqn:HR; [|discriminate H].
  destruct (talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              Spec.pi_inst.pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec (map_dst M)
              (inst_collage (repr_pres (map_dst M) tt t)) YT0) as [YA|w] eqn:HA;
    [|discriminate H].
  destruct (Spec.delta_inst.delta_inst _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec
              M YT0 YA) as [DO0|w] eqn:HD; [|discriminate H].
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pl0 & Hpl & Hf).
  cbv beta in Hf. injection Hf as E1 E2 E3. subst YT0 DO0 pl0.
  destruct (dnt_delta_out V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec _ _ Obj_eq_dec _ _ _ _ HD) as [Hsch Hsks].
  rewrite (dnt_talg_sks _ _ _ _ _ _ _ _ _ _ _ _ _ HA) in Hsks.
  rewrite Hsks.
  set (C := inst_collage (repr_pres (map_dst M) tt t)).
  assert (HK := dnt_gens_agree En2_eq_dec Att2_eq_dec empty_set_eq_dec (map_dst M) C YT).
  assert (Hmem : forall en x att ty,
      In en (sch_ens (map_dst M)) -> In x (sat_en En2_eq_dec YT en) ->
      In (att, ty) (atts_from En2_eq_dec Att2_eq_dec (map_dst M) en) ->
      dnt_typed (talg_gens En2_eq_dec Att2_eq_dec empty_set_eq_dec (map_dst M) C YT)
        (inr (x, att) : talg_gen Empty_set Att2) ty).
  { intros en x att ty H1 H2 H3.
    apply (dnt_of_agree (talg_gen_eq_dec Att2_eq_dec empty_set_eq_dec) _ _ _ HK).
    exact (dnt_gens_inr En2_eq_dec Att2_eq_dec empty_set_eq_dec (map_dst M) C YT
             en x att ty H1 H2 H3). }
  refine (conj Hsch (conj _ (conj Hmem (conj _ HK)))).
  - intros xg att ty Hg Hatt.
    destruct (Proofs.pi_repr.repr_ok_is_saturation_proof _ _ _ _ _ _ _ _ _
                En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
                (map_dst M) tt t YT HR) as [Ht _].
    destruct (Proofs.pi_repr.repr_gen_has_row_proof _ _ _ _ _ _ _ _ _
                En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
                (map_dst M) tt t YT HR) as (x & tg & Hx & Hrow).
    rewrite Hg in Hx. injection Hx as <-.
    apply (Hmem t xg att ty Ht); [|exact Hatt].
    unfold sat_en, rows_of. apply in_map_iff.
    exists (xg, tg). split; [reflexivity|].
    apply in_map_iff. exists (xg, (t, tg)). split; [reflexivity|].
    apply filter_In. split; [exact Hrow|]. cbn.
    destruct (En2_eq_dec t t) as [_|n]; [reflexivity|contradiction].
  - intros g ty H1.
    destruct (dnt_gens_forward En2_eq_dec Att2_eq_dec empty_set_eq_dec (map_dst M) C YT
                g ty H1) as [(s & _)|(en & x & att & Hg & H2 & H3 & H4)].
    + destruct s.
    + exists en, x, att. repeat split; assumption.
Qed.

Print Assumptions delta_null_types_gen_proof.
Print Assumptions delta_null_types_proof.
