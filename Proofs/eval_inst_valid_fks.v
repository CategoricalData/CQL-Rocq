(* Helper file for piece eval-inst-valid (part 2).
   Conjunct (2) of eval_out_valid: foreign keys. Nothing here is
   assumed. *)

From Stdlib Require Import List PeanoNat Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.base_collage Spec.base_transform
  Spec.base_decide_sound Spec.base_saturate_correct Spec.eval_inst_valid.
From CqlCoq Require Spec.pi_universal Spec.pi_inst Spec.eval_query_check
  Spec.base_transform_check Spec.base_schema_check.
From CqlCoq Require Proofs.base_saturate Proofs.eval_functor Proofs.base_term_type
  Proofs.pi_values_complete Proofs.eval_query_check Proofs.base_saturate_correct
  Proofs.sort_with_check_agree Proofs.base_term.
From CqlCoq Require Import Proofs.eval_comp_law_loop Proofs.eval_inst_valid_rows
  Proofs.eval_inst_valid_where.
Module E := Spec.eval_inst.

Set Warnings "-register-all".
From CqlCoq Require Import Proofs.eval_inst_valid_parta Proofs.eval_inst_valid_cong
  Proofs.eval_inst_valid_partb.
From CqlCoq Require Spec.declare_monotone Proofs.declare_monotone
  Proofs.check_sort_to_sort_of Proofs.base_decide_sound Proofs.eval_types.
From CqlCoq Require Spec.prov_eq_cong_declared Spec.prov_eq_transform_cong
  Proofs.prov_eq_cong_declared Proofs.base_transform_check Spec.check_sort_to_sort_of
  Spec.sort_with_check_agree.

(* ------------------------------------------------------------------ *)
(* Row equality.                                                       *)
(* ------------------------------------------------------------------ *)

Lemma evf_row_eqb_iff {V Ty Sym Fk1 Att1 En2 Gen Sk Obj : Type}
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec (r s : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) :
  E.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec r s = true
  <-> r = s.
Proof.
  destruct r as [en cs], s as [en' cs']. unfold E.eval_row_eqb. cbn [E.er_en E.er_cells].
  assert (Hc : forall l m, E.eval_cells_eqb V Ty Sym Fk1 Att1 Gen Sk Obj V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
                 Obj_eq_dec l m = true <-> l = m).
  { induction l as [|[v c] l IH]; intros [|[w d] m]; cbn;
      try (split; [discriminate | congruence]); [split; reflexivity|].
    rewrite !andb_true_iff, IH.
    assert (Hcell : E.eval_cell_eqb V Ty Sym Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec
                      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                      c d = true <-> c = d).
    { destruct c as [x|t], d as [y|u]; cbn; try (split; [discriminate | congruence]).
      - rewrite Nat.eqb_eq. split; congruence.
      - rewrite (Proofs.base_term.term_eqb_correct_proof V Ty Sym Fk1 Att1 Gen Sk Obj
                   V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                   Sk_eq_dec Obj_eq_dec t u).
        split; congruence. }
    rewrite Hcell. destruct (V_eq_dec v w) as [<-|Hne].
    - split; [intros [[_ ->] ->]; reflexivity|].
      intro H. injection H as -> ->. tauto.
    - split; [intros [[H _] _]; discriminate H|].
      intro H. injection H as -> _ _. congruence. }
  rewrite andb_true_iff, Hc. destruct (En2_eq_dec en en') as [<-|Hne].
  - split; [intros [_ ->]; reflexivity|]. intro H. injection H as ->. tauto.
  - split; [intros [H _]; discriminate H|]. intro H. injection H as -> _. congruence.
Qed.

Lemma evf_lookup_combine {R X : Type} (eqb : R -> R -> bool)
    (Heqb : forall r s, eqb r s = true <-> r = s) (P : R -> X -> Prop) :
  forall rows xs, Forall2 P rows xs -> forall r, In r rows ->
  exists x, evv_row_lookup eqb r (combine rows xs) = Some x /\ P r x.
Proof.
  intros rows xs HF. induction HF as [|r0 x0 rows' xs' Hp HF IH].
  { intros r Hr. contradiction. }
  intros r Hr. cbn [combine evv_row_lookup].
  destruct (eqb r r0) eqn:E.
  - apply Heqb in E. subst r0. exists x0. split; [reflexivity | exact Hp].
  - destruct Hr as [->|Hr].
    + exfalso. assert (eqb r r = true) by (apply Heqb; reflexivity). congruence.
    + exact (IH r Hr).
Qed.

(* The value of a key in a finished map of pairs (k, f k). *)
Lemma evf_map_key {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj K Y : Type}
    (dec : forall x y : K, {x = y} + {x <> y})
    (f : K -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Y) :
  forall ks fl,
    E.ev_map (fun k => E.ev_bind (f k) (fun y => E.ev_ok (k, y))) ks = E.ev_ok fl ->
    forall k, In k ks -> exists y, f k = E.ev_ok y /\ assoc_lookup dec k fl = Some y.
Proof.
  induction ks as [|k0 ks IH]; intros fl H k Hk; [contradiction|].
  cbn [E.ev_map] in H.
  destruct (f k0) as [y0|w] eqn:Ef; cbn [E.ev_bind] in H; [|discriminate H].
  destruct (E.ev_map _ ks) as [fl'|w] eqn:Er; [|discriminate H].
  injection H as <-. cbn [assoc_lookup].
  destruct (dec k k0) as [->|Hne].
  - exists y0. split; [exact Ef | reflexivity].
  - destruct Hk as [->|Hk]; [congruence|]. exact (IH fl' eq_refl k Hk).
Qed.

(* An entity of the target has an entry in a finished ev_ens; an entry
   has a block. *)
Lemma evf_ens_entry {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    V_eq_dec En1_eq_dec En2_eq_dec Q T q ens :
  E.ev_ens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
    En2_eq_dec Q T q = E.ev_ok ens ->
  (forall e, In e (sch_ens (q_dst Q)) -> exists p, In (e, p) ens)
  /\ (forall e p, In (e, p) ens -> exists b, q_block_of En2_eq_dec Q e = Some b).
Proof.
  intro H. unfold E.ev_ens in H. split.
  - intros e He. destruct (ecl_map_all _ _ _ H e He) as [x [Hx Hin]]. cbn beta in Hx.
    apply ecl_bind_inv in Hx as [b [_ Hx]].
    apply ecl_bind_inv in Hx as [pr [_ Hx]]. injection Hx as <-.
    exists pr. exact Hin.
  - intros e p Hin. destruct (ecl_map_in _ _ _ H _ Hin) as [e' [_ Hf]]. cbn beta in Hf.
    apply ecl_bind_inv in Hf as [b [Hb Hf]].
    apply ecl_bind_inv in Hf as [pr [_ Hf]]. injection Hf as <- _.
    destruct (q_block_of En2_eq_dec Q e') eqn:E'; cbn in Hb; [|discriminate Hb].
    exists q0. reflexivity.
Qed.

Lemma evf_assoc_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y}) :
  forall (l : list (K * X)) k x, assoc_lookup dec k l = Some x -> In (k, x) l.
Proof.
  induction l as [|[k0 x0] l IH]; intros k x H; cbn in H; [discriminate H|].
  destruct (dec k k0) as [->|Hne].
  - injection H as ->. left. reflexivity.
  - right. exact (IH k x H).
Qed.

Section Lookups.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}).
  Context (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : E.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Hypothesis Hev :
    E.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Q T A q = E.ev_ok o.

  Let reqb := E.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec.

  Lemma evf_fk_of_row e vs rs r k e2 :
    assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) -> In r rs ->
    assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e, e2) ->
    exists fl y,
      evv_row_lookup reqb r (E.evo_fks o) = Some fl
      /\ assoc_lookup Fk2_eq_dec k fl = Some y
      /\ E.eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
           Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q T A k r
         = E.ev_ok y.
  Proof.
    intros Hl Hr Hk. pose proof Hev as H. unfold E.eval_inst in H.
    apply ecl_bind_inv in H as [ens [Hens H]]. cbn zeta beta in H.
    apply ecl_bind_inv in H as [fks [Hf H]]. cbn beta in H.
    apply ecl_bind_inv in H as [atts [_ H]]. cbn beta in H.
    injection H as <-. cbn [E.evo_ens E.evo_fks] in *.
    pose proof (evf_assoc_in En2_eq_dec _ _ _ Hl) as Hin.
    (* the entity of r *)
    assert (Een : E.er_en r = e).
    { unfold E.ev_ens in Hens.
      destruct (ecl_map_in _ _ _ Hens _ Hin) as [e' [_ Hf']].
      cbn beta in Hf'.
      apply ecl_bind_inv in Hf' as [b [_ Hf']].
      apply ecl_bind_inv in Hf' as [pr [Hpr Hf']]. cbn beta in Hf'.
      injection Hf' as -> ->.
      unfold E.ev_block in Hpr.
      destruct (E.ev_first_type_var _ _ _ _ _ _ _ b) as [[x ty]|];
        [discriminate Hpr|].
      apply ecl_bind_inv in Hpr as [rs' [Hloop Hpr]]. injection Hpr as _ <-.
      refine (Proofs.eval_types.ev_loop_en _ _ _ _ b e _ _ _ _ Hloop _ r Hr).
      intros t [<-|[]]. reflexivity. }
    assert (Hrows : In r (concat (map (fun p => snd (snd p)) ens))).
    { apply in_concat. exists rs. split; [|exact Hr].
      apply in_map_iff. exists (e, (vs, rs)). split; [reflexivity|exact Hin]. }
    destruct (evf_lookup_combine reqb
                (evf_row_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
                (fun r fl => E.ev_map (fun k => E.ev_bind (E.eval_fk V Ty Sym En1 Fk1
                    Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec Att1_eq_dec
                    En2_eq_dec Fk2_eq_dec Sk_eq_dec Q T A k r) (fun y => E.ev_ok (k, y)))
                  (E.ev_fks_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q
                     (E.er_en r)) = E.ev_ok fl)
                _ fks (ecl_map_forall2 _ _ _ Hf) r Hrows) as [fl [Efl Hlk]].
    cbn beta in Hlk. rewrite Een in Hlk.
    assert (Hkin : In k (E.ev_fks_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
                           En2_eq_dec Q e)).
    { apply evf_assoc_in in Hk. unfold E.ev_fks_from.
      apply in_map_iff. exists (k, (e, e2)). split; [reflexivity|].
      apply filter_In. split; [exact Hk|]. cbn.
      destruct (En2_eq_dec e e) as [_|Hn]; [reflexivity|contradiction Hn; reflexivity]. }
    destruct (evf_map_key Fk2_eq_dec _ _ fl Hlk k Hkin) as [y [Ey Hy]].
    exists fl, y. split; [exact Efl|split; [exact Hy|exact Ey]].
  Qed.
End Lookups.


(* The cells eval_fk computes for one target variable v. *)
Definition evf_cell_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
    (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
    (t : transform V Ty En1 Sym Fk1 Att1 V V V V Obj)
    (v : V) (p : V * E.eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj) : Prop :=
  fst p = v /\
  exists u,
    (if E.ev_mem V V_eq_dec v (map fst (inst_gens (tf_src t)))
     then assoc_lookup V_eq_dec v (tf_gens t)
     else assoc_lookup V_eq_dec v (tf_sks t)) = Some u
    /\ E.ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec
         Att1_eq_dec Sk_eq_dec T A r u = E.ev_ok (snd p).

Lemma evf_fk_decomp {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) T A k r r' e e2 :
  E.eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q T A k r = E.ev_ok r' ->
  assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e, e2) ->
  exists t b2 cells,
    q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl t
    /\ q_block_of En2_eq_dec Q e2 = Some b2
    /\ Forall2 (@evf_cell_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r t)
         (map fst (qb_from b2)) cells
    /\ r' = E.mk_eval_row e2 (rev cells).
Proof.
  intros H Hk. unfold E.eval_fk in H.
  destruct (q_fk_transform En2_eq_dec Fk2_eq_dec Q k) as [t|m] eqn:Et;
    [|discriminate H].
  rewrite Hk in H. cbn [E.ev_of_option E.ev_bind snd] in H.
  destruct (q_block_of En2_eq_dec Q e2) as [b2|] eqn:Eb; cbn in H; [|discriminate H].
  apply ecl_bind_inv in H as [cells [Hc H]]. injection H as <-.
  exists t, b2, cells. split; [reflexivity|split; [reflexivity|split; [|reflexivity]]].
  pose proof (ecl_map_forall2 _ _ _ Hc) as HF. clear Hc.
  induction HF as [|v p vs ps Hp HF IH]; constructor; [|exact IH].
  cbn beta in Hp.
  match type of Hp with E.ev_bind (E.ev_of_option ?img _) _ = _ =>
    destruct img as [u|] eqn:Ei; cbn [E.ev_of_option E.ev_bind] in Hp;
    [|discriminate Hp] end.
  apply ecl_bind_inv in Hp as [c [Hc Hp]]. injection Hp as <-.
  split; [reflexivity|]. exists u. split; [exact Ei|exact Hc].
Qed.

(* ------------------------------------------------------------------ *)
(* Reduction of conjunct (2) to row membership.                        *)
(* ------------------------------------------------------------------ *)

Section Reduce.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}).
  Context (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : E.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Hypothesis Hev :
    E.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Q T A q = E.ev_ok o.
  Hypothesis Hwf5 : forall k en1 en2, In (k, (en1, en2)) (sch_fks (q_dst Q)) ->
    In en2 (sch_ens (q_dst Q)).

  (* What is left: the row eval_fk builds is a row of e2. *)
  Definition evf_member_goal : Prop :=
    forall e vs rs r k e2 t b2 cells vs2 rs2,
      assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) -> In r rs ->
      assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e, e2) ->
      q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl t ->
      q_block_of En2_eq_dec Q e2 = Some b2 ->
      Forall2 (@evf_cell_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
                 Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r t)
        (map fst (qb_from b2)) cells ->
      assoc_lookup En2_eq_dec e2 (E.evo_ens o) = Some (vs2, rs2) ->
      In (E.mk_eval_row e2 (rev cells)) rs2.

  Lemma evf_target_rows e2 :
    In e2 (sch_ens (q_dst Q)) ->
    exists vs2 rs2, assoc_lookup En2_eq_dec e2 (E.evo_ens o) = Some (vs2, rs2).
  Proof.
    intro He2. pose proof Hev as H. unfold E.eval_inst in H.
    apply ecl_bind_inv in H as [ens [Hens H]]. cbn zeta beta in H.
    apply ecl_bind_inv in H as [fks [_ H]]. cbn beta in H.
    apply ecl_bind_inv in H as [atts [_ H]]. cbn beta in H.
    injection H as <-. cbn [E.evo_ens].
    destruct (evf_ens_entry _ _ _ _ _ _ _ Hens) as [Hall _].
    destruct (Hall e2 He2) as [p Hp].
    destruct (evp_assoc_some En2_eq_dec e2 ens) as [[vs2 rs2] E2].
    { apply in_map_iff. exists (e2, p). split; [reflexivity|exact Hp]. }
    exists vs2, rs2. exact E2.
  Qed.

  Lemma evf_part2_of_member :
    evf_member_goal ->
    forall e vs rs r k e2,
      assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) -> In r rs ->
      assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e, e2) ->
      exists fl r' vs2 rs2,
        evv_row_lookup (E.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj V_eq_dec
            Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec
            Sk_eq_dec Obj_eq_dec) r (E.evo_fks o) = Some fl
        /\ assoc_lookup Fk2_eq_dec k fl = Some r'
        /\ assoc_lookup En2_eq_dec e2 (E.evo_ens o) = Some (vs2, rs2)
        /\ In r' rs2.
  Proof.
    intros Hmem e vs rs r k e2 Hl Hr Hk.
    destruct (evf_fk_of_row V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec Q T A q o Hev e vs rs r k e2 Hl Hr Hk)
      as (fl & r' & Efl & Ek & Efk).
    destruct (evf_fk_decomp _ _ _ _ _ _ Q T A k r r' e e2 Efk Hk)
      as (t & b2 & cells & Et & Eb & HF & ->).
    destruct (evf_target_rows e2 (Hwf5 k e e2 (evf_assoc_in _ _ _ _ Hk)))
      as (vs2 & rs2 & E2).
    exists fl, (E.mk_eval_row e2 (rev cells)), vs2, rs2.
    split; [exact Efl|split; [exact Ek|split; [exact E2|]]].
    exact (Hmem e vs rs r k e2 t b2 cells vs2 rs2 Hl Hr Hk Et Eb HF E2).
  Qed.
End Reduce.

(* ------------------------------------------------------------------ *)
(* General: applying two transforms in turn is applying their          *)
(* composite, once the composite sends each generator and labelled     *)
(* null where the two in turn send it.                                 *)
(* ------------------------------------------------------------------ *)

Section Comp.
  Context {V Ty En Sym Fk Att G1 S1 G2 S2 G3 S3 Obj : Type}.
  Context (G1_eq_dec : forall x y : G1, {x = y} + {x <> y})
          (S1_eq_dec : forall x y : S1, {x = y} + {x <> y})
          (G2_eq_dec : forall x y : G2, {x = y} + {x <> y})
          (S2_eq_dec : forall x y : S2, {x = y} + {x <> y}).
  Context (h1 : Spec.base_transform.transform V Ty En Sym Fk Att G1 S1 G2 S2 Obj)
          (h2 : Spec.base_transform.transform V Ty En Sym Fk Att G2 S2 G3 S3 Obj)
          (hc : Spec.base_transform.transform V Ty En Sym Fk Att G1 S1 G3 S3 Obj).

  Local Abbreviation ap1 := (Spec.base_transform.tf_apply G1_eq_dec S1_eq_dec h1).
  Local Abbreviation ap2 := (Spec.base_transform.tf_apply G2_eq_dec S2_eq_dec h2).
  Local Abbreviation apc := (Spec.base_transform.tf_apply G1_eq_dec S1_eq_dec hc).

  Lemma evf_tf_apply_comp
      (Hg : forall g u v, Spec.base_transform.tf_gen_img G1_eq_dec h1 g = Some u ->
              ap2 u = inl v -> Spec.base_transform.tf_gen_img G1_eq_dec hc g = Some v)
      (Hs : forall s u v, Spec.base_transform.tf_sk_img S1_eq_dec h1 s = Some u ->
              ap2 u = inl v -> Spec.base_transform.tf_sk_img S1_eq_dec hc s = Some v) :
    forall (w : term V Ty Sym Fk Att G1 S1 Obj) w' v,
      ap1 w = inl w' -> ap2 w' = inl v -> apc w = inl v.
  Proof.
    intro w.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G1 S1 Obj
      (fun w => forall w' v, ap1 w = inl w' -> ap2 w' = inl v -> apc w = inl v)
      _ _ _ _ _ _ _ w); clear w.
    - intros x w' v H1 H2. cbn in H1. injection H1 as <-. cbn in H2 |- *.
      injection H2 as <-. reflexivity.
    - intros f args IH w' v H1 H2.
      cbn [Spec.base_transform.tf_apply] in H1 |- *.
      match type of H1 with
      | match ?G args with _ => _ end = _ => set (G0 := G) in H1 end.
      destruct (G0 args) as [ys|] eqn:EG; [|discriminate H1].
      injection H1 as <-.
      cbn [Spec.base_transform.tf_apply] in H2.
      match type of H2 with
      | match ?G ys with _ => _ end = _ => set (G2' := G) in H2 end.
      destruct (G2' ys) as [zs|] eqn:EG2; [|discriminate H2].
      injection H2 as <-.
      match goal with
      | |- match ?G args with _ => _ end = _ => set (Gc := G) end.
      enough (E : Gc args = inl zs) by (rewrite E; reflexivity).
      clear - IH EG EG2. subst G0 G2' Gc. revert ys zs EG EG2.
      induction IH as [|a args Ha _ IH']; intros ys zs EG EG2.
      + cbn in EG. injection EG as <-. cbn in EG2. injection EG2 as <-. reflexivity.
      + cbn in EG.
        destruct (ap1 a) as [ya|] eqn:Ea in EG; [|discriminate EG].
        match type of EG with
        | match ?G args with _ => _ end = _ =>
          destruct (G args) as [ys'|] eqn:Eys in EG; [|discriminate EG] end.
        injection EG as <-. cbn in EG2.
        destruct (ap2 ya) as [za|] eqn:Eza in EG2; [|discriminate EG2].
        match type of EG2 with
        | match ?G ys' with _ => _ end = _ =>
          destruct (G ys') as [zs'|] eqn:Ezs in EG2; [|discriminate EG2] end.
        injection EG2 as <-. cbn.
        rewrite (Ha _ _ Ea Eza).
        rewrite (IH' ys' zs' Eys Ezs). reflexivity.
    - intros a arg IH w' v H1 H2. cbn in H1 |- *.
      destruct (ap1 arg) as [ya|] eqn:Ea in H1; [|discriminate H1]. injection H1 as <-.
      cbn in H2. destruct (ap2 ya) as [za|] eqn:Eza in H2; [|discriminate H2].
      injection H2 as <-. rewrite (IH _ _ Ea Eza). reflexivity.
    - intros k arg IH w' v H1 H2. cbn in H1 |- *.
      destruct (ap1 arg) as [ya|] eqn:Ea in H1; [|discriminate H1]. injection H1 as <-.
      cbn in H2. destruct (ap2 ya) as [za|] eqn:Eza in H2; [|discriminate H2].
      injection H2 as <-. rewrite (IH _ _ Ea Eza). reflexivity.
    - intros g w' v H1 H2. cbn in H1 |- *.
      destruct (Spec.base_transform.tf_gen_img G1_eq_dec h1 g) as [u|] eqn:E1 in H1;
        [|discriminate H1]. injection H1 as <-.
      rewrite (Hg g u v E1 H2). reflexivity.
    - intros s w' v H1 H2. cbn in H1 |- *.
      destruct (Spec.base_transform.tf_sk_img S1_eq_dec h1 s) as [u|] eqn:E1 in H1;
        [|discriminate H1]. injection H1 as <-.
      rewrite (Hs s u v E1 H2). reflexivity.
    - intros o ty w' v H1 H2. cbn in H1. injection H1 as <-. cbn in H2 |- *.
      injection H2 as <-. reflexivity.
  Qed.
End Comp.

(* ------------------------------------------------------------------ *)
(* General: ev_trans2 on a term of an entity of a frozen block reads   *)
(* a row of I, and the row's transform h sends the term to a term      *)
(* provably equal to that row's representative.                        *)
(* ------------------------------------------------------------------ *)

Section Trans2.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context (obj_test : Cls -> Obj -> obj_verdict)
          (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
          (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
          (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
          (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
          (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
          (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
          (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
          (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
          (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}).
  Context (D : term_decls Ty En1 Sym Fk1 Att1 V V Cls)
          (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
          (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
          (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 V V Gen Sk Obj)
          (th : Spec.base_decide_free.kb_theory V Ty En1 Sym Fk1 Att1 Gen Sk Obj).

  Local Abbreviation pv := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec
     Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th []).
  Local Abbreviation srt := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
     Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th []).
  Local Abbreviation tr2 := (E.ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
     V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r).
  Local Abbreviation ap := (Spec.base_transform.tf_apply V_eq_dec V_eq_dec h).

  Lemma evf_trans2_sound
      (Hsk : td_sks D = [])
      (Hrep : forall n en p, In (n, (en, p)) (Spec.base_saturate.sat_rows T) ->
                srt p = Some (inr en))
      (HfkS : forall k en1 en2 p, maps_to (td_fks D) k (en1, en2) ->
                srt p = Some (inr en1) -> srt (t_fk k p) = Some (inr en2))
      (HfkT : forall n en p k e2, In (n, (en, p)) (Spec.base_saturate.sat_rows T) ->
                srt (t_fk k p) = Some (inr e2) ->
                exists y p', Spec.base_saturate.sat_fk Fk1_eq_dec T k n = Some y
                  /\ In (y, (e2, p')) (Spec.base_saturate.sat_rows T)
                  /\ pv (t_fk k p) p')
      (Hcell : forall g en c, maps_to (td_gens D) g en -> tr2 (t_gen g) = E.ev_ok c ->
                exists n p v, c = inl n
                  /\ In (n, (en, p)) (Spec.base_saturate.sat_rows T)
                  /\ Spec.base_transform.tf_gen_img V_eq_dec h g = Some v
                  /\ pv v p) :
    forall (u : term V Ty Sym Fk1 Att1 V V Obj) en c,
      has_sort obj_test D [] [] u (s_en en) -> tr2 u = E.ev_ok c ->
      exists n p v, c = inl n
        /\ In (n, (en, p)) (Spec.base_saturate.sat_rows T)
        /\ ap u = inl v /\ pv v p.
  Proof.
    induction u as [x|f args|a arg IH|k arg IH|g|s|o ty]; intros en c Hs Hc.
    - inversion Hs; subst;
        match goal with Hm : maps_to [] _ _ |- _ =>
          destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
    - inversion Hs.
    - inversion Hs.
    - inversion Hs as [| | | | |k' arg' en1 en2 Hm Ha Hd| |]; subst.
      cbn [E.ev_trans2] in Hc.
      apply ecl_bind_inv in Hc as [c0 [Hc0 Hc]].
      destruct (IH en1 c0 Ha Hc0) as (n & p & v & -> & Hrow & Ev & Hpv).
      destruct (Spec.base_saturate.sat_fk Fk1_eq_dec T k n) as [m|] eqn:Em;
        cbn [E.ev_of_option E.ev_bind] in Hc; [|discriminate Hc].
      injection Hc as <-.
      pose proof (Proofs.base_decide_sound.provable_well_sorted_proof
                    V Ty En1 Sym Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                    th [] v p Hpv) as (_ & s0 & Sv & Sp).
      pose proof (Hrep n en1 p Hrow) as Sp'. rewrite Sp' in Sp. injection Sp as <-.
      pose proof (HfkS k en1 en p Hm Sp') as Skp.
      pose proof (HfkS k en1 en v Hm Sv) as Skv.
      destruct (HfkT n en1 p k en Hrow Skp) as (y & p' & Ey & Hy & Hp').
      rewrite Em in Ey. injection Ey as <-.
      exists m, p', (t_fk k v). split; [reflexivity|split; [exact Hy|split]].
      + cbn. rewrite Ev. reflexivity.
      + eapply Spec.base_decide_sound.pv_trans; [|exact Hp'].
        eapply Spec.base_decide_sound.pv_fk; [exact Hpv | exact Skv | exact Skp].
    - inversion Hs as [| | | | | |g' en' Hm Hd|]; subst.
      destruct (Hcell g en c Hm Hc) as (n & p & v & -> & Hrow & Ev & Hpv).
      exists n, p, v. split; [reflexivity|split; [exact Hrow|split; [|exact Hpv]]].
      cbn. rewrite Ev. reflexivity.
    - inversion Hs.
    - inversion Hs.
  Qed.
End Trans2.

(* ------------------------------------------------------------------ *)
(* General: evb_eq_no with the two images of the WHERE sides provably  *)
(* equal in I with any accepted list J0 declared.                      *)
(* ------------------------------------------------------------------ *)

Section EqF.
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
          (h h' : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj)
          (q : Spec.base_decide.question_fn V Ty En Sym Fk Att Gen Sk Obj).

  Local Abbreviation ap := (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h).
  Local Abbreviation ap' := (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h').
  Local Abbreviation sorts :=
    (Spec.base_sig.sig_sorts
       (Spec.base_collage.col_sig (Spec.base_collage.inst_collage I))).
  Local Abbreviation thI :=
    (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I)).
  Local Abbreviation pv := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec
     Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation srt := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
     Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma evf_eq_no
      (Hsig : td_sig D1 = Spec.base_typeside.ts_sig
                            (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch I)))
      (Hatts : td_atts D1 = Spec.base_schema.sch_atts (Spec.base_instance.inst_sch I))
      (Hfks : td_fks D1 = Spec.base_schema.sch_fks (Spec.base_instance.inst_sch I))
      (Hjt : td_java_tys D1 = java_tys)
      (Hsk : td_sks D1 = [])
      (Hg1 : forall g en, maps_to (td_gens D1) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u
                /\ srt thI [] u = Some (inr en))
      (Hg2 : forall g en, maps_to (td_gens D1) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h' g = Some u
                /\ srt thI [] u = Some (inr en))
      (Hp : forall g en u1 u2, maps_to (td_gens D1) g en ->
              Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u1 ->
              Spec.base_transform.tf_gen_img Gen1_eq_dec h' g = Some u2 ->
              pv thI [] u1 u2)
      (H6 : Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec thI q)
      (H7 : forall js : list (Obj * Ty),
              (forall p, In p js ->
                 Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec sorts p
                 = true) ->
              Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                (Spec.base_saturate_correct.col_theory
                   (Spec.pi_inst.pi_declare (Spec.base_collage.inst_collage I) js)) q)
      (J0 : list (Obj * Ty))
      (HJ0 : forall p, In p J0 ->
               Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec sorts p
               = true) :
    forall lhs rhs s hl hr l r,
      has_sort obj_test D1 [] [] lhs s -> has_sort obj_test D1 [] [] rhs s ->
      ap lhs = inl hl -> ap rhs = inl hr ->
      Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        (Spec.base_saturate_correct.col_theory
           (Spec.pi_inst.pi_declare (Spec.base_collage.inst_collage I) J0)) [] hl hr ->
      ap' lhs = inl l -> ap' rhs = inl r ->
      q [] l r <> Spec.base_decide.d_not_equal.
  Proof.
    intros lhs rhs s hl hr l r Hl Hr Ehl Ehr Hpe El Er Hq.
    set (ts := [hl; hr; l; r]).
    remember (J0 ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec sorts ts)
      as J eqn:EJ.
    assert (HJacc : forall p, In p J ->
              Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec sorts p = true).
    { intros p Hp0. rewrite EJ in Hp0. apply in_app_or in Hp0 as [Hp0|Hp0];
        [exact (HJ0 p Hp0)|]. apply filter_In in Hp0. exact (proj2 Hp0). }
    assert (Lift : forall ts1 u v, incl ts1 ts ->
              pv (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec I [] ts1) [] u v ->
              pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                 [] u v).
    { intros ts1 u v Hi Hu.
      pose proof (Proofs.declare_monotone.declare_monotone_th_with_provable_proof
                    V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec
                    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                    Obj_eq_dec En_eq_dec I [] J0 ts1 ts [] u v) as M.
      rewrite EJ. refine (M _ Hu).
      intros p Hp0. unfold Spec.declare_monotone.dm_declared in *. cbn [app] in *.
      apply in_or_app. right.
      exact (evb_tv_incl java_tys obj_test Ty_eq_dec sorts ts1 ts Hi p Hp0). }
    assert (LiftS : forall u en, srt thI [] u = Some (inr en) ->
              Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage I J))
                [] u = Some (inr en)).
    { intros u en Hu2.
      pose proof (Proofs.declare_monotone.declare_monotone_th_with_sort_proof
                    V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec
                    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                    Obj_eq_dec En_eq_dec I [] J0 [] ts [] u (inr en)) as M.
      rewrite EJ. apply M; [|exact Hu2].
      intros p Hp0. exfalso.
      unfold Spec.declare_monotone.dm_declared, Spec.pi_universal.pu_term_values in Hp0.
      cbn in Hp0. exact Hp0. }
    pose proof (Proofs.check_sort_to_sort_of.csso_tbl_inst java_tys Ty_eq_dec Sym_eq_dec
                  Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec I J)
      as (Tsym & Tatt & Tfk & _ & _ & Tobj).
    assert (Hinc : forall t u, ap' t = inl u -> has_sort obj_test D1 [] [] t s ->
              In u ts -> incl (Spec.base_collage.term_objs t) J).
    { intros t u Et Ht Hu p Hp0. rewrite EJ. apply in_or_app. right.
      apply filter_In. split.
      - apply in_flat_map. exists u. split; [exact Hu|].
        exact (evw_objs_incl Gen1_eq_dec Sk1_eq_dec h' t u Et p Hp0).
      - destruct (evw_objs_ok obj_test D1 t s Ht p Hp0) as (Hs & c & Hc & Ho).
        unfold Spec.pi_universal.pu_obj_accepted.
        rewrite Hsig in Hs. rewrite Hjt in Hc. change (In (snd p) sorts) in Hs.
        rewrite (Proofs.pi_values_complete.pvc_mem_in Ty_eq_dec _ _ Hs).
        rewrite (Proofs.base_term_type.maps_to_lookup Ty_eq_dec _ _ _ Hc), Ho.
        reflexivity. }
    assert (Hsym : forall f dom cod,
              maps_to (Spec.base_sig.sig_syms (td_sig D1)) f (dom, cod) -> _)
      by (intros f dom cod Hm; rewrite Hsig in Hm; exact (Tsym f dom cod Hm)).
    assert (Hatt : forall a en ty, maps_to (td_atts D1) a (en, ty) -> _)
      by (intros a en ty Hm; rewrite Hatts in Hm; exact (Tatt a en ty Hm)).
    assert (Hfk : forall k en1 en2, maps_to (td_fks D1) k (en1, en2) -> _)
      by (intros k en1 en2 Hm; rewrite Hfks in Hm; exact (Tfk k en1 en2 Hm)).
    assert (Hg1' : forall g en, maps_to (td_gens D1) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u
                /\ Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage I J))
                     [] u = Some (inr en)).
    { intros g en Hm. destruct (Hg1 g en Hm) as (u & Hu1 & Hu2). exists u.
      split; [exact Hu1 | exact (LiftS u en Hu2)]. }
    assert (Hg2' : forall g en, maps_to (td_gens D1) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h' g = Some u
                /\ Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage I J))
                     [] u = Some (inr en)).
    { intros g en Hm. destruct (Hg2 g en Hm) as (u & Hu1 & Hu2). exists u.
      split; [exact Hu1 | exact (LiftS u en Hu2)]. }
    assert (Hp' : forall g en u1 u2, maps_to (td_gens D1) g en ->
              Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u1 ->
              Spec.base_transform.tf_gen_img Gen1_eq_dec h' g = Some u2 ->
              pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                 [] u1 u2).
    { intros g en u1 u2 Hm E1 E2.
      exact (Lift [] u1 u2 (fun p Hp0 => match Hp0 with end) (Hp g en u1 u2 Hm E1 E2)). }
    pose proof (evc_cong obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec D1 h h'
                  (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                  J Hsym Hatt Hfk Tobj Hsk Hg1' Hg2' Hp') as HC.
    assert (Cl : pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                   [] hl l).
    { refine (HC lhs s Hl (Hinc lhs l El Hl _) hl l Ehl El).
      subst ts. right. right. left. reflexivity. }
    assert (Cr : pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                   [] hr r).
    { refine (HC rhs s Hr (Hinc rhs r Er Hr _) hr r Ehr Er).
      subst ts. right. right. right. left. reflexivity. }
    assert (Pe : pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                   [] hl hr).
    { rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
                 V Ty En Sym Fk Att Gen Sk Obj I J).
      refine (Proofs.declare_monotone.declare_monotone_provable_proof
                V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                (Spec.base_collage.inst_collage I) J0 J [] hl hr _ Hpe).
      intros p Hp0. rewrite EJ. apply in_or_app. left. exact Hp0. }
    assert (Pf : pv (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
                   [] l r).
    { eapply Spec.base_decide_sound.pv_trans;
        [eapply Spec.base_decide_sound.pv_symm; exact Cl|].
      eapply Spec.base_decide_sound.pv_trans; [exact Pe | exact Cr]. }
    pose proof (Proofs.base_decide_sound.provable_well_sorted_proof
                  V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ [] l r Pf) as Hqok.
    clear EJ HC Lift LiftS Hinc Hg1' Hg2' Hp' Cl Cr Pe Tsym Tatt Tfk Tobj Hsym Hatt Hfk.
    destruct J as [|j J'].
    - exact (proj2 (H6 [] l r Hqok) Hq Pf).
    - exact (proj2 (H7 (j :: J') HJacc [] l r Hqok) Hq Pf).
  Qed.

End EqF.

(* ------------------------------------------------------------------ *)
(* General: part (b) for a given choice of rows xs, the target's        *)
(* equations holding up to any accepted declared list.                  *)
(* ------------------------------------------------------------------ *)

Lemma evf_part_b_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (src_java_tys dst_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    Q I d fuel T A q d_of qfuel fk_dv o e b vs rs :
  evv_scope src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q I d fuel T A q d_of qfuel fk_dv o ->
  q_block_of En2_eq_dec Q e = Some b ->
  assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) ->
  forall h, Spec.base_transform.tf_src h = qb_frozen (q_src Q) b ->
    Spec.base_transform.tf_dst h = I ->
    (forall g en,
       maps_to (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h)) g en ->
       exists v, Spec.base_transform.tf_gen_img V_eq_dec h g = Some v
         /\ Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
              (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I))
              [] v = Some (inr en)) ->
    (forall w, In w (Spec.base_instance.inst_eqs (Spec.base_transform.tf_src h)) ->
       exists hl hr J0,
         (Spec.base_transform.tf_apply V_eq_dec V_eq_dec h
            (Spec.base_instance.ieq_lhs w) = inl hl
          /\ Spec.base_transform.tf_apply V_eq_dec V_eq_dec h
            (Spec.base_instance.ieq_rhs w) = inl hr)
         /\ (forall p, In p J0 ->
               Spec.pi_universal.pu_obj_accepted src_java_tys obj_test Ty_eq_dec
                 (Spec.base_sig.sig_sorts
                    (Spec.base_collage.col_sig (Spec.base_collage.inst_collage I))) p
               = true)
         /\ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
              (Spec.base_saturate_correct.col_theory
                 (Spec.pi_inst.pi_declare (Spec.base_collage.inst_collage I) J0))
              [] hl hr) ->
    forall xs,
      Forall2 (fun (p : V * En1) (x : nat) => exists u v,
          In (x, (snd p, u)) (Spec.base_saturate.sat_rows T)
          /\ Spec.base_transform.tf_gen_img V_eq_dec h (fst p) = Some v
          /\ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
               Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
               (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I))
               [] v u)
        (qb_gens_of (qb_from b)) xs ->
      In (E.mk_eval_row e (evr_cells (Ty:=Ty) (Sym:=Sym) (Fk1:=Fk1) (Att1:=Att1)
                  (Gen:=Gen) (Sk:=Sk) (Obj:=Obj) (map fst (qb_gens_of (qb_from b))) xs)) rs.
Proof.
  intros Hsc Hb Hl h0 Hsrc Hdst Hvg Hveq xs HF.
  destruct Hsc as (Hsch & _ & (Z & qz & HZ & Hd & Hans) & Hsat & _ & H6 & H7 & _
                   & Hchk & Hsk & Hfd & Hev).
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof
                V Ty En1 Sym Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                d fuel I Z qz T HZ Hd Hans Hsat) as Hp.
  destruct Hp as (Hnd & Hen & Hpr & _).
  destruct (evr_block_rows V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q o e b vs rs
              Hev Hb Hl) as (_ & Hloop).
  pose proof (Hsk e b Hb) as Hsk'.
  pose proof (Hfd e b Hb) as Hfd'.
  rewrite (evr_from_ent _ Hsk'), evr_ent_plan_keys in Hfd'.
  pose proof Hloop as Hloop'.
  rewrite (evr_from_ent _ Hsk') in Hloop'.
  pose proof (Hsorted := proj1 (proj2
    (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1 En2
       Fk2 Att2 Obj Cls src_java_tys dst_java_tys obj_test V_eq_dec Ty_eq_dec
       En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
       Att2_eq_dec d_of qfuel fk_dv false Q (or_introl Hchk)))).
  destruct (Hsorted e b Hb) as (_ & _ & Hws).
  destruct h0 as [hsrc hdst hgs hsks]. cbn in Hsrc, Hdst. subst hsrc hdst.
  set (h := Spec.base_transform.Build_transform (qb_frozen (q_src Q) b) I hgs hsks) in *.
  remember (qb_gens_of (qb_from b)) as gens eqn:Egens.
  try rewrite <- Egens in Hfd'. try rewrite <- Egens in Hloop'.
  pose proof (evb_nodup_ka gens Hfd') as Hka.
  set (thI := Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I)).
  set (P := fun (p : V * En1) (x : nat) => exists u v,
        In (x, (snd p, u)) (Spec.base_saturate.sat_rows T)
        /\ Spec.base_transform.tf_gen_img V_eq_dec h (fst p) = Some v
        /\ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
             Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec thI [] v u).
  try rewrite <- Egens in HF.
  change (Forall2 P gens xs) in HF.
  pose proof (evb_f2_len _ _ _ HF) as Hlen.
  assert (Hlen' : length xs = length (map fst gens)).
  { rewrite length_map. exact Hlen. }
  set (cells := evr_cells (Ty:=Ty) (Sym:=Sym) (Fk1:=Fk1) (Att1:=Att1)
                  (Gen:=Gen) (Sk:=Sk) (Obj:=Obj) (map fst gens) xs).
  assert (KF : forall g en, In (g, en) gens ->
            exists x u v, assoc_lookup V_eq_dec g cells = Some (inl x)
              /\ Spec.base_saturate.sat_repr T x = Some u
              /\ In (x, (en, u)) (Spec.base_saturate.sat_rows T)
              /\ Spec.base_transform.tf_gen_img V_eq_dec h g = Some v
              /\ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                   thI [] v u).
  { intros g en Hin.
    destruct (evp_combine_find gens xs g en Hlen Hin) as [x Hc].
    destruct (evb_f2_combine _ _ _ HF _ _ Hc) as (u & v & Hrow & Hv & Hpv).
    exists x, u, v. split; [|split; [|split; [|split]]].
    - exact (evr_cells_lookup V_eq_dec (map fst gens) xs g x Hfd' Hlen'
               (evp_combine_fst gens xs g en x Hc)).
    - exact (evp_sat_repr T x en u Hnd Hrow).
    - exact Hrow.
    - exact Hv.
    - exact Hpv. }
  destruct (evr_imgs_some V_eq_dec T (E.mk_eval_row e cells) gens) as [l Hl'].
  { intros x en Hin. destruct (KF x en Hin) as (n & t & _ & Hc & Hr & _).
    exists n, t. split; [exact Hc | exact Hr]. }
  assert (KG : forall g en, In (g, en) gens ->
            exists x u v, assoc_lookup V_eq_dec g l = Some u
              /\ assoc_lookup V_eq_dec g cells = Some (inl x)
              /\ Spec.base_saturate.sat_repr T x = Some u
              /\ In (x, (en, u)) (Spec.base_saturate.sat_rows T)
              /\ Spec.base_transform.tf_gen_img V_eq_dec h g = Some v
              /\ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                   thI [] v u).
  { intros g en Hin. destruct (KF g en Hin) as (x & u & v & Hc & Hr & Hrow & Hv & Hpv).
    destruct (evp_assoc_some V_eq_dec g l) as [u' Hu'].
    { rewrite (evr_imgs_keys V_eq_dec T _ gens l Hl').
      exact (in_map fst _ _ Hin). }
    destruct (evr_imgs_in V_eq_dec T _ gens l Hl' g u' (evr_assoc_in V_eq_dec g l u' Hu'))
      as (n & Hc' & Hr').
    cbn [E.er_cells] in Hc'. rewrite Hc in Hc'. injection Hc' as <-.
    rewrite Hr in Hr'. injection Hr' as <-.
    exists x, u, v. repeat split; assumption. }
  set (h' := Spec.base_transform.Build_transform (qb_frozen (q_src Q) b) I l []).
  set (rf0 := ecl_ext (E.mk_eval_row e [] : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (map fst gens) xs).
  assert (Erf : E.er_cells rf0 = cells).
  { subst rf0. rewrite evr_ext_cells. cbn [E.er_cells]. apply app_nil_r. }
  assert (Hno : forall r' done',
            (forall g, In g done' ->
               assoc_lookup V_eq_dec g (E.er_cells r')
               = assoc_lookup V_eq_dec g (E.er_cells rf0)) ->
            @ecl_where V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T q b
              r' done' <> E.ev_ok false).
  { intros r' done' Hag Hw. unfold ecl_where in Hw.
    destruct (evb_where_false V_eq_dec T q r' done' _ Hw)
      as (w & lw & rw & Hwin & El & Er & Eq).
    destruct (Hws w Hwin) as (s & Hsl & Hsr).
    unfold Spec.eval_query_check.q_frozen_type in Hsl, Hsr.
    pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsl) as Tl.
    pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsr) as Tr.
    set (D1 := Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls
                 src_java_tys (q_src Q) b) in Tl, Tr.
    assert (Hg' : forall g en u, maps_to (td_gens D1) g en ->
              E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r' done'
                (t_gen g) = E.ev_ok (Some u) ->
              Spec.base_transform.tf_gen_img V_eq_dec h' g = Some u).
    { intros g en u Hm Hu.
      destruct (evc_gen_read V_eq_dec T r' done' g u Hu) as (Hgd & n & Hc & Hr).
      cbn in Hm. rewrite <- Egens in Hm.
      destruct (KG g en (evp_maps_in _ _ _ Hm)) as (x & u0 & v0 & Hv & Hc' & Hr' & _).
      rewrite (Hag g Hgd), Erf, Hc' in Hc. injection Hc as <-.
      rewrite Hr' in Hr. injection Hr as <-. exact Hv. }
    pose proof (evc_trans_rev obj_test V_eq_dec D1 T r' done' h' Hsk' Hg' _ _ Tl lw El)
      as Al.
    pose proof (evc_trans_rev obj_test V_eq_dec D1 T r' done' h' Hsk' Hg' _ _ Tr rw Er)
      as Ar.
    destruct (Hveq w) as (hl0 & hr0 & J0 & (Ehl & Ehr) & HJ0 & Hpe). { cbn. exact Hwin. }
    refine (evf_eq_no src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
              Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec I D1 h h' q _ _ _ eq_refl Hsk' _ _ _ H6 H7 J0 HJ0
              _ _ s hl0 hr0 lw rw Tl Tr Ehl Ehr Hpe Al Ar Eq).
    all: try (cbn; rewrite Hsch; reflexivity).
    - intros g en Hm. cbn in Hm. rewrite <- Egens in Hm.
      apply (Hvg g en). cbn. rewrite <- Egens. exact Hm.
    - intros g en Hm. cbn in Hm. rewrite <- Egens in Hm.
      destruct (KG g en (evp_maps_in _ _ _ Hm)) as (x & u & v & Hv & _ & _ & Hrow & _).
      exists u. split; [exact Hv | exact (Hen _ _ _ Hrow)].
    - intros g en u1 u2 Hm E1 E2. cbn in Hm. rewrite <- Egens in Hm.
      destruct (KG g en (evp_maps_in _ _ _ Hm)) as (x & u & v & Hv & _ & _ & _ & Hv' & Hpv).
      assert (Hv2 : Spec.base_transform.tf_gen_img V_eq_dec h' g = Some u) by exact Hv.
      rewrite E1 in Hv'. injection Hv' as <-.
      rewrite Hv2 in E2. injection E2 as <-. exact Hpv. }
  assert (HF' : Forall2 (fun p x => In x (sat_en En1_eq_dec T (snd p))) gens xs).
  { refine (evb_f2_impl P _ gens xs _ HF).
    intros p x (u & v & Hrow & _). exact (evb_row_sat_en En1_eq_dec T (snd p) x u Hrow). }
  pose proof (evb_loop_passes V_eq_dec En1_eq_dec T q b rf0 Hno gens
                (E.mk_eval_row e []) xs [] _ rs Hloop' (or_introl eq_refl) HF' Hfd'
                (fun g Hg _ => match Hg with end) eq_refl) as Hpass.
  apply (proj2 (evr_row_shape V_eq_dec En1_eq_dec T q b e rs Hsk' Hloop _)).
  exists xs. rewrite <- Egens. split; [exact Hpass | reflexivity].
Qed.

(* ------------------------------------------------------------------ *)
(* General: a map of images followed by a transform.                   *)
(* ------------------------------------------------------------------ *)

Definition evf_comp {K X Y M : Type} (f : X -> Y + M) (l : list (K * X)) : list (K * Y) :=
  flat_map (fun pr => match f (snd pr) with
                      | inl w => [(fst pr, w)]
                      | inr _ => []
                      end) l.

Lemma evf_comp_lookup {K X Y M : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (f : X -> Y + M) :
  forall l k a b, assoc_lookup dec k l = Some a -> f a = inl b ->
  assoc_lookup dec k (evf_comp f l) = Some b.
Proof.
  induction l as [|[k0 a0] l IH]; intros k a b H Hf; cbn in H; [discriminate H|].
  unfold evf_comp. cbn [flat_map snd fst].
  destruct (dec k k0) as [->|Hne].
  - injection H as ->. rewrite Hf. cbn.
    destruct (dec k0 k0) as [_|Hn]; [reflexivity|contradiction Hn; reflexivity].
  - destruct (f a0) as [w|m]; cbn.
    + destruct (dec k k0) as [|_]; [contradiction|]. exact (IH k a b H Hf).
    + exact (IH k a b H Hf).
Qed.

Lemma evf_values_incl {V Ty Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}) (sorts : list Ty)
    (ts1 ts2 : list (term V Ty Sym Fk Att Gen Sk Obj)) :
  incl ts1 ts2 ->
  incl (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec sorts ts1)
       (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec sorts ts2).
Proof.
  intros Hi p Hp. unfold Spec.pi_universal.pu_term_values in *.
  apply filter_In in Hp as [Hp Ha]. apply filter_In. split; [|exact Ha].
  apply in_flat_map in Hp as (t & Ht & Hp). apply in_flat_map.
  exists t. split; [exact (Hi t Ht) | exact Hp].
Qed.

(* The cells of a row of a FROM clause of entity variables. *)
Lemma evf_cells_split {A B X : Type} (R : A * B -> nat -> Prop)
    (C : A -> A * (nat + X) -> Prop) :
  forall (gens : list (A * B)) cells,
    (forall g en c, In (g, en) gens -> C g c ->
       fst c = g /\ exists x, snd c = inl x /\ R (g, en) x) ->
    Forall2 C (map fst gens) cells ->
    exists xs, cells = map (fun p => (fst p, inl (snd p))) (combine (map fst gens) xs)
      /\ Forall2 R gens xs.
Proof.
  induction gens as [|[g en] gens IH]; intros cells Hc HF.
  - inversion HF; subst. exists []. split; [reflexivity | constructor].
  - inversion HF as [|a c l cs Hcc HF' Ea Ec]; subst.
    destruct (Hc g en c (or_introl eq_refl) Hcc) as (Hf & x & Hs & Hr).
    destruct (IH cs (fun g0 en0 c0 H0 => Hc g0 en0 c0 (or_intror H0)) HF')
      as (xs & Exs & HR).
    exists (x :: xs). split.
    + cbn. rewrite <- Exs. destruct c as [g' c']. cbn in Hf, Hs. subst. reflexivity.
    + constructor; assumption.
Qed.

Lemma evf_row_facts {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (src_java_tys dst_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    Q I d fuel T A q d_of qfuel fk_dv o e b vs rs :
  evv_scope src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q I d fuel T A q d_of qfuel fk_dv o ->
  evv_empty_from_where src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q I ->
  q_block_of En2_eq_dec Q e = Some b ->
  assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) ->
  forall r, In r rs ->
  exists l,
    (forall g en, In (g, en) (qb_gens_of (qb_from b)) ->
       exists x u, assoc_lookup V_eq_dec g l = Some u
         /\ assoc_lookup V_eq_dec g (E.er_cells r) = Some (inl x)
         /\ In (x, (en, u)) (Spec.base_saturate.sat_rows T))
    /\ evv_tf_valid src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec En1_eq_dec
         (Spec.base_transform.Build_transform (qb_frozen (q_src Q) b) I l []).
Proof.
  intros Hsc Hempty Hb Hl r Hr.
  pose proof Hsc as Hsc0.
  destruct Hsc as (Hsch & _ & (Z & qz & HZ & Hd & Hans) & Hsat & _ & H6 & H7 & _
                   & Hchk & Hsk & Hfd & Hev).
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof
                V Ty En1 Sym Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                d fuel I Z qz T HZ Hd Hans Hsat) as Hp.
  destruct Hp as (Hnd & Hen & _).
  destruct (evr_block_rows V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q o e b vs rs
              Hev Hb Hl) as (_ & Hloop).
  pose proof (Hsk e b Hb) as Hsk'.
  pose proof (Hfd e b Hb) as Hfd'.
  rewrite (evr_from_ent _ Hsk'), evr_ent_plan_keys in Hfd'.
  pose proof Hr as Hr0.
  apply (proj1 (evr_row_shape V_eq_dec En1_eq_dec T q b e rs Hsk' Hloop r)) in Hr.
  destruct Hr as (xs & Hp & Er).
  remember (qb_gens_of (qb_from b)) as gens eqn:Egens.
  pose proof (evr_passes_len V_eq_dec En1_eq_dec T q b _ _ _ _ Hp) as Hlen.
  assert (Hlen' : length xs = length (map fst gens)).
  { rewrite length_map. exact Hlen. }
  assert (KF : forall g en, In (g, en) gens ->
            exists x u, assoc_lookup V_eq_dec g (E.er_cells r) = Some (inl x)
              /\ Spec.base_saturate.sat_repr T x = Some u
              /\ In (x, (en, u)) (Spec.base_saturate.sat_rows T)).
  { intros g en Hin.
    destruct (evp_combine_find gens xs g en Hlen Hin) as [x Hc].
    pose proof (evr_passes_sat V_eq_dec En1_eq_dec T q b _ _ _ _ Hp g en x Hc) as Hx.
    destruct (evp_sat_en_row En1_eq_dec T en x Hx) as [u Hrow].
    exists x, u. split; [|split].
    - rewrite Er. cbn [E.er_cells].
      exact (evr_cells_lookup V_eq_dec (map fst gens) xs g x Hfd' Hlen'
               (evp_combine_fst gens xs g en x Hc)).
    - exact (evp_sat_repr T x en u Hnd Hrow).
    - exact Hrow. }
  destruct (evr_imgs_some V_eq_dec T r gens) as [l Hl'].
  { intros x en Hin. destruct (KF x en Hin) as (n & t & Hc & Hr' & _).
    exists n, t. split; [exact Hc | exact Hr']. }
  assert (KG : forall g en, In (g, en) gens ->
            exists x u, assoc_lookup V_eq_dec g l = Some u
              /\ assoc_lookup V_eq_dec g (E.er_cells r) = Some (inl x)
              /\ In (x, (en, u)) (Spec.base_saturate.sat_rows T)).
  { intros g en Hin. destruct (KF g en Hin) as (x & u & Hc & Hr' & Hrow).
    destruct (evp_assoc_some V_eq_dec g l) as [v Hv].
    { rewrite (evr_imgs_keys V_eq_dec T _ gens l Hl').
      exact (in_map fst _ _ Hin). }
    destruct (evr_imgs_in V_eq_dec T _ gens l Hl' g v (evr_assoc_in V_eq_dec g l v Hv))
      as (n & Hc' & Hr'').
    rewrite Hc in Hc'. injection Hc' as <-.
    rewrite Hr' in Hr''. injection Hr'' as <-.
    exists x, u. repeat split; assumption. }
  exists l. split; [exact KG|].
  assert (Hcase : qb_from b = [] \/ qb_from b <> [])
    by (destruct (qb_from b); [left; reflexivity | right; discriminate]).
  destruct Hcase as [E0|Hne].
  - rewrite E0 in Egens. cbn in Egens. subst gens. cbn in Hl'. injection Hl' as <-.
    exact (Hempty e b Hb E0).
  - destruct (evr_part_a src_java_tys dst_java_tys obj_test V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q I d fuel T A q d_of
                qfuel fk_dv o e b vs rs Hsc0 Hb Hl Hne r Hr0) as (h & Eh & Hv).
    rewrite evr_row_tf_eq, <- Egens, Hl' in Eh. injection Eh as <-. exact Hv.
Qed.

Lemma evf_f2_in_l {X Y : Type} (R : X -> Y -> Prop) xs ys :
  Forall2 R xs ys -> forall x, In x xs -> exists y, In y ys /\ R x y.
Proof.
  induction 1 as [|x y xs ys Hr _ IH]; intros x0 Hx; [contradiction|].
  destruct Hx as [<-|Hx].
  - exists y. split; [left; reflexivity | exact Hr].
  - destruct (IH x0 Hx) as [y0 [Hy0 Hr0]]. exists y0. split; [right; exact Hy0 | exact Hr0].
Qed.

Lemma evf_member {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (src_java_tys dst_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    Q I d fuel T A q d_of qfuel fk_dv o :
  evv_valid_scope src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q I d fuel T A q d_of qfuel fk_dv o ->
  forall e vs rs r k e2 t b2 cells vs2 rs2,
    assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) -> In r rs ->
    assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e, e2) ->
    q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl t ->
    q_block_of En2_eq_dec Q e2 = Some b2 ->
    Forall2 (@evf_cell_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
               Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r t)
      (map fst (qb_from b2)) cells ->
    assoc_lookup En2_eq_dec e2 (E.evo_ens o) = Some (vs2, rs2) ->
    In (E.mk_eval_row e2 (rev cells)) rs2.
Proof.
  intros H e vs rs r k e2 t b2 cells vs2 rs2 Hl Hr Hk Et Eb2 HF E2.
  destruct H as [Hsc [Hjava [Hts [Hswf [Hpdr [Hret Hempty]]]]]].
  pose proof Hsc as Hsc0.
  destruct Hsc as (Hsch & _ & (Z & qz & HZ & Hd & Hans) & Hsat & _ & H6 & H7 & _
                   & Hchk & Hsk & Hfd & Hev).
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof
                V Ty En1 Sym Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                d fuel I Z qz T HZ Hd Hans Hsat) as Hp.
  destruct Hp as (Hnd & Hen & _ & _ & HfkT0 & _).
  (* the block of e, and the shape of t *)
  pose proof Et as Et0. unfold q_fk_transform in Et0. rewrite Hk, Eb2 in Et0.
  destruct (q_block_of En2_eq_dec Q e) as [b1|] eqn:Eb1; [|discriminate Et0].
  destruct (q_fk_of Fk2_eq_dec Q k) as [c|] eqn:Ec; [|discriminate Et0].
  injection Et0 as Et0.
  assert (Hst : tf_src t = qb_frozen (q_src Q) b2) by (rewrite <- Et0; reflexivity).
  assert (Hdt : tf_dst t = qb_frozen (q_src Q) b1) by (rewrite <- Et0; reflexivity).
  (* what the check says of t *)
  destruct (proj2 (proj2 (Proofs.eval_query_check.eqc_ok_validated_proof V Ty En1 Sym
              Fk1 Att1 En2 Fk2 Att2 Obj Cls src_java_tys dst_java_tys obj_test
              V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel fk_dv Q Hchk))
              k (ex_intro _ c (evf_assoc_in _ _ _ _ Ec)) e e2 Hk)
    as (t' & Et' & Hgt & _ & Heqt).
  rewrite Et in Et'. injection Et' as <-.
  (* the transform of r *)
  destruct (evf_row_facts src_java_tys dst_java_tys obj_test V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q I d fuel T A q d_of
              qfuel fk_dv o e b1 vs rs Hsc0 Hempty Eb1 Hl r Hr) as (l & KG & Hval).
  set (hr := Spec.base_transform.Build_transform (qb_frozen (q_src Q) b1) I l []) in *.
  set (apr := Spec.base_transform.tf_apply V_eq_dec V_eq_dec hr).
  set (hc := Spec.base_transform.Build_transform (tf_src t) I
               (evf_comp apr (tf_gens t)) (evf_comp apr (tf_sks t))).
  pose proof (Hsk e b1 Eb1) as Hsk1.
  pose proof (Hsk e2 b2 Eb2) as Hsk2.
  set (thI := Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I)).
  set (D1 := Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls
               src_java_tys (q_src Q) b1).
  assert (HfkS : forall k0 en1 en2 p0, maps_to (td_fks D1) k0 (en1, en2) ->
            Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec thI [] p0
              = Some (inr en1) ->
            Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec thI [] (t_fk k0 p0)
              = Some (inr en2)).
  { intros k0 en1 en2 p0 Hm Sp.
    pose proof (Proofs.check_sort_to_sort_of.csso_tbl_inst src_java_tys Ty_eq_dec
                  Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec I [])
      as (_ & _ & Tfk & _).
    assert (Hm' : maps_to (sch_fks (Spec.base_instance.inst_sch I)) k0 (en1, en2))
      by (rewrite Hsch; exact Hm).
    pose proof (Tfk k0 en1 en2 Hm') as L.
    unfold Spec.base_decide_sound.sort_of in Sp |- *.
    change (Spec.base_decide_free.kb_syms thI) with
      (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage I [])) in Sp |- *.
    cbn [Spec.base_decide_cong.kb_sort]. rewrite L, Sp.
    cbn [Spec.base_decide_cong.srt_eqb].
    destruct (En1_eq_dec en1 en1) as [_|Hn]; [reflexivity|contradiction Hn; reflexivity]. }
  assert (Hcell : forall g en c, maps_to (td_gens D1) g en ->
            E.ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec
              Att1_eq_dec Sk_eq_dec T A r (t_gen g) = E.ev_ok c ->
            exists n p v, c = inl n
              /\ In (n, (en, p)) (Spec.base_saturate.sat_rows T)
              /\ Spec.base_transform.tf_gen_img V_eq_dec hr g = Some v
              /\ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                   Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec thI [] v p).
  { intros g en c0 Hm Hc.
    destruct (KG g en (evp_maps_in _ _ _ Hm)) as (x & u & Hlu & Hcx & Hrow).
    cbn [E.ev_trans2] in Hc. unfold E.ev_cell in Hc. rewrite Hcx in Hc.
    cbn in Hc. injection Hc as <-.
    exists x, u, u. split; [reflexivity|split; [exact Hrow|split; [exact Hlu|]]].
    eapply Spec.base_decide_sound.pv_refl; [intros ? ? []|exact (Hen x en u Hrow)]. }
  assert (Hsplit : forall g en c, In (g, en) (qb_gens_of (qb_from b2)) ->
            @evf_cell_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
              Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r t g c ->
            fst c = g /\ exists x, snd c = inl x /\
              (fun (p : V * En1) (x : nat) => exists u v,
                 In (x, (snd p, u)) (Spec.base_saturate.sat_rows T)
                 /\ Spec.base_transform.tf_gen_img V_eq_dec hc (fst p) = Some v
                 /\ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                      thI [] v u) (g, en) x).
  { intros g en c0 Hin (Hf & u & Hi & Htr).
    split; [exact Hf|].
    assert (Hin' : In (g, en) (Spec.base_instance.inst_gens (tf_src t)))
      by (rewrite Hst; exact Hin).
    unfold E.ev_mem in Hi.
    rewrite (evp_mem_in V_eq_dec g _ (in_map fst _ _ Hin')) in Hi.
    destruct (Hgt g en Hin') as (u' & Hu' & Hty). rewrite Hi in Hu'. injection Hu' as <-.
    unfold Spec.eval_query_check.q_tf_dst_type, Spec.base_transform_check.tfc_dst_type,
      Spec.base_transform_shape.tsh_type, Spec.base_transform_shape.tsh_decls in Hty.
    rewrite Hdt in Hty.
    pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hty) as Hs.
    destruct (evf_trans2_sound obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec D1 T A r hr thI
                Hsk1 Hen HfkS
                (fun n en0 p k0 e0 H1 H2 => HfkT0 n en0 e0 p k0 H1 H2)
                Hcell u en (snd c0) Hs Htr) as (n & p & v & Ecn & Hrow & Ev & Hpv).
    exists n. split; [exact Ecn|]. exists p, v.
    split; [exact Hrow|split; [|exact Hpv]].
    exact (evf_comp_lookup V_eq_dec apr _ g u v Hi Ev). }
  rewrite (evr_from_ent _ Hsk2), evr_ent_plan_keys in HF.
  destruct (evf_cells_split
              (fun (p : V * En1) (x : nat) => exists u v,
                 In (x, (snd p, u)) (Spec.base_saturate.sat_rows T)
                 /\ Spec.base_transform.tf_gen_img V_eq_dec hc (fst p) = Some v
                 /\ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                      thI [] v u)
              _ _ cells Hsplit HF) as (xs2 & Ecells & HR).
  assert (Erc : rev cells = evr_cells (Ty:=Ty) (Sym:=Sym) (Fk1:=Fk1) (Att1:=Att1)
                  (Gen:=Gen) (Sk:=Sk) (Obj:=Obj) (map fst (qb_gens_of (qb_from b2))) xs2)
    by (rewrite Ecells; unfold evr_cells; reflexivity).
  rewrite Erc.
  refine (evf_part_b_row src_java_tys dst_java_tys obj_test V_eq_dec Ty_eq_dec
            Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
            Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q I d fuel T A q d_of
            qfuel fk_dv o e2 b2 vs2 rs2 Hsc0 Eb2 E2 hc Hst eq_refl _ _ xs2 HR).
  - intros g en Hm. cbn [Spec.base_transform.tf_src hc] in Hm.
    rewrite Hst in Hm.
    destruct (evf_f2_in_l _ _ _ HR (g, en) (evp_maps_in _ _ _ Hm))
      as (x & _ & u & v & Hrow & Ev & Hpv).
    exists v. split; [exact Ev|].
    pose proof (Proofs.base_decide_sound.provable_well_sorted_proof
                  V Ty En1 Sym Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                  thI [] v u Hpv) as (_ & s0 & Sv & Su).
    assert (Hu0 : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec thI [] u
              = Some (inr en)) by exact (Hen x en u Hrow).
    rewrite Hu0 in Su. rewrite <- Su in Sv. exact Sv.
  - intros w Hw. change (In w (Spec.base_instance.inst_eqs (tf_src t))) in Hw.
    destruct (proj1 (proj2 (Proofs.base_transform_check.tf_eqs_check_ok_iff_proof
                V Ty En1 Sym Fk1 Att1 V V V V Obj Cls src_java_tys obj_test V_eq_dec
                Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec
                V_eq_dec V_eq_dec _ t)) Heqt w Hw)
      as (tl & tr & s & [Etl Etr] & Tl & Tr & _ & _ & Ask).
    unfold Spec.base_transform_check.tfc_ask, Spec.eval_query_check.q_dp,
      Spec.base_decide.ask in Ask.
    match type of Ask with
    | match ?B with _ => _ end = _ => destruct B as [qd|why] eqn:Ed; [|discriminate Ask]
    end.
    assert (Hs0 : exists s0, s = Spec.sort_with_check_agree.sws_sort s0)
      by (destruct s as [ty|en0]; [exists (inl ty)|exists (inr en0)]; reflexivity).
    destruct Hs0 as (s0 & ->).
    pose proof (Proofs.check_sort_to_sort_of.check_sort_to_sort_of_proof
                  V Ty En1 Sym Fk1 Att1 V V V V Obj Cls src_java_tys obj_test V_eq_dec
                  Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec
                  Obj_eq_dec t [] [tl; tr] tl s0 (or_introl eq_refl) Tl) as Sl.
    pose proof (Proofs.check_sort_to_sort_of.check_sort_to_sort_of_proof
                  V Ty En1 Sym Fk1 Att1 V V V V Obj Cls src_java_tys obj_test V_eq_dec
                  Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec
                  Obj_eq_dec t [] [tl; tr] tr s0 (or_intror (or_introl eq_refl)) Tr) as Sr.
    unfold Spec.pi_universal.pu_th_with in Sl, Sr. cbn [app] in Sl, Sr.
    set (jsD := Spec.pi_universal.pu_term_values src_java_tys obj_test Ty_eq_dec
                  (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                     (Spec.base_collage.inst_collage (tf_dst t)))) [tl; tr]) in Sl, Sr.
    rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
               V Ty En1 Sym Fk1 Att1 V V Obj (tf_dst t) jsD) in Sl, Sr.
    assert (HacD : forall p, In p jsD ->
              Spec.pi_universal.pu_obj_accepted src_java_tys obj_test Ty_eq_dec
                (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                   (Spec.base_collage.inst_collage (tf_dst t)))) p = true)
      by (intros p Hp; apply filter_In in Hp; exact (proj2 Hp)).
    pose proof (Hpdr e qfuel _ qd jsD Ed HacD) as Hright.
    assert (Hpl : Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                    Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec
                    (Spec.base_saturate_correct.col_theory
                       (Spec.pi_inst.pi_declare
                          (Spec.base_collage.inst_collage (tf_dst t)) jsD)) [] tl tr).
    { refine (proj1 (Hright [] tl tr _) Ask).
      split; [intros ? ? []|]. exists s0. split; [exact Sl|exact Sr]. }
    rewrite Hdt in Hpl.
    assert (Esorts : Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                       (Spec.base_collage.inst_collage (tf_dst t)))
                   = Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                       (Spec.base_collage.inst_collage I)))
      by (rewrite Hdt; cbn; rewrite Hsch; reflexivity).
    set (imgs := flat_map (fun w0 =>
                   match apr (Spec.base_instance.ieq_lhs w0),
                         apr (Spec.base_instance.ieq_rhs w0) with
                   | inl a, inl b0 => [a; b0]
                   | _, _ => []
                   end) (Spec.base_instance.inst_eqs (qb_frozen (q_src Q) b1))).
    set (jsI := jsD ++ Spec.pi_universal.pu_term_values src_java_tys obj_test Ty_eq_dec
                  (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                     (Spec.base_collage.inst_collage I))) imgs).
    unfold evv_tf_valid in Hval. cbv zeta in Hval.
    destruct Hval as (Vg & _ & Ve).
    assert (Hpu : Spec.pi_universal.pu_tf_valid V_eq_dec V_eq_dec
              (Spec.prov_eq_cong_declared.pcd_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                 Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                 (Spec.prov_eq_cong_declared.pcd_th_dst (tf_dst hr) jsI))
              (Spec.prov_eq_cong_declared.pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec
                 Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                 (Spec.prov_eq_cong_declared.pcd_th_dst (tf_dst hr) jsI))
              (tf_src hr) (tf_dst hr) hr).
    { split; [reflexivity|split; [reflexivity|split; [|split]]].
      - intros g en Hm. destruct (Vg g en Hm) as (u & Eu & Su). exists u.
        split; [exact Eu|].
        unfold Spec.prov_eq_cong_declared.pcd_sort, Spec.prov_eq_cong_declared.pcd_th_dst.
        rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
                   V Ty En1 Sym Fk1 Att1 Gen Sk Obj (tf_dst hr) jsI).
        apply (Proofs.declare_monotone.declare_monotone_sort_proof
                 V Ty En1 Sym Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                 Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                 (Spec.base_collage.inst_collage (tf_dst hr)) [] jsI [] u (inr en)
                 (incl_nil_l _)).
        rewrite (Proofs.declare_monotone.declare_monotone_nil_proof
                   V Ty En1 Sym Fk1 Att1 Gen Sk Obj). exact Su.
      - intros s1 ty Hm. exfalso. cbn in Hm. rewrite Hsk1 in Hm.
        exact (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm).
      - intros w0 Hw0. destruct (Ve w0 Hw0) as (l0 & r0 & Him & Hpe).
        exists l0, r0. split; [exact Him|].
        pose proof Him as Him'.
        unfold Spec.base_transform_check.tfc_images, Spec.base_transform_check.tfc_trans
          in Him'.
        destruct Him' as (El0 & Er0).
        unfold Spec.pi_universal.pu_eq_with in Hpe.
        pose proof (Proofs.declare_monotone.declare_monotone_th_with_provable_proof
                      V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls src_java_tys obj_test V_eq_dec
                      Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
                      Obj_eq_dec En1_eq_dec (tf_dst hr) [] jsI [l0; r0] [] [] l0 r0)
          as M.
        unfold Spec.prov_eq_cong_declared.pcd_eq, Spec.prov_eq_cong_declared.pcd_th_dst.
        refine (eq_rect _ (fun Z => Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  En1_eq_dec (Spec.base_saturate_correct.col_theory
                    (Spec.pi_inst.pi_dec_collage (tf_dst hr) Z)) [] l0 r0)
                  (M _ Hpe) _ (app_nil_r jsI)).
        intros p Hp. unfold Spec.declare_monotone.dm_declared in Hp |- *.
        cbn [app] in Hp. apply in_or_app. left. unfold jsI. apply in_or_app. right.
        refine (evf_values_incl src_java_tys obj_test Ty_eq_dec _ [l0; r0] imgs _ p Hp).
        intros x Hx. unfold imgs. apply in_flat_map. exists w0.
        split; [exact Hw0|]. change (tf_apply V_eq_dec V_eq_dec hr) with apr in El0, Er0.
        rewrite El0, Er0. exact Hx. }
    destruct (Proofs.prov_eq_cong_declared.prov_eq_cong_declared_proof
                V Ty En1 Sym Fk1 Att1 V V Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                En1_eq_dec hr jsD jsI (eq_sym Hsch) Hpu (incl_appl _ (incl_refl _))
                tl tr Hpl) as (a & b0 & Ea & Eb & Rab).
    assert (Comp : forall (w1 : term V Ty Sym Fk1 Att1 V V Obj) w' v,
              tf_apply V_eq_dec V_eq_dec t w1 = inl w' -> apr w' = inl v ->
              tf_apply V_eq_dec V_eq_dec hc w1 = inl v).
    { refine (evf_tf_apply_comp V_eq_dec V_eq_dec V_eq_dec V_eq_dec t hr hc _ _).
      - intros g u v H1 H2. exact (evf_comp_lookup V_eq_dec apr _ g u v H1 H2).
      - intros s1 u v H1 H2. exact (evf_comp_lookup V_eq_dec apr _ s1 u v H1 H2). }
    exists a, b0, jsI. split; [split|split].
    + exact (Comp _ _ _ Etl Ea).
    + exact (Comp _ _ _ Etr Eb).
    + intros p Hp. unfold jsI in Hp. apply in_app_or in Hp as [Hp|Hp].
      * rewrite <- Esorts. exact (HacD p Hp).
      * apply filter_In in Hp. exact (proj2 Hp).
    + unfold Spec.prov_eq_cong_declared.pcd_eq, Spec.prov_eq_cong_declared.pcd_th_dst
        in Rab.
      rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
                 V Ty En1 Sym Fk1 Att1 Gen Sk Obj (tf_dst hr) jsI) in Rab.
      exact Rab.
Qed.

(* ------------------------------------------------------------------ *)
(* Part (2) of eval_out_valid.                                         *)
(* ------------------------------------------------------------------ *)

Lemma evv_part2 :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                          (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (qfuel : nat) (fk_dv : Fk2 -> bool)
         (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    evv_valid_scope src_java_tys dst_java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q I d fuel T A q d_of qfuel fk_dv o ->
    forall e vs rs r k e2,
      Spec.base_term_type.assoc_lookup En2_eq_dec e (Spec.eval_inst.evo_ens o)
      = Some (vs, rs) ->
      In r rs ->
      Spec.base_term_type.assoc_lookup Fk2_eq_dec k
        (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q)) = Some (e, e2) ->
      exists fl r' vs2 rs2,
        evv_row_lookup
          (Spec.eval_inst.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj
             V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
          r (Spec.eval_inst.evo_fks o) = Some fl
        /\ Spec.base_term_type.assoc_lookup Fk2_eq_dec k fl = Some r'
        /\ Spec.base_term_type.assoc_lookup En2_eq_dec e2 (Spec.eval_inst.evo_ens o)
           = Some (vs2, rs2)
        /\ In r' rs2.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls src_java_tys dst_java_tys
    obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q I d fuel T A q d_of qfuel fk_dv o H.
  pose proof (evf_member src_java_tys dst_java_tys obj_test V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q I d fuel T A q d_of
                qfuel fk_dv o H) as Hmem.
  destruct H as [Hsc [_ [_ [Hswf _]]]].
  destruct Hsc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hev).
  destruct Hswf as (_ & _ & _ & _ & Hfk5 & _).
  exact (evf_part2_of_member V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
           Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec Q T A q o Hev (fun k0 a b0 Hk0 => proj1 (Hfk5 k0 a b0 Hk0)) Hmem).
Qed.

Print Assumptions evv_part2.
