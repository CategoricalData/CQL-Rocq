(* Proof of the step ecl_w2_eq_typed (sub-step of ecl_s_w2, piece
   eval-comp-law). The statement is in
   Proofs/eval_comp_law_path_iface.v and is not changed here.

   Idea. Unfold qc_q2_eq on a Q2 WHERE equation eq2 of b2 that succeeds.
   (1) The lhs sort is an entity sort en: a type sort would need a
       typeside sort of q_src Q2 = q_dst Q1, which is empty (ecl_empty_ts).
   (2) q_block_of Q1 en = Some b1 is the success branch of qc_q1_block.
   (3) Q1's FROM list has only entity variables, pairwise distinct
       (ecl_query_ok Q1), so the mapped list of qc_map is map fst of
       the FROM list, and qc_map_forall2 gives the Forall2.
   (4) The rhs sort: Q2 passes eval_query_check, so q_blocks_sorted gives
       one sort for both sides of eq2 (q_frozen_type); on the block's
       dedup-identity that is qc_q2_type of both sides. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.rel_query Spec.eval_comp_law.
From CqlCoq Require Spec.eval_query_check Spec.eval_query_comp Spec.base_typeside
  Spec.base_sig.
From CqlCoq Require Proofs.eval_query_check Proofs.eval_query_comp_core.
From CqlCoq Require Import Proofs.eval_comp_law_path_iface.
Set Warnings "-register-all".

(* A duplicate-free list of pairs is its own dedup (qc_dedup). *)
Lemma ecl_w2_eq_typed_dedup_id {V X : Type}
    (V_eq_dec : forall x z : V, {x = z} + {x <> z}) (l : list (V * X)) :
  forall seen, NoDup (map fst l) -> (forall x, In x (map fst l) -> ~ In x seen) ->
  Spec.eval_query_comp.qc_dedup V_eq_dec seen l = l.
Proof.
  induction l as [|[x s] l IH]; intros seen Hnd Hs; cbn; [reflexivity|].
  inversion Hnd as [|? ? Hx Hnd']; subst.
  destruct (Spec.base_term_type.mem_dec V_eq_dec x seen) eqn:Em.
  - exfalso. apply (Hs x (or_introl eq_refl)).
    clear -Em. induction seen as [|a seen IHs]; cbn in Em; [discriminate|].
    destruct (V_eq_dec x a) as [->|_]; [left; reflexivity|right; auto].
  - f_equal. apply IH; [exact Hnd'|].
    intros z Hz [<-|Hz']; [exact (Hx Hz)|]. exact (Hs z (or_intror Hz) Hz').
Qed.

(* A FROM list with no type-sorted variable: its generators are all of it. *)
Lemma ecl_w2_eq_typed_gens_all {V En Ty : Type} (l : list (V * (En + Ty))) :
  Spec.rel_query.qb_sks_of l = [] ->
  map fst (Spec.rel_query.qb_gens_of l) = map fst l.
Proof.
  induction l as [|[x [en|ty]] l IH]; intro H; cbn in *.
  - reflexivity.
  - f_equal. apply IH. exact H.
  - discriminate H.
Qed.

(* Pointwise transfer of a Forall2. *)
Lemma ecl_w2_eq_typed_f2_conv {A B : Type} (R S : A -> B -> Prop)
    (l1 : list A) (l2 : list B) :
  Forall2 R l1 l2 -> (forall a b, R a b -> S a b) -> Forall2 S l1 l2.
Proof.
  intros H HS. induction H as [|x y l1' l2' Hxy HF IH].
  - constructor.
  - constructor; [apply HS; exact Hxy | exact IH].
Qed.

Theorem ecl_w2_eq_typed_proof : ecl_w2_eq_typed.
Proof.
  intros until o12.
  intros Hctx e b b2 ps r Hblk eq2 es Hin Hq.
  unfold ecl_pth_ctx in Hctx.
  destruct Hctx as (_ & _ & Hqok1 & Hqok2 & _ & Hts1 & _).
  unfold ecl_empty_ts in Hts1. destruct Hts1 as (Hts1a & _).
  unfold ecl_pth_blk in Hblk.
  destruct Hblk as (_ & Hb2 & _).
  unfold ecl_query_ok in Hqok1, Hqok2.
  destruct Hqok1 as (_ & _ & _ & _ & _ & Hsks1 & Hnd1).
  destruct Hqok2 as (_ & _ & _ & _ & Hchk2 & Hsks2 & Hnd2).
  (* Q2 is sorted: one sort for both sides of each WHERE equation. *)
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof
       V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys java_tys obj_test
       V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
       En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel fk_dv2 false Q2
       (or_introl Hchk2))
    as (_ & Hsorted2 & _).
  destruct (Hsorted2 e b2 Hb2) as (_ & _ & Hwh).
  destruct (Hwh eq2 Hin) as (s & Hls & Hrs).
  (* On b2's FROM list (no duplicates) qc_q2_type is q_frozen_type. *)
  assert (EqT : forall t,
    Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Q2 b2 t
    = Spec.eval_query_check.q_frozen_type V Ty En2 Sym Fk2 Att2 Obj Cls java_tys
        obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        (Spec.rel_query.q_src Q2) b2 t).
  { intro t. unfold Spec.eval_query_comp.qc_q2_type,
      Spec.eval_query_check.q_frozen_type, Spec.eval_query_check.q_frozen_decls.
    rewrite (ecl_w2_eq_typed_dedup_id V_eq_dec (Spec.rel_query.qb_from b2) []
               (Hnd2 e b2 Hb2) (fun _ _ H => H)).
    reflexivity. }
  unfold Spec.eval_query_comp.qc_q2_eq in Hq.
  cbv zeta in Hq.
  revert Hq.
  destruct (Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
              java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
              Att2_eq_dec Q2 b2 (Spec.base_instance.ieq_lhs eq2))
    as [sl | w why] eqn:Hl.
  - destruct sl as [ty | en].
    + (* type sort: no type sort in the empty typeside of q_src Q1 *)
      intro Hq. unfold Spec.eval_query_comp.qc_src_has_ty in Hq.
      first [ rewrite Hts1a in Hq | erewrite Hts1a in Hq | setoid_rewrite Hts1a in Hq ].
      cbn in Hq. discriminate.
    + unfold Spec.eval_query_comp.qc_q1_block.
      destruct (Spec.rel_query.q_block_of En2_eq_dec Q1 en) as [b1|] eqn:Eb.
      2: { intro Hq. cbn in Hq. discriminate. }
      intro Hq. cbn in Hq.
      assert (Hdom : map fst (Spec.rel_query.qb_gens_of
                  (Spec.eval_query_comp.qc_dedup V_eq_dec [] (Spec.rel_query.qb_from b1)))
                ++ map fst (Spec.rel_query.qb_sks_of
                  (Spec.eval_query_comp.qc_dedup V_eq_dec [] (Spec.rel_query.qb_from b1)))
              = map fst (Spec.rel_query.qb_from b1)).
      { rewrite (ecl_w2_eq_typed_dedup_id V_eq_dec (Spec.rel_query.qb_from b1) []
                   (Hnd1 en b1 Eb) (fun _ _ H => H)).
        rewrite (Hsks1 en b1 Eb).
        rewrite ecl_w2_eq_typed_gens_all by exact (Hsks1 en b1 Eb).
        cbn. apply app_nil_r. }
      rewrite Hdom in Hq.
      apply Proofs.eval_query_comp_core.qc_map_forall2 in Hq.
      (* rhs sort is the same entity sort *)
      assert (Hs : s = Spec.base_term_type.s_en en).
      { pose proof (EqT (Spec.base_instance.ieq_lhs eq2)) as E1.
        rewrite Hl in E1. congruence. }
      exists en, b1. split; [reflexivity |]. split.
      { rewrite EqT. rewrite <- Hs. exact Hrs. }
      split; [exact Eb|].
      eapply ecl_w2_eq_typed_f2_conv; [exact Hq|].
      intros a x Hax. cbv beta in Hax.
      match type of Hax with
      | (match ?m with _ => _ end) = _ =>
          destruct m as [xl|er1] eqn:H1; [|discriminate]
      end.
      match type of Hax with
      | (match ?m with _ => _ end) = _ =>
          destruct m as [xr|er2] eqn:H2; [|discriminate]
      end.
      injection Hax as <-.
      cbn. split; reflexivity.
  - intro Hq. cbn in Hq. discriminate.
Qed.

Print Assumptions ecl_w2_eq_typed_proof.
