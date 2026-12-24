(* Piece pi-universal-nodup: part (e) of step
   pun_step_onto_HB, Proofs.pi_universal_nodup_s06_parts.pun6_HB_taeqs
   (T respects the type-algebra equations of D = Delta_M(y t)).

   Done here (all Qed):
     - YA is y(t)'s type algebra: talg_of (map_dst M)
       (inst_collage (repr_pres (map_dst M) tt t)) (pp_ytab P) = ta_ok YA
       (p6t_part_prep, p6t_prep_talg, p6t_dlo_talg: delta_inst copies A
       into dlo_talg, so the delta hypothesis pins YA);
     - an equation of YA is either a ground collage equation of y(t)
       translated (talg_col_eqs) or a schema equation instantiated at a
       row x of y(t) (talg_sch_eqs / talg_sch_eq) (p6t_talg_of_in and the p6t_*_in lemmas above it);
     - pun6t_reduce: pun6t_core_col -> pun6t_core_sch -> pun6_HB_taeqs.
     - pun6t_core_col_proof: pun6t_core_col (helpers in
       Proofs/pi_universal_nodup_s06_tacol.v).
   pun6t_core_sch is proved in Proofs/pi_universal_nodup_s06_tasch.v
   (pun6t_core_sch_proof). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_onto
  Proofs.pi_universal_nodup_s06_parts
  Spec.pi_universal_nodup Spec.pi_universal Spec.pi_inst_complete Spec.pi_inst
  Spec.pi_repr Spec.pi_parts_by_prep Spec.base_typeside
  Spec.base_term Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_decide Spec.base_collage Spec.base_term_type
  Spec.base_talg Spec.base_transform Spec.base_transform_check Spec.delta_inst
  Proofs.delta_inst_valid Proofs.pi_parts_by_prep Proofs.pi_fk_target_sound
  Proofs.pi_inst.
From CqlCoq Require Spec.base_typeside_check Spec.base_schema_check
  Spec.base_transform_shape Spec.sort_with_check_agree
  Proofs.pi_universal_nodup_s06_tacol Proofs.pi_universal_nodup_s10_ty
  Proofs.check_sort_to_sort_of Proofs.pi_universal_nodup_base
  Proofs.base_term Proofs.base_term_type.
Set Warnings "-register-all,-notation-overridden".

(* delta_inst copies the type algebra it is given into dlo_talg. *)
Lemma p6t_dlo_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A out :
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
  = Spec.delta_inst.dl_ok out ->
  Spec.delta_inst.dlo_talg out = A.
Proof.
  intro H. unfold Spec.delta_inst.delta_inst in H.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [rows [_ H1]].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [_ H2]].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e1 [_ H3]].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e2 [_ H4]].
  cbv beta zeta in H4. injection H4 as <-. reflexivity.
Qed.

(* pi_prep, looked into: y(t)'s type algebra and Delta_M of it. *)
Lemma p6t_prep_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t YT DO pl :
  Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t = Spec.pi_inst.pi_ok (YT, (DO, pl)) ->
  exists YA,
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M)
      (Spec.base_collage.inst_collage
         (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
            (Spec.base_mapping.map_dst M) tt t)) YT
    = Spec.base_talg.ta_ok YA
    /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec M YT YA
    = Spec.delta_inst.dl_ok DO.
Proof.
  intro H. unfold Spec.pi_inst.pi_prep in H. cbv zeta in H.
  match type of H with
  | context [match ?x with Spec.pi_repr.rr_stop _ => _ | Spec.pi_repr.rr_ok _ => _ end] =>
      destruct x as [YT0|w] eqn:E1
  end; [|discriminate H].
  match type of H with
  | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x as [YA|w] eqn:E2
  end; [|discriminate H].
  match type of H with
  | context [match ?x with Spec.delta_inst.dl_stop _ => _ | Spec.delta_inst.dl_ok _ => _ end] =>
      destruct x as [DO0|w] eqn:E3
  end; [|discriminate H].
  cbv zeta in H.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pl0 & _ & H4). cbv beta in H4.
  injection H4 as <- <- <-. exists YA. split; [exact E2|exact E3].
Qed.

(* A part found by pu_part is fixed by pi_prep at its entity. *)
Lemma p6t_part_prep {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dI dY fuel size M IP o t P :
  @Spec.pi_inst.pi_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
  = Spec.pi_inst.pi_ok o ->
  Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
  Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t
  = Spec.pi_inst.pi_ok (Spec.pi_inst.pp_ytab P, (Spec.pi_inst.pp_delta P, Spec.pi_inst.pp_plan P)).
Proof.
  intros Hpi HP.
  unfold Spec.pi_universal.pu_part in HP.
  apply Proofs.pi_fk_target_sound.pft_key_lookup_in in HP. apply in_map_iff in HP.
  destruct HP as (q & Hq & Hin). injection Hq as Hen Hq. subst q.
  destruct (Proofs.pi_parts_by_prep.pi_parts_by_prep_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ Hpi) as [Hfix _].
  destruct (Proofs.pi_parts_by_prep.forall2_in_r _ _ _ Hfix P Hin) as (t0 & _ & Ht0 & Hprep).
  rewrite <- Ht0 in Hprep. rewrite Hen in Hprep. exact Hprep.
Qed.

(* Splitting an equation of talg_of. *)
Section Split.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation TE := (Spec.base_talg.trans_eq V_eq_dec Ty_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation TX := (@Spec.base_talg.trans_x V Ty En Sym Fk Att Gen Sk Obj
                              Fk_eq_dec Gen_eq_dec).

  Lemma p6t_trans_eq_in T l r k a b :
    TE T l r = Spec.base_talg.ta_ok k -> In (a, b) k ->
    TX T l = Spec.base_talg.ta_ok a /\ TX T r = Spec.base_talg.ta_ok b.
  Proof.
    unfold Spec.base_talg.trans_eq. intros H Hin.
    destruct (TX T l) as [l'|w]; [|discriminate H].
    destruct (TX T r) as [r'|w]; [|discriminate H].
    destruct (Spec.base_talg.talg_term_eqb _ _ _ _ _ _ l' r');
      injection H as <-; [destruct Hin|].
    destruct Hin as [Hin|[]]. injection Hin as <- <-. split; reflexivity.
  Qed.

  Lemma p6t_col_eqs_in T es k a b :
    Spec.base_talg.talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T es = Spec.base_talg.ta_ok k ->
    In (a, b) k ->
    exists ce : Spec.base_collage.col_eq V Ty En Sym Fk Att Gen Sk Obj,
      In ce es /\ Spec.base_collage.ceq_ctx ce = []
      /\ Spec.base_saturate.has_type_type (Spec.base_collage.ceq_lhs ce) = Some true
      /\ TX T (Spec.base_collage.ceq_lhs ce) = Spec.base_talg.ta_ok a
      /\ TX T (Spec.base_collage.ceq_rhs ce) = Spec.base_talg.ta_ok b.
  Proof.
    revert k. induction es as [|ce es IH]; intros k H Hin.
    - cbn in H. injection H as <-. destruct Hin.
    - cbn [Spec.base_talg.talg_col_eqs] in H.
      destruct (Spec.base_collage.ceq_ctx ce) as [|c cs] eqn:Ec.
      + destruct (Spec.base_saturate.has_type_type (Spec.base_collage.ceq_lhs ce))
          as [[|]|] eqn:Eh; [| |discriminate H].
        * destruct (TE T (Spec.base_collage.ceq_lhs ce) (Spec.base_collage.ceq_rhs ce))
            as [k1|w] eqn:E1; [|discriminate H].
          destruct (Spec.base_talg.talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T es) as [k2|w] eqn:E2;
            [|discriminate H].
          injection H as <-. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
          -- destruct (p6t_trans_eq_in _ _ _ _ _ _ E1 Hin) as [Ha Hb].
             exists ce. split; [left; reflexivity|]. repeat split; assumption.
          -- destruct (IH k2 eq_refl Hin) as (ce' & Hce & R).
             exists ce'. split; [right; exact Hce|exact R].
        * destruct (IH k H Hin) as (ce' & Hce & R).
          exists ce'. split; [right; exact Hce|exact R].
      + destruct (IH k H Hin) as (ce' & Hce & R).
        exists ce'. split; [right; exact Hce|exact R].
  Qed.

  Lemma p6t_sch_eq_in T se k a b :
    Spec.base_talg.talg_sch_eq V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T se = Spec.base_talg.ta_ok k ->
    In (a, b) k ->
    exists x q,
      In x (Spec.base_saturate.sat_en En_eq_dec T (Spec.base_schema.sch_eq_en se))
      /\ Spec.base_saturate.sat_repr T x = Some q
      /\ TX T (Spec.base_talg.subst1 V_eq_dec (Spec.base_schema.sch_eq_var se) q
                 (Spec.base_collage.col_sch_lift (Spec.base_schema.sch_eq_lhs se)))
         = Spec.base_talg.ta_ok a
      /\ TX T (Spec.base_talg.subst1 V_eq_dec (Spec.base_schema.sch_eq_var se) q
                 (Spec.base_collage.col_sch_lift (Spec.base_schema.sch_eq_rhs se)))
         = Spec.base_talg.ta_ok b.
  Proof.
    unfold Spec.base_talg.talg_sch_eq.
    generalize (Spec.base_saturate.sat_en En_eq_dec T (Spec.base_schema.sch_eq_en se)) as xs.
    intro xs. revert k. induction xs as [|x xs IH]; intros k H Hin.
    - cbn in H. injection H as <-. destruct Hin.
    - cbn beta iota fix in H.
      destruct (Spec.base_saturate.sat_repr T x) as [q|] eqn:Eq; [|discriminate H].
      match type of H with
      | context [match TE T ?l ?r with _ => _ end] =>
          destruct (TE T l r) as [k1|w] eqn:E1; [|discriminate H]
      end.
      match type of H with
      | context [match ?X with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
          destruct X as [k2|w] eqn:E2; [|discriminate H]
      end.
      injection H as <-. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
      + destruct (p6t_trans_eq_in _ _ _ _ _ _ E1 Hin) as [Ha Hb].
        exists x, q. split; [left; reflexivity|]. repeat split; assumption.
      + destruct (IH k2 eq_refl Hin) as (x' & q' & Hx & R).
        exists x', q'. split; [right; exact Hx|exact R].
  Qed.

  Lemma p6t_sch_eqs_in T es k a b :
    Spec.base_talg.talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T es = Spec.base_talg.ta_ok k ->
    In (a, b) k ->
    exists se, In se es
      /\ Spec.base_saturate.sch_side_is_entity (Spec.base_schema.sch_eq_lhs se) = false
      /\ exists k1, Spec.base_talg.talg_sch_eq V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
           Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T se = Spec.base_talg.ta_ok k1
         /\ In (a, b) k1.
  Proof.
    revert k. induction es as [|se es IH]; intros k H Hin.
    - cbn in H. injection H as <-. destruct Hin.
    - cbn [Spec.base_talg.talg_sch_eqs] in H.
      destruct (Spec.base_saturate.sch_side_is_entity (Spec.base_schema.sch_eq_lhs se)) eqn:Es.
      + destruct (IH k H Hin) as (se' & Hse & R).
        exists se'. split; [right; exact Hse|exact R].
      + destruct (Spec.base_talg.talg_sch_eq V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T se)
          as [k1|w] eqn:E1; [|discriminate H].
        destruct (Spec.base_talg.talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T es)
          as [k2|w] eqn:E2; [|discriminate H].
        injection H as <-. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
        * exists se. split; [left; reflexivity|]. split; [exact Es|].
          exists k1. split; [exact E1|exact Hin].
        * destruct (IH k2 eq_refl Hin) as (se' & Hse & R).
          exists se'. split; [right; exact Hse|exact R].
  Qed.

  Lemma p6t_talg_of_in sc C T A a b :
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = Spec.base_talg.ta_ok A ->
    In (a, b) (Spec.base_talg.talg_eqs A) ->
    (exists ce : Spec.base_collage.col_eq V Ty En Sym Fk Att Gen Sk Obj,
      In ce (Spec.base_collage.col_eqs C) /\ Spec.base_collage.ceq_ctx ce = []
      /\ Spec.base_saturate.has_type_type (Spec.base_collage.ceq_lhs ce) = Some true
      /\ TX T (Spec.base_collage.ceq_lhs ce) = Spec.base_talg.ta_ok a
      /\ TX T (Spec.base_collage.ceq_rhs ce) = Spec.base_talg.ta_ok b)
    \/
    (exists se x q, In se (Spec.base_schema.sch_eqs sc)
      /\ Spec.base_saturate.sch_side_is_entity (Spec.base_schema.sch_eq_lhs se) = false
      /\ In x (Spec.base_saturate.sat_en En_eq_dec T (Spec.base_schema.sch_eq_en se))
      /\ Spec.base_saturate.sat_repr T x = Some q
      /\ TX T (Spec.base_talg.subst1 V_eq_dec (Spec.base_schema.sch_eq_var se) q
                 (Spec.base_collage.col_sch_lift (Spec.base_schema.sch_eq_lhs se)))
         = Spec.base_talg.ta_ok a
      /\ TX T (Spec.base_talg.subst1 V_eq_dec (Spec.base_schema.sch_eq_var se) q
                 (Spec.base_collage.col_sch_lift (Spec.base_schema.sch_eq_rhs se)))
         = Spec.base_talg.ta_ok b).
  Proof.
    unfold Spec.base_talg.talg_of. intros H Hin.
    destruct (Spec.base_talg.talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec T (Spec.base_collage.col_eqs C))
      as [e1|w] eqn:E1; [|discriminate H].
    destruct (Spec.base_talg.talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T (Spec.base_schema.sch_eqs sc))
      as [e2|w] eqn:E2; [|discriminate H].
    injection H as <-. cbn [Spec.base_talg.talg_eqs] in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    - left. exact (p6t_col_eqs_in _ _ _ _ _ E1 Hin).
    - right. destruct (p6t_sch_eqs_in _ _ _ _ _ E2 Hin) as (se & Hse & Hs & k1 & Ek1 & Hk1).
      destruct (p6t_sch_eq_in _ _ _ _ _ Ek1 Hk1) as (x & q & Hx & Hq & Ha & Hb).
      exists se, x, q. repeat split; assumption.
  Qed.
End Split.

Print Assumptions p6t_talg_of_in.
Print Assumptions p6t_part_prep.

Definition pun6t_core_col : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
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
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (g : GenJ) (t : En2)
      (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) (YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj) (T : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Gen Sk Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ)) f ->
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
    Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec M (Spec.pi_inst.pp_ytab P) YA
      = Spec.delta_inst.dl_ok (Spec.pi_inst.pp_delta P) ->
    Spec.base_transform.tf_src T = Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P) ->
    Spec.base_transform.tf_dst T = IP ->
    Proofs.pi_universal_nodup_s06_parts.pun6_TG_gens java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g ->
    Proofs.pi_universal_nodup_s06_parts.pun6_TG_sks java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g ->
    forall ce a b ea eb,
      In ce (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (Spec.base_mapping.map_dst M) tt t))) ->
      Spec.base_collage.ceq_ctx ce = [] ->
      Spec.base_saturate.has_type_type (Spec.base_collage.ceq_lhs ce) = Some true ->
      Spec.base_talg.trans_x Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec (Spec.pi_inst.pp_ytab P) (Spec.base_collage.ceq_lhs ce) = Spec.base_talg.ta_ok a ->
      Spec.base_talg.trans_x Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec (Spec.pi_inst.pp_ytab P) (Spec.base_collage.ceq_rhs ce) = Spec.base_talg.ta_ok b ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj a = Spec.delta_inst.dl_ok ea ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj b = Spec.delta_inst.dl_ok eb ->
      exists l r0, Spec.base_transform_check.tfc_images (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) T
                     (@Spec.base_instance.Build_inst_eq V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj ea eb) l r0 /\ (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) l r0.

Definition pun6t_core_sch : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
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
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (g : GenJ) (t : En2)
      (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) (YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj) (T : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Gen Sk Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ)) f ->
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
    Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec M (Spec.pi_inst.pp_ytab P) YA
      = Spec.delta_inst.dl_ok (Spec.pi_inst.pp_delta P) ->
    Spec.base_transform.tf_src T = Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P) ->
    Spec.base_transform.tf_dst T = IP ->
    Proofs.pi_universal_nodup_s06_parts.pun6_TG_gens java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g ->
    Proofs.pi_universal_nodup_s06_parts.pun6_TG_sks java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP JT DJ P f T g ->
    forall se x q a b ea eb,
      In se (Spec.base_schema.sch_eqs (Spec.base_mapping.map_dst M)) ->
      Spec.base_saturate.sch_side_is_entity (Spec.base_schema.sch_eq_lhs se) = false ->
      In x (Spec.base_saturate.sat_en En2_eq_dec (Spec.pi_inst.pp_ytab P) (Spec.base_schema.sch_eq_en se)) ->
      Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P) x = Some q ->
      Spec.base_talg.trans_x Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec (Spec.pi_inst.pp_ytab P) (Spec.base_talg.subst1 V_eq_dec (Spec.base_schema.sch_eq_var se) q (Spec.base_collage.col_sch_lift (Spec.base_schema.sch_eq_lhs se))) = Spec.base_talg.ta_ok a ->
      Spec.base_talg.trans_x Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec (Spec.pi_inst.pp_ytab P) (Spec.base_talg.subst1 V_eq_dec (Spec.base_schema.sch_eq_var se) q (Spec.base_collage.col_sch_lift (Spec.base_schema.sch_eq_rhs se))) = Spec.base_talg.ta_ok b ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj a = Spec.delta_inst.dl_ok ea ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj b = Spec.delta_inst.dl_ok eb ->
      exists l r0, Spec.base_transform_check.tfc_images (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) T
                     (@Spec.base_instance.Build_inst_eq V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj ea eb) l r0 /\ (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) l r0.

(* The reduction: YA is y(t)'s type algebra, and each of its equations
   is of one of the two kinds the cores handle. *)
Lemma pun6t_reduce :
  pun6t_core_col -> pun6t_core_sch -> Proofs.pi_universal_nodup_s06_parts.pun6_HB_taeqs.
Proof.
  intros Hcol Hsch. unfold Proofs.pi_universal_nodup_s06_parts.pun6_HB_taeqs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P YA T
    Hen Hpi Hnd1 Hnd2 HJ Hf Hg Hpart Hdelta HTs HTd HTG HTS a b ea eb Hab Ea Eb.
  pose proof Hpi as (_&_&_&_&_&_&_&_&_&Hpinst).
  pose proof (p6t_part_prep java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpinst Hpart)
    as Hprep.
  destruct (p6t_prep_talg V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t _ _ _ Hprep)
    as (YA0 & Htalg & Hdl0).
  assert (EYA : YA = YA0).
  { rewrite <- (p6t_dlo_talg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hdelta).
    exact (p6t_dlo_talg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hdl0). }
  subst YA0.
  destruct (p6t_talg_of_in V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
              _ _ _ _ a b Htalg Hab)
    as [(ce & Hce & Hctx & Hty & Ha & Hb)|(se & x & q & Hse & Hs & Hx & Hq & Ha & Hb)].
  - exact (Hcol V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
      java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P YA T
      Hen Hpi Hnd1 Hnd2 HJ Hf Hg Hpart Hdelta HTs HTd HTG HTS
      ce a b ea eb Hce Hctx Hty Ha Hb Ea Eb).
  - exact (Hsch V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
      java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P YA T
      Hen Hpi Hnd1 Hnd2 HJ Hf Hg Hpart Hdelta HTs HTd HTG HTS
      se x q a b ea eb Hse Hs Hx Hq Ha Hb Ea Eb).
Qed.

Print Assumptions pun6t_reduce.

(* For the col core: a ground equation of y(t)'s collage is a typeside
   equation (schema equations carry the context [(v, en)], y(t) has no
   equations of its own). *)
Lemma p6t_ycol_ts {V Ty En Sym Fk Att Obj : Type}
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (t : En)
    (ce : Spec.base_collage.col_eq V Ty En Sym Fk Att unit Empty_set Obj) :
  In ce (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage
           (@Spec.pi_repr.repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt t))) ->
  Spec.base_collage.ceq_ctx ce = [] ->
  exists te, In te (Spec.base_typeside.ts_eqs (Spec.base_schema.sch_ts S))
    /\ ce = Spec.base_collage.ts_eq_to_col te.
Proof.
  intros H Hc.
  cbn [Spec.base_collage.inst_collage Spec.base_collage.col_eqs Spec.base_collage.sch_collage
       Spec.pi_repr.repr_pres Spec.base_instance.inst_sch Spec.base_instance.inst_eqs map] in H.
  rewrite app_nil_r in H. apply in_app_or in H. destruct H as [H|H].
  - apply in_map_iff in H. destruct H as (se & <- & _). discriminate Hc.
  - apply in_map_iff in H. destruct H as (te & <- & Hte). exists te. split; [exact Hte|reflexivity].
Qed.

Print Assumptions p6t_ycol_ts.

(* The col core: a ground typeside equation lhs = rhs of y(t). Its two
   sides are lifted typeside terms, left alone by trans_x, delta_embed
   and both transforms. Either lhs = rhs (reflexivity in I, from the
   typing of lhs in the typeside) or the equation, lifted to J, is an
   equation of J's type algebra JA that Delta_M(J) keeps, so f carries it
   to a provable equation of I. *)
Lemma pun6t_core_col_proof : pun6t_core_col.
Proof.
  unfold pun6t_core_col.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P YA T
    Hen Hpi Hnd1 Hnd2 HJ Hf Hg Hpart Hdelta HTs HTd HTG HTS
    ce a b ea eb Hce Hctx Hhty Ha Hb Ea Eb.
  destruct (p6t_ycol_ts (Spec.base_mapping.map_dst M) t ce Hce Hctx) as (te & Hte & ->).
  cbn [Spec.base_collage.ts_eq_to_col Spec.base_collage.ceq_ctx] in Hctx.
  cbn [Spec.base_collage.ts_eq_to_col Spec.base_collage.ceq_lhs] in Hhty.
  cbn [Spec.base_collage.ts_eq_to_col Spec.base_collage.ceq_lhs] in Ha.
  cbn [Spec.base_collage.ts_eq_to_col Spec.base_collage.ceq_rhs] in Hb.
  assert (Hc0 : Spec.base_typeside.ts_eq_ctx te = []).
  { unfold Spec.base_collage.ts_ctx_to_col in Hctx. exact (map_eq_nil _ _ Hctx). }
  rewrite Proofs.pi_universal_nodup_s06_tacol.tcl_trans_x in Ha, Hb.
  injection Ha as <-. injection Hb as <-.
  apply Proofs.pi_universal_nodup_s06_tacol.tcl_embed in Ea.
  apply Proofs.pi_universal_nodup_s06_tacol.tcl_embed in Eb.
  subst ea eb.
  (* the two cases *)
  assert (K : Spec.base_typeside.ts_eq_lhs te = Spec.base_typeside.ts_eq_rhs te
              \/ Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                   En1_eq_dec IP
                   (Spec.base_collage.col_ts_lift (Spec.base_typeside.ts_eq_lhs te))
                   (Spec.base_collage.col_ts_lift (Spec.base_typeside.ts_eq_rhs te))).
  { pose proof HJ as (HJs & _ & _ & _ & HJA & HJD).
    assert (Hin1 : In (@Spec.base_collage.ts_eq_to_col V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj te)
                     (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage JP))).
    { unfold Spec.base_collage.inst_collage, Spec.base_collage.sch_collage.
      cbn [Spec.base_collage.col_eqs]. rewrite HJs.
      apply in_or_app. left. apply in_or_app. right. apply in_map. exact Hte. }
    destruct (Spec.base_talg.talg_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec
                SkJ_eq_dec Obj_eq_dec
                (Spec.base_collage.col_ts_lift (Spec.base_typeside.ts_eq_lhs te))
                (Spec.base_collage.col_ts_lift (Spec.base_typeside.ts_eq_rhs te))) eqn:Eq.
    - left. unfold Spec.base_talg.talg_term_eqb in Eq.
      apply Proofs.base_term.term_eqb_correct_proof in Eq.
      exact (Proofs.pi_universal_nodup_s06_tacol.tcl_inj _ _ Eq).
    - assert (HTE : Spec.base_talg.trans_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                      Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JT
                      (Spec.base_collage.ceq_lhs
                         (@Spec.base_collage.ts_eq_to_col V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj te))
                      (Spec.base_collage.ceq_rhs
                         (@Spec.base_collage.ts_eq_to_col V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj te))
                    = Spec.base_talg.ta_ok
                        [(Spec.base_collage.col_ts_lift (Spec.base_typeside.ts_eq_lhs te),
                          Spec.base_collage.col_ts_lift (Spec.base_typeside.ts_eq_rhs te))]).
      { cbn [Spec.base_collage.ts_eq_to_col Spec.base_collage.ceq_lhs
             Spec.base_collage.ceq_rhs].
        unfold Spec.base_talg.trans_eq.
        rewrite !Proofs.pi_universal_nodup_s06_tacol.tcl_trans_x.
        rewrite Eq. reflexivity. }
      assert (Hc1 : Spec.base_collage.ceq_ctx
                      (@Spec.base_collage.ts_eq_to_col V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj te) = []).
      { cbn [Spec.base_collage.ts_eq_to_col Spec.base_collage.ceq_ctx].
        unfold Spec.base_collage.ts_ctx_to_col. rewrite Hc0. reflexivity. }
      assert (Hh1 : Spec.base_saturate.has_type_type (Spec.base_collage.ceq_lhs
                      (@Spec.base_collage.ts_eq_to_col V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj te))
                    = Some true).
      { cbn [Spec.base_collage.ts_eq_to_col Spec.base_collage.ceq_lhs].
        exact (eq_trans (Proofs.pi_universal_nodup_s06_tacol.tcl_hty _) Hhty). }
      pose proof (Proofs.pi_universal_nodup_s06_tacol.tcl_talg_of_incl
                    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec _ _ _ _ _ _ _
                    Hin1 Hc1 Hh1 HJA HTE (or_introl eq_refl)) as Hin2.
      destruct (Proofs.pi_universal_nodup_s10_ty.s10t_delta_talg_eq
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                  M JT JA DJ _ _ HJD Hin2) as (x & y & Ex & Ey & Hxy).
      apply Proofs.pi_universal_nodup_s06_tacol.tcl_embed in Ex.
      apply Proofs.pi_universal_nodup_s06_tacol.tcl_embed in Ey.
      subst x y.
      destruct Hxy as [Exy|Hin3].
      + left. exact (Proofs.pi_universal_nodup_s06_tacol.tcl_inj _ _ Exy).
      + right. destruct Hf as (Hfs & _ & _ & _ & Hresp).
        assert (Hin4 : In (Spec.base_instance.Build_inst_eq
                             (Spec.base_collage.col_ts_lift (Spec.base_typeside.ts_eq_lhs te))
                             (Spec.base_collage.col_ts_lift (Spec.base_typeside.ts_eq_rhs te)))
                          (Spec.base_instance.inst_eqs (Spec.base_transform.tf_src f))).
        { rewrite Hfs. exact Hin3. }
        destruct (Hresp _ Hin4) as (l & r & [Hl Hr] & Hlr).
        cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs] in Hl, Hr.
        unfold Spec.base_transform_check.tfc_trans in Hl, Hr.
        rewrite Proofs.pi_universal_nodup_s06_tacol.tcl_tf in Hl, Hr.
        injection Hl as <-. injection Hr as <-. exact Hlr. }
  exists (Spec.base_collage.col_ts_lift (Spec.base_typeside.ts_eq_lhs te)),
         (Spec.base_collage.col_ts_lift (Spec.base_typeside.ts_eq_rhs te)).
  split.
  { split; cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs];
      unfold Spec.base_transform_check.tfc_trans;
      apply Proofs.pi_universal_nodup_s06_tacol.tcl_tf. }
  destruct K as [Elr|K]; [|exact K].
  rewrite <- Elr.
  (* reflexivity in I: lhs has a type there *)
  destruct Hpi as (_ & HwD & Hts & _ & _ & HschI & _).
  destruct HwD as [[_ Htsw] _].
  destruct (Htsw te Hte) as (_ & _ & ty & Hl & _).
  rewrite Hc0 in Hl. unfold Spec.base_typeside_check.ts_has_type in Hl.
  assert (Ety : Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec Ty_eq_dec
                  En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T
                  (Spec.base_collage.col_ts_lift (Spec.base_typeside.ts_eq_lhs te))
                = Spec.base_term_type.type_ok
                    (Spec.sort_with_check_agree.sws_sort (inl ty))).
  { unfold Spec.base_transform_check.tfc_dst_type, Spec.base_transform_shape.tsh_type.
    cbn [Spec.sort_with_check_agree.sws_sort].
    apply Proofs.base_term_type.term_type_correct_proof.
    apply (Proofs.pi_universal_nodup_s06_tacol.tcl_has_sort java_tys obj_test _
             (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)))).
    - unfold Spec.base_transform_shape.tsh_decls. cbn [Spec.base_term_type.td_sig].
      rewrite HTd, HschI, Hts. reflexivity.
    - reflexivity.
    - exact Hl. }
  pose proof (Proofs.check_sort_to_sort_of.check_sort_to_sort_with_proof
                _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec
                Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                T [] _ _ Ety) as Hsort.
  rewrite HTd in Hsort.
  exists []. split; [intros p []|].
  exact (Proofs.pi_universal_nodup_base.pun_refl_of_sort java_tys obj_test
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec En1_eq_dec IP [] _ _ Hsort).
Qed.

Print Assumptions pun6t_core_col_proof.
