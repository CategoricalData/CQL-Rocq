(* pi_universal_nodup_s05: pun_step_claim3_rows_proof.
   First the claim is reduced to pun_s05_tf_claim, the pu_tf_same part
   for given witnesses; then that part is proved. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Proofs.pi_universal_nodup_iface Spec.pi_universal_nodup Spec.pi_universal
  Spec.pi_fk_sound Spec.pi_repr Spec.pi_fk_path_comp
  Proofs.pi_universal_nodup_s05_rows Proofs.pi_universal_nodup_yon1
  Proofs.pi_fk_path_comp_wide Proofs.pi_universal_nodup_s01 Proofs.ytab_nf_compose_b
  Spec.pi_inst_complete Spec.base_decide_sound Spec.base_saturate_correct
  Proofs.pi_universal_nodup_s07 Proofs.pi_universal_nodup_s08
  Proofs.pi_universal_nodup_s09_lemmas Proofs.pi_universal_nodup_claims
  Proofs.pi_universal_nodup_wide_bridge Proofs.pi_fk_path_comp_reduce
  Proofs.pi_fk_path_comp_long Proofs.pi_fk_path_comp_want
  Proofs.pi_fk_path_comp_wide_long Proofs.pi_fk_path_comp_wide_shift
  Proofs.pi_fk_path_comp_wide_kept Proofs.pi_fk_path_comp Proofs.pi_inst Proofs.pi_repr
  Proofs.base_term_type Proofs.pi_fk_sound Proofs.delta_null_types Proofs.delta_functor
  Proofs.delta_inst_valid Proofs.pi_values_complete Proofs.ytab_nf_compose
  Proofs.pi_universal Proofs.eval_id_law Proofs.base_saturate Proofs.declare_monotone.
Set Warnings "-register-all,-notation-for-abbreviation".

(* ------------------------------------------------------------------ *)
(* Sub-problem (a): pfs_eval (schema term, variable x at row r) against *)
(* pu_eval (J term, generator g with h(g) = r), along a foreign-key path. *)
(* ------------------------------------------------------------------ *)
Section S05Bridge.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
  Variable h : Spec.pi_universal.pu_hom En2 GenJ SkJ
                 (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Variable x : V.
  Variable r : En2 * nat.

  Local Abbreviation PFS u :=
    (Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x r u).
  Local Abbreviation PUE u :=
    (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
       SkJ_eq_dec o h u).

  Lemma s05_bridge_fk (k : Fk2)
      (a : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj)
      (b : term V Ty Sym Fk2 Att2 GenJ SkJ Obj) :
    (forall r', PFS a = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r') ->
                PUE b = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r')) ->
    forall r', PFS (t_fk k a)
                 = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r') ->
               PUE (t_fk k b)
                 = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r').
  Proof.
    intros IH r' E. simpl in E |- *.
    destruct (PFS a) as [[r0|v]|w] eqn:Ea; try discriminate.
    rewrite (IH r0 eq_refl).
    destruct (Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec) r0 (Spec.pi_inst.po_fks o))
      as [l|]; [|discriminate].
    destruct (Spec.base_saturate.key_lookup Fk2_eq_dec k l) as [r1|];
      [|discriminate].
    injection E as ->. reflexivity.
  Qed.

  Lemma s05_bridge_path (g : GenJ) :
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h)
      = Some r ->
    forall (p : list Fk2) r',
      PFS (Spec.pi_repr.fk_path p (t_var x))
        = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r') ->
      PUE (Spec.pi_repr.fk_path p (t_gen g))
        = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r').
  Proof.
    intros Hg p. induction p as [|k p IH] using rev_ind; intros r' E.
    - simpl in E |- *. rewrite Hg.
      destruct (V_eq_dec x x) as [_|n]; [|exfalso; exact (n eq_refl)].
      injection E as ->. reflexivity.
    - unfold Spec.pi_repr.fk_path in E |- *. rewrite fold_left_app in E |- *.
      simpl in E |- *.
      exact (s05_bridge_fk k _ _ IH r' E).
  Qed.

  (* The foreign keys of the path term fk_path p x are p. *)
  Lemma s05_path_fks (p : list Fk2) :
    Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec x
      (Spec.pi_repr.fk_path p
         (t_var x : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj))
    = Some p.
  Proof.
    induction p as [|k p IH] using rev_ind.
    - simpl. destruct (V_eq_dec x x) as [_|n]; [reflexivity|exfalso; exact (n eq_refl)].
    - unfold Spec.pi_repr.fk_path in *. rewrite fold_left_app. simpl.
      rewrite IH. reflexivity.
  Qed.
End S05Bridge.

(* The pu_tf_same part of pun_step_claim3_rows, for given witnesses. *)
(* The shared set-up. A row x' of y(t) with representative
   fk_path p tt gives a J row x with h(x) = (e, j') and the element beta of
   Pi at (e, j'), whose assignment is alpha's pre-assignment along p. *)
Lemma s05_j_row (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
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
    (h1 h2 : Spec.pi_universal.pu_hom En2 GenJ SkJ
           (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
    (f1 f2 : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (g : GenJ) (t : En2) (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
    (j : nat) (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
    (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (x' : nat) (e : En2) (p : list Fk2) :
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h) = Some (t, j) ->
    Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
    Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
    In (x', (e, Spec.pi_repr.fk_path p (t_gen tt)))
       (Spec.base_saturate.sat_rows (Spec.pi_inst.pp_ytab P)) ->
    Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t p
      = Some e ->
    exists x rx j' beta P',
      In (x, (e, rx)) (Spec.base_saturate.sat_rows JT)
      /\ Spec.base_saturate.sat_repr JT x = Some rx
      /\ Spec.pi_universal.pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
           SkJ_eq_dec o h JT x = Spec.pi_universal.pu_ok (e, j')
      /\ Spec.pi_universal.pu_row En2_eq_dec o (e, j') = Some beta
      /\ Spec.pi_universal.pu_part En2_eq_dec o e = Some P'
      /\ Spec.pi_fk_path_comp.pfc_pre_assign En1_eq_dec Fk2_eq_dec P P' p alpha
           = Some (Spec.pi_inst.pe_assign beta).
Proof.
  intros Hen Hset Hns Hnd HJ Hv Hg Hk HP Hrow HYr Hpe.
  destruct (Proofs.pi_universal_nodup_yon1.pun_yon_row_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
              Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size
              M IP o dJ fuelJ JP JT JA DJ (t_gen g) t P x' e _ Hset HJ
              ltac:(constructor; exact Hg) HP HYr)
    as (u' & x & rx & Hgr & _ & Hrx & Hrep & Heq).
  rewrite (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (t_gen g) p (t_gen tt)
             (t_gen g) eq_refl) in Hgr.
  injection Hgr as <-.
  assert (Hfks : Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec fk_var
                   (Spec.pi_repr.fk_path p
                      (t_var fk_var : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj))
                 = Some p) by apply s05_path_fks.
  assert (Hpe' : Spec.pi_fk_path_comp.pfc_path_end En2_eq_dec Fk2_eq_dec
                   (Spec.base_mapping.map_dst M) t p = Some e).
  { rewrite Proofs.ytab_nf_compose_b.yb_pend. exact Hpe. }
  destruct (Proofs.pi_fk_path_comp_wide.pi_fk_path_comp_wide_proof V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o t j alpha
              fk_var _ p e Hset Hns Hrow Hfks Hpe')
    as (j' & beta & P0 & P' & a & want & Hev & Hb & HP0 & HP' & Hpa & Ha & _).
  rewrite HP in HP0. injection HP0 as <-.
  assert (Hue : Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
                  SkJ_eq_dec o h (Spec.pi_repr.fk_path p (t_gen g))
                = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (e, j'))).
  { eapply s05_bridge_path; [exact Hk | exact Hev]. }
  destruct (Proofs.pi_universal_nodup_s01.pun_eval_sound_wide_step V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec
              Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY
              fuel size M IP o dJ fuelJ JP JT JA DJ h _ _ Hen Hset Hns Hnd HJ Hv Heq)
    as (va & vb & Hva & Hvb & Hab).
  rewrite Hue in Hva. injection Hva as <-.
  destruct vb as [rb|ub]; cbn in Hab; [|destruct Hab]. subst rb.
  exists x, rx, j', beta, P'.
  split; [exact Hrx|]. split; [exact Hrep|]. split.
  { unfold Spec.pi_universal.pu_eval_row. rewrite Hrep, Hvb. reflexivity. }
  split; [exact Hb|]. split; [exact HP'|]. rewrite Ha. exact Hpa.
Qed.

Definition pun_s05_tf_claim : Prop :=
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
      (h1 h2 : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (f1 f2 : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (g : GenJ) (t : En2),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h1 -> (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h2 ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h1 = Spec.pi_universal.pu_ok f1 ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h2 = Spec.pi_universal.pu_ok f2 ->
    (Spec.pi_universal_nodup.pun_flat_same_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ)) f1 f2 ->
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
    forall j1 j2 P a1 a2,
      Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h1)
        = Some (t, j1)
      -> Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h2)
        = Some (t, j2)
      -> Spec.pi_universal.pu_part En2_eq_dec o t = Some P
      -> nth_error (Spec.pi_inst.pp_elems P) j1 = Some a1
      -> nth_error (Spec.pi_inst.pp_elems P) j2 = Some a2
      -> Spec.pi_universal.pu_tf_same (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP)
           (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))
           (Spec.pi_inst.pe_tf a1) (Spec.pi_inst.pe_tf a2).

Lemma pun_s05_reduce :
  pun_s05_tf_claim -> Proofs.pi_universal_nodup_iface.pun_step_claim3_rows.
Proof.
  intros Htf. unfold Proofs.pi_universal_nodup_iface.pun_step_claim3_rows.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ
    JP JT JA DJ h1 h2 f1 f2 g t Hen Hpi Hns Hnd HJ Hv1 Hv2 Hf1 Hf2 Hsame Hg.
  destruct (proj1 Hv1 g t Hg) as (j1 & a1 & Hk1 & Hr1).
  destruct (proj1 Hv2 g t Hg) as (j2 & a2 & Hk2 & Hr2).
  unfold Spec.pi_universal.pu_row in Hr1, Hr2. simpl in Hr1, Hr2.
  destruct (Spec.pi_universal.pu_part En2_eq_dec o t) as [P|] eqn:HP;
    [|discriminate].
  exists j1, j2, P, a1, a2.
  split; [exact Hk1|]. split; [exact Hk2|]. split; [reflexivity|].
  split; [exact Hr1|]. split; [exact Hr2|].
  exact (Htf V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ
    JP JT JA DJ h1 h2 f1 f2 g t Hen Hpi Hns Hnd HJ Hv1 Hv2 Hf1 Hf2 Hsame Hg
    j1 j2 P a1 a2 Hk1 Hk2 HP Hr1 Hr2).
Qed.

(* ------------------------------------------------------------------ *)
(* The claim itself. Fixed setting as section variables.               *)
(* ------------------------------------------------------------------ *)
Lemma s05_shift_gen {V Ty Sym Fk2 Att2 Obj : Type} (ks : list Fk2) :
  Spec.pi_fk_path_comp.pfc_shift ks
    (@t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt)
  = Spec.pi_repr.fk_path ks (t_gen tt).
Proof.
  induction ks as [|k ks IH]; [reflexivity|].
  unfold Spec.pi_fk_path_comp.pfc_shift in *. cbn [fold_right]. rewrite IH.
  rewrite Proofs.pi_universal_nodup_s07.pun_s07_shift_path. reflexivity.
Qed.

Section S05Main.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable cls_enum : Cls -> option (list Obj).
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
  Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}.
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable fk_var : V.
  Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Variables fuel size : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
  Variable dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
  Variable fuelJ : nat.
  Variable JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
  Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
  Variable JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj.
  Variable DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj.
  Hypothesis Hen : Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum.
  Hypothesis Hset : Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o.
  Hypothesis Hns : List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)).
  Hypothesis Hnd : List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)).
  Hypothesis HJ : Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ.

  Local Abbreviation HOM := (Spec.pi_universal.pu_hom En2 GenJ SkJ
                               (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)).
  Local Abbreviation PART := (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ELEM := (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).
  Local Abbreviation PARTOF t := (Spec.pi_universal.pu_part En2_eq_dec o t).
  Local Abbreviation YT P := (Spec.pi_inst.pp_ytab P).
  Local Abbreviation DPRES P := (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)).
  Local Abbreviation EVR h x := (Spec.pi_universal.pu_eval_row En2_eq_dec Fk2_eq_dec
      Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h JT x).
  Local Abbreviation PFS r u := (Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec o fk_var r u).
  Local Abbreviation UT p := (Spec.pi_repr.fk_path p
      (t_var fk_var : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj)).
  Local Abbreviation EQJ := (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []).
  Local Abbreviation HV := (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP).
  Local Abbreviation PIC := (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP).
  Local Abbreviation FLAT h := (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ) h).
  Local Abbreviation REL P P' ks alpha := (Proofs.pi_fk_path_comp_reduce.pfc_rel V Ty Sym
      En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj En1_eq_dec Fk2_eq_dec P P' ks alpha).
  Local Abbreviation PARTF := (Proofs.pi_fk_path_comp_reduce.pfc_part_facts V Ty Sym En1 Fk1
      Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o).
  Local Abbreviation ROWS := (Proofs.pi_inst.pi_rows_gens_are_rows_proof V Ty Sym En1 Fk1
      Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP).

  (* A row x' of y(t) with representative fk_path p tt is the normal form
     of that term in y(t)'s tables. *)
  Lemma s05_ytab_nf t (P : PART) x' e p :
    PARTOF t = Some P ->
    In (x', (e, Spec.pi_repr.fk_path p (t_gen tt))) (Spec.base_saturate.sat_rows (YT P)) ->
    Spec.base_talg.talg_nf Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec (YT P)
      (Spec.pi_repr.fk_path p (t_gen tt)) = Some x'.
  Proof.
    intros HP Hrow.
    pose proof Hset as (_ & _ & _ & _ & _ & _ & _ & _ & HdY & Hpi).
    destruct (PARTF t P Hpi HP) as (_ & _ & Hrt & _).
    assert (Hans : forall Z q, dY fuel Z = Spec.base_decide.built_ok q ->
      Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
        Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec
        (Spec.base_saturate_correct.col_theory Z) q).
    { intros Z q Hq.
      pose proof (HdY fuel Z q [] Hq (fun p (Hp : In p []) => False_ind _ Hp)) as H.
      rewrite Proofs.declare_monotone.declare_monotone_nil_proof in H. exact H. }
    pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                  En2_eq_dec dY fuel _ t _ Hrt (fun Z q _ Hq => Hans Z q Hq)) as SP.
    destruct SP as (HN & _).
    assert (Hrep : Spec.base_saturate.sat_repr (YT P) x'
                   = Some (Spec.pi_repr.fk_path p (t_gen tt))).
    { unfold Spec.base_saturate.sat_repr.
      rewrite (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ HN Hrow). reflexivity. }
    destruct (Proofs.ytab_nf_compose.ytab_nf_repr_proof _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _ Hrt
                (Proofs.pi_universal_nodup_s08.s08_in_sat_en En2_eq_dec _ _ _ _ Hrow))
      as (u & Hu & Hnf).
    rewrite Hrep in Hu. injection Hu as <-. exact Hnf.
  Qed.

  (* The J row x of the path p from g: h sends it to the row (e, j') that
     the path p from h(g) = (t, j) reaches, with the relation of pfc_reach_rel. *)
  Lemma s05_core (h : HOM) g t j (alpha : ELEM) (P : PART) x rx e p :
    HV h ->
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h) = Some (t, j) ->
    PARTOF t = Some P -> nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
    Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t p
      = Some e ->
    Spec.base_saturate.sat_repr JT x = Some rx ->
    EQJ (Spec.pi_repr.fk_path p (t_gen g)) rx ->
    exists j' (P' : PART) (beta : ELEM),
      PFS (t, j) (UT p) = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (e, j'))
      /\ PARTOF e = Some P'
      /\ nth_error (Spec.pi_inst.pp_elems P') j' = Some beta
      /\ Forall2 (REL P P' p alpha) (Spec.base_instance.inst_gens (DPRES P'))
           (Spec.pi_inst.pe_assign beta)
      /\ EVR h x = Spec.pi_universal.pu_ok (e, j').
  Proof.
    intros Hv Hk HP Ha Hpe Hrep Heq.
    pose proof Hset as (_ & _ & _ & _ & _ & _ & _ & _ & HdY & Hpi).
    assert (Hfks : Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec fk_var (UT p) = Some p)
      by apply s05_path_fks.
    assert (Hpe' : Spec.pi_fk_path_comp.pfc_path_end En2_eq_dec Fk2_eq_dec
                     (Spec.base_mapping.map_dst M) t p = Some e).
    { rewrite Proofs.ytab_nf_compose_b.yb_pend. exact Hpe. }
    destruct (Proofs.pi_fk_path_comp_reduce.pfc_reach_rel V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o fk_var
                (UT p) Hpi HdY Hns p t j P alpha e HP Ha Hfks Hpe')
      as (j' & P' & beta & Hev & HP' & Hb & HF).
    assert (Hue : Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
                    SkJ_eq_dec o h (Spec.pi_repr.fk_path p (t_gen g))
                  = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (e, j'))).
    { eapply s05_bridge_path; [exact Hk | exact Hev]. }
    destruct (Proofs.pi_universal_nodup_s01.pun_eval_sound_wide_step V Ty Sym En1 Fk1 Att1
                En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec
                Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY
                fuel size M IP o dJ fuelJ JP JT JA DJ h _ _ Hen Hset Hns Hnd HJ Hv Heq)
      as (va & vb & Hva & Hvb & Hab).
    rewrite Hue in Hva. injection Hva as <-.
    destruct vb as [rb|ub]; cbn in Hab; [|destruct Hab]. subst rb.
    exists j', P', beta.
    split; [exact Hev|]. split; [exact HP'|]. split; [exact Hb|]. split; [exact HF|].
    unfold Spec.pi_universal.pu_eval_row. rewrite Hrep, Hvb. reflexivity.
  Qed.

  Lemma s05_IT : exists IT, Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                    Gen_eq_dec dI fuel IP = Spec.base_saturate.run_ok IT.
  Proof.
    pose proof Hset as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hpi).
    unfold Spec.pi_inst.pi_inst in Hpi.
    destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                Gen_eq_dec dI fuel IP) as [IT|w] eqn:Hs;
      [exists IT; reflexivity | discriminate Hpi].
  Qed.

  (* One h, one generator (en, x') of D(P). *)
  Lemma s05_gen_one (h : HOM) g t j (alpha : ELEM) (P : PART) en x' e p x rx :
    HV h ->
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h) = Some (t, j) ->
    PARTOF t = Some P -> nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
    In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    Spec.base_mapping.map_en_img En1_eq_dec M en = Some e ->
    In ((en, x'), en) (Spec.base_instance.inst_gens (DPRES P)) ->
    In (x', (e, Spec.pi_repr.fk_path p (t_gen tt))) (Spec.base_saturate.sat_rows (YT P)) ->
    Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t p
      = Some e ->
    Spec.base_saturate.sat_repr JT x = Some rx ->
    EQJ (Spec.pi_repr.fk_path p (t_gen g)) rx ->
    exists u,
      Spec.base_transform.tf_gen_img (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pe_tf alpha) (en, x') = Some u
      /\ Spec.pi_universal.pu_flat_gen En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           GenJ_eq_dec SkJ_eq_dec o h JT (en, x) = Spec.pi_universal.pu_ok u.
  Proof.
    intros Hv Hk HP Ha Hsrc Hme Hgin Hrow Hpe Hrep Heq.
    pose proof Hset as (_ & _ & _ & _ & _ & _ & _ & _ & HdY & Hpi).
    destruct (s05_core h g t j alpha P x rx e p Hv Hk HP Ha Hpe Hrep Heq)
      as (j' & P' & beta & Hev & HP' & Hb & HF & Her).
    destruct (PARTF e P' Hpi HP') as (_ & HP'in & Hrt' & YA' & HD').
    destruct (PARTF t P Hpi HP) as (_ & HPin & _ & _).
    destruct (Proofs.pi_universal_nodup_s08.repr_first En2_eq_dec Fk2_eq_dec
                Spec.pi_inst.pi_unit_eq_dec (Spec.base_mapping.map_dst M) tt e dY fuel
                (YT P') Hrt') as (Hg0 & Hr0 & Hin0).
    assert (Hgin' : In ((en, 0), en) (Spec.base_instance.inst_gens (DPRES P'))).
    { destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD') as [HgY _].
      rewrite HgY.
      apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
                      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD')).
      split; [exact Hsrc|]. exists e, 0. split; [exact Hme|].
      split; [exact (Proofs.pi_universal_nodup_s08.s08_in_sat_en En2_eq_dec _ _ _ _ Hin0)
             |reflexivity]. }
    destruct s05_IT as [IT HIT].
    destruct (ROWS IT o P' beta (en, 0) en HIT Hpi HP'in (nth_error_In _ _ Hb) Hgin')
      as (ib & ub & Kb & _ & Rb & Gb).
    destruct (Proofs.pi_fk_path_comp_long.pfl_forall2_key _ (REL P P' p alpha)
                (fun gp ri H => proj1 H) _ _ (en, 0) ib HF Kb)
      as (gp & _ & Egp & _ & x1 & Hx1 & Ka').
    rewrite Egp in Hx1, Ka'. cbn [fst snd] in Hx1, Ka'.
    assert (Ex1 : x1 = x').
    { unfold Spec.pi_fk_path_comp.pfc_path_row in Hx1. rewrite Hr0 in Hx1.
      rewrite s05_shift_gen in Hx1. rewrite (s05_ytab_nf t P x' e p HP Hrow) in Hx1.
      injection Hx1 as ->. reflexivity. }
    subst x1.
    destruct (ROWS IT o P alpha (en, x') en HIT Hpi HPin (nth_error_In _ _ Ha) Hgin)
      as (ia & ua & Ka & _ & Ra & Ga).
    rewrite Ka in Ka'. injection Ka' as <-. rewrite Rb in Ra. injection Ra as <-.
    exists ub. split.
    - unfold Spec.base_transform.tf_gen_img in Ga |- *.
      rewrite (Proofs.pi_universal_nodup_s07.pun_s07_assoc_dec _
                 (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)).
      exact Ga.
    - unfold Spec.pi_universal.pu_flat_gen. cbn [fst snd]. rewrite Her.
      cbn [Spec.pi_universal.pu_bind fst snd]. rewrite HP', Hb, Hg0.
      unfold Spec.base_transform.tf_gen_img in Gb |- *.
      rewrite (Proofs.pi_universal_nodup_s07.pun_s07_assoc_dec _
                 (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)).
      rewrite Gb. reflexivity.
  Qed.

  (* One h, one labelled null x'.att of D(P). *)
  Lemma s05_sk_one (h : HOM) g t j (alpha : ELEM) (P : PART) x' e att ty p x rx :
    HV h ->
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h) = Some (t, j) ->
    PARTOF t = Some P -> nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
    In (att, ty) (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec
                    (Spec.base_mapping.map_dst M) e) ->
    In (x', (e, Spec.pi_repr.fk_path p (t_gen tt))) (Spec.base_saturate.sat_rows (YT P)) ->
    Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t p
      = Some e ->
    Spec.base_saturate.sat_repr JT x = Some rx ->
    EQJ (Spec.pi_repr.fk_path p (t_gen g)) rx ->
    exists v w,
      Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
        (Spec.pi_inst.pe_tf alpha) (inr (x', att)) = Some v
      /\ Spec.pi_universal.pu_flat_sk En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
           SkJ_eq_dec o h JT (inr (x, att)) = Spec.pi_universal.pu_ok w
      /\ PIC w v.
  Proof.
    intros Hv Hk HP Ha Hatt Hrow Hpe Hrep Heq.
    pose proof Hset as (Hs1 & Hs2 & Hts & Hmw & Hre & Hsch & Hiw & HdI & HdY & Hpi).
    destruct (s05_core h g t j alpha P x rx e p Hv Hk HP Ha Hpe Hrep Heq)
      as (j' & P' & beta & Hev & HP' & Hb & HF & Her).
    assert (Hrow' : Spec.pi_universal.pu_row En2_eq_dec o (e, j') = Some beta).
    { unfold Spec.pi_universal.pu_row. cbn [fst snd]. rewrite HP'. exact Hb. }
    destruct (Proofs.pi_fk_sound.pfs_row_entries V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
                Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o e j' beta Hpi Hnd Hrow')
      as (P'' & fs & vs & HP'' & Hen' & Hnth' & _ & _ & Hvs & Hmap).
    pose proof HP' as HPart'. unfold Spec.pi_universal.pu_part in HPart'.
    assert (EP : P'' = P').
    { assert (Hnd' : NoDup (map Spec.pi_inst.pp_en (Spec.pi_inst.po_parts o))).
      { rewrite (Proofs.pi_inst.pi_parts_are_entities_proof _ _ _ _ _ _ _ _ _ _ _ _ _
                   java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                   Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                   Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o Hpi).
        exact Hnd. }
      pose proof HPart' as HK.
      rewrite (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_kl_nodup En2_eq_dec _ e P'')
        in HK.
      - injection HK as E. exact E.
      - rewrite map_map. exact Hnd'.
      - apply in_map_iff. exists P''. rewrite Hen'. split; [reflexivity|exact HP'']. }
    subst P''.
    destruct (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_att_lookup V Ty Sym En1 Fk1
                Att1 En2 Fk2 Att2 Gen Sk Obj Cls Fk2_eq_dec Att2_eq_dec P' j' beta _ vs att ty
                Hmap Hatt) as (xg & w & Hxg & Hw & Hkl).
    destruct (PARTF e P' Hpi HP') as (_ & HP'in & Hrt' & _).
    assert (Hpl : In (inr (xg, att)) (map fst (Spec.pi_inst.pp_plan P'))).
    { rewrite <- (Proofs.pi_fk_path_comp_want.pfw_alpha_keys V Ty Sym En1 Fk1 Att1 En2 Fk2
                   Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                   En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                   Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P' beta Hpi HP'in
                   (nth_error_In _ _ Hb)).
      pose proof Hw as Hw0. unfold Spec.base_transform.tf_sk_img in Hw0.
      rewrite <- (Proofs.eval_id_law.key_lookup_assoc (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)) in Hw0.
      apply Proofs.base_saturate.key_lookup_in in Hw0.
      exact (in_map fst _ _ Hw0). }
    pose proof (Proofs.pi_fk_path_comp_wide_long.pflw_fixed_step_proof V Ty Sym En1 Fk1 Att1
      En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dI dY fuel size M IP o fk_var
      (Proofs.pi_fk_path_comp.pfc_faithful_all V Ty Sym En1 Fk1 Att1 En2 Fk2
         Att2 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
         Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M)
      (Proofs.pi_fk_path_comp_wide_shift.pflw_shift_all_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
         Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
         En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
         Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o)
      (Proofs.pi_fk_path_comp_wide_kept.pflw_kept_all_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
         Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
         En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
         Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o)
      Hset) as Hfix.
    assert (Hfks : Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec fk_var (UT p) = Some p)
      by apply s05_path_fks.
    assert (Hpe' : Spec.pi_fk_path_comp.pfc_path_end En2_eq_dec Fk2_eq_dec
                     (Spec.base_mapping.map_dst M) t p = Some e).
    { rewrite Proofs.ytab_nf_compose_b.yb_pend. exact Hpe. }
    pose proof (Proofs.pi_fk_path_comp_wide_long.pflw_agree_path V Ty Sym En1 Fk1 Att1
      En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dI dY fuel size M IP o Hpi HdI HdY Hsch Hns Hfix fk_var
      (UT p) p t j P alpha e j' P' beta
      HP Ha Hfks Hpe' Hev HP' Hb) as HA.
    destruct (HA xg att Hpl) as (x0 & w' & v & Hx0 & Hw' & Hvv & HW).
    rewrite Hw in Hw'. injection Hw' as <-.
    assert (Ex0 : x0 = x').
    { unfold Spec.pi_fk_path_comp.pfc_path_row in Hx0.
      rewrite (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_gen_repr En2_eq_dec Fk2_eq_dec
                 dY fuel _ e _ xg Hrt' Hxg) in Hx0.
      rewrite s05_shift_gen in Hx0. rewrite (s05_ytab_nf t P x' e p HP Hrow) in Hx0.
      injection Hx0 as ->. reflexivity. }
    subst x0.
    exists v, w. split; [exact Hvv|]. split.
    - unfold Spec.pi_universal.pu_flat_sk. rewrite Her.
      cbn [Spec.pi_universal.pu_bind]. rewrite Hvs, Hkl. reflexivity.
    - exact (Proofs.pi_universal_nodup_wide_bridge.pwb_lit_pic java_tys obj_test V_eq_dec
               Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
               Obj_eq_dec IP w v HW).
  Qed.

  (* The J side: a row x of J at e is a generator (en, x) of Delta_M(J). *)
  Lemma s05_dj_gen en e x :
    In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    Spec.base_mapping.map_en_img En1_eq_dec M en = Some e ->
    In x (Spec.base_saturate.sat_en En2_eq_dec JT e) ->
    Spec.base_term_type.maps_to
      (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DJ)) (en, x) en.
  Proof.
    intros Hsrc Hme Hx.
    pose proof HJ as (_ & _ & _ & _ & _ & HD).
    destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD) as [HgY _].
    pose proof (fun r0 e0 => Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r0 e0 HD) as HRY.
    rewrite HgY.
    assert (Hka : Spec.base_term_type.keys_agree (Spec.delta_inst.dlo_rows DJ)).
    { intros k v1 v2 H1 H2.
      apply (proj1 (HRY k v1)) in H1. apply (proj1 (HRY k v2)) in H2.
      destruct H1 as (_ & _ & x1 & _ & _ & E1). destruct H2 as (_ & _ & x2 & _ & _ & E2).
      rewrite E1 in E2. injection E2 as E2 _. exact E2. }
    apply (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _
                    (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) _ _ _ Hka)).
    apply (proj2 (HRY (en, x) en)). split; [exact Hsrc|].
    exists e, x. split; [exact Hme|]. split; [exact Hx|reflexivity].
  Qed.

  (* The gen clause of pu_tf_same. *)
  Lemma s05_gen_clause (h1 h2 : HOM) f1 f2 g t j1 j2 (P : PART) (a1 a2 : ELEM) :
    HV h1 -> HV h2 -> FLAT h1 = Spec.pi_universal.pu_ok f1 ->
    FLAT h2 = Spec.pi_universal.pu_ok f2 ->
    Spec.pi_universal_nodup.pun_flat_same_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec
      Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ) f1 f2 ->
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h1) = Some (t, j1) ->
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h2) = Some (t, j2) ->
    PARTOF t = Some P ->
    nth_error (Spec.pi_inst.pp_elems P) j1 = Some a1 ->
    nth_error (Spec.pi_inst.pp_elems P) j2 = Some a2 ->
    forall r en,
      Spec.base_term_type.maps_to (Spec.base_instance.inst_gens (DPRES P)) r en ->
      exists u1 u2,
        Spec.base_transform.tf_gen_img (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
          (Spec.pi_inst.pe_tf a1) r = Some u1
        /\ Spec.base_transform.tf_gen_img (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
             (Spec.pi_inst.pe_tf a2) r = Some u2
        /\ PIC u1 u2.
  Proof.
    intros Hv1 Hv2 Hf1 Hf2 Hsame Hg Hk1 Hk2 HP Ha1 Ha2 r en Hr.
    pose proof Hset as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hpi).
    pose proof Hr as Hrin. apply Proofs.base_term_type.maps_to_in in Hrin.
    destruct (Proofs.pi_universal_nodup_s05_rows.s05_dp_gen V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P r en Hpi HP Hr)
      as (e & x' & p & -> & Hsrc & Hme & _ & Hrow & Hpe).
    destruct (Proofs.pi_universal_nodup_yon1.pun_yon_row_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size
                M IP o dJ fuelJ JP JT JA DJ (t_gen g) t P x' e _ Hset HJ
                ltac:(constructor; exact Hg) HP Hrow)
      as (u' & x & rx & Hgr & _ & Hrx & Hrep & Heq).
    rewrite (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (t_gen g) p (t_gen tt)
               (t_gen g) eq_refl) in Hgr.
    injection Hgr as <-.
    destruct (s05_gen_one h1 g t j1 a1 P en x' e p x rx Hv1 Hk1 HP Ha1 Hsrc Hme Hrin Hrow
                Hpe Hrep Heq) as (v1 & G1 & F1).
    destruct (s05_gen_one h2 g t j2 a2 P en x' e p x rx Hv2 Hk2 HP Ha2 Hsrc Hme Hrin Hrow
                Hpe Hrep Heq) as (v2 & G2 & F2).
    pose proof (s05_dj_gen en e x Hsrc Hme
                  (Proofs.pi_universal_nodup_s08.s08_in_sat_en En2_eq_dec _ _ _ _ Hrx)) as HmJ.
    unfold Spec.pi_universal_nodup.pun_flat_same_tf, Spec.pi_universal.pu_tf_same in Hsame.
    destruct Hsame as [Hsg _].
    destruct (Hsg (en, x) en HmJ) as (w1 & w2 & W1 & W2 & Hw).
    destruct (Proofs.pi_universal.pu_flat_gen_img En1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h1 f1 (en, x) en Hf1 HmJ)
      as (y1 & Y1 & Z1).
    destruct (Proofs.pi_universal.pu_flat_gen_img En1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h2 f2 (en, x) en Hf2 HmJ)
      as (y2 & Y2 & Z2).
    exists v1, v2. split; [exact G1|]. split; [exact G2|].
    replace v1 with w1 by congruence. replace v2 with w2 by congruence. exact Hw.
  Qed.

  (* The sk clause of pu_tf_same. *)
  Lemma s05_sk_clause (h1 h2 : HOM) f1 f2 g t j1 j2 (P : PART) (a1 a2 : ELEM) :
    HV h1 -> HV h2 -> FLAT h1 = Spec.pi_universal.pu_ok f1 ->
    FLAT h2 = Spec.pi_universal.pu_ok f2 ->
    Spec.pi_universal_nodup.pun_flat_same_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec
      Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ) f1 f2 ->
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h1) = Some (t, j1) ->
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h2) = Some (t, j2) ->
    PARTOF t = Some P ->
    nth_error (Spec.pi_inst.pp_elems P) j1 = Some a1 ->
    nth_error (Spec.pi_inst.pp_elems P) j2 = Some a2 ->
    forall s ty,
      Spec.base_term_type.maps_to (Spec.base_instance.inst_sks (DPRES P)) s ty ->
      exists u1 u2,
        Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
          (Spec.pi_inst.pe_tf a1) s = Some u1
        /\ Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
             (Spec.pi_inst.pe_tf a2) s = Some u2
        /\ PIC u1 u2.
  Proof.
    intros Hv1 Hv2 Hf1 Hf2 Hsame Hg Hk1 Hk2 HP Ha1 Ha2 s ty Hs.
    pose proof Hset as (_ & _ & _ & _ & _ & _ & _ & _ & HdY & Hpi).
    destruct (PARTF t P Hpi HP) as (_ & HPin & Hrt & _).
    destruct (Proofs.pi_universal_nodup_s05_rows.s05_part_talg V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P Hpi HPin)
      as (C & YA & Hta & Hdl).
    destruct (Proofs.delta_null_types.delta_null_types_gen_proof V Ty Sym En1 Fk1 Att1
                En2 Fk2 Att2 unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
                Obj_eq_dec M _ _ _ YA _ Hta Hdl) as (_ & _ & _ & H4 & _).
    pose proof Hs as Hin. apply Proofs.base_term_type.maps_to_in in Hin.
    destruct (H4 _ _ Hin) as [(s0 & _ & _)|(e & x' & att & -> & He & Hx' & Hatt)];
      [destruct s0|].
    destruct (Proofs.pi_values_complete.pvc_en_rows V Ty Sym En2 Fk2 Att2 unit Empty_set Obj
                En2_eq_dec _ x' e Hx') as (rx' & Hrx').
    destruct (Proofs.pi_repr.repr_rows_are_paths_proof _ _ _ _ _ _ _ _ _
                En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
                (Spec.base_mapping.map_dst M) tt t _ x' e rx' Hrt Hrx') as (p & -> & Hpe).
    destruct (Proofs.pi_universal_nodup_yon1.pun_yon_row_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size
                M IP o dJ fuelJ JP JT JA DJ (t_gen g) t P x' e _ Hset HJ
                ltac:(constructor; exact Hg) HP Hrx')
      as (u' & x & rx & Hgr & _ & Hrx & Hrep & Heq).
    rewrite (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (t_gen g) p (t_gen tt)
               (t_gen g) eq_refl) in Hgr.
    injection Hgr as <-.
    destruct (s05_sk_one h1 g t j1 a1 P x' e att ty p x rx Hv1 Hk1 HP Ha1 Hatt Hrx' Hpe
                Hrep Heq) as (v1 & w1 & V1 & F1 & P1).
    destruct (s05_sk_one h2 g t j2 a2 P x' e att ty p x rx Hv2 Hk2 HP Ha2 Hatt Hrx' Hpe
                Hrep Heq) as (v2 & w2 & V2 & F2 & P2).
    pose proof HJ as (_ & _ & _ & _ & HtaJ & HdlJ).
    destruct (Proofs.delta_null_types.delta_null_types_gen_proof V Ty Sym En1 Fk1 Att1
                En2 Fk2 Att2 GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
                SkJ_eq_dec Obj_eq_dec M _ _ JT JA DJ HtaJ HdlJ) as (_ & H2J & _).
    destruct (H2J e x att ty He
                (Proofs.pi_universal_nodup_s08.s08_in_sat_en En2_eq_dec _ _ _ _ Hrx) Hatt)
      as (HmJ & _).
    unfold Spec.pi_universal_nodup.pun_flat_same_tf, Spec.pi_universal.pu_tf_same in Hsame.
    destruct Hsame as [_ Hss].
    destruct (Hss (inr (x, att)) ty HmJ) as (z1 & z2 & Z1 & Z2 & Hz).
    destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h1 f1 (inr (x, att)) ty Hf1 HmJ)
      as (y1 & Y1 & T1).
    destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h2 f2 (inr (x, att)) ty Hf2 HmJ)
      as (y2 & Y2 & T2).
    assert (E1 : z1 = w1) by congruence.
    assert (E2 : z2 = w2) by congruence.
    subst z1 z2.
    exists v1, v2. split; [exact V1|]. split; [exact V2|].
    apply (Proofs.pi_universal_nodup_claims.pun_pic_trans V Ty Sym En1 Fk1 Att1 Gen Sk Obj Cls
             java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             Gen_eq_dec Sk_eq_dec Obj_eq_dec IP v1 w1 v2).
    - exact (Proofs.pi_universal_nodup_claims.pun_pic_symm V Ty Sym En1 Fk1 Att1 Gen Sk Obj
               Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP w1 v1 P1).
    - exact (Proofs.pi_universal_nodup_claims.pun_pic_trans V Ty Sym En1 Fk1 Att1 Gen Sk Obj
               Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP w1 w2 v2 Hz P2).
  Qed.

  Lemma s05_tf_same (h1 h2 : HOM) f1 f2 g t j1 j2 (P : PART) (a1 a2 : ELEM) :
    HV h1 -> HV h2 -> FLAT h1 = Spec.pi_universal.pu_ok f1 ->
    FLAT h2 = Spec.pi_universal.pu_ok f2 ->
    Spec.pi_universal_nodup.pun_flat_same_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec
      Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ) f1 f2 ->
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h1) = Some (t, j1) ->
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h2) = Some (t, j2) ->
    PARTOF t = Some P ->
    nth_error (Spec.pi_inst.pp_elems P) j1 = Some a1 ->
    nth_error (Spec.pi_inst.pp_elems P) j2 = Some a2 ->
    Spec.pi_universal.pu_tf_same (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) PIC (DPRES P)
      (Spec.pi_inst.pe_tf a1) (Spec.pi_inst.pe_tf a2).
  Proof using All.
    intros Hv1 Hv2 Hf1 Hf2 Hsame Hg Hk1 Hk2 HP Ha1 Ha2. split.
    - exact (s05_gen_clause h1 h2 f1 f2 g t j1 j2 P a1 a2 Hv1 Hv2 Hf1 Hf2 Hsame Hg Hk1 Hk2
               HP Ha1 Ha2).
    - exact (s05_sk_clause h1 h2 f1 f2 g t j1 j2 P a1 a2 Hv1 Hv2 Hf1 Hf2 Hsame Hg Hk1 Hk2
               HP Ha1 Ha2).
  Qed.
End S05Main.

Lemma pun_s05_tf_claim_proof : pun_s05_tf_claim.
Proof.
  unfold pun_s05_tf_claim.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ
    JP JT JA DJ h1 h2 f1 f2 g t Hen Hpi Hns Hnd HJ Hv1 Hv2 Hf1 Hf2 Hsame Hg
    j1 j2 P a1 a2 Hk1 Hk2 HP Ha1 Ha2.
  exact (s05_tf_same V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ
    JP JT JA DJ Hen Hpi Hns Hnd HJ h1 h2 f1 f2 g t j1 j2 P a1 a2
    Hv1 Hv2 Hf1 Hf2 Hsame Hg Hk1 Hk2 HP Ha1 Ha2).
Qed.

Lemma pun_step_claim3_rows_proof :
  Proofs.pi_universal_nodup_iface.pun_step_claim3_rows.
Proof. exact (pun_s05_reduce pun_s05_tf_claim_proof). Qed.

Print Assumptions pun_step_claim3_rows_proof.

Print Assumptions pun_s05_reduce.
Print Assumptions s05_bridge_path.
Print Assumptions s05_path_fks.
Print Assumptions s05_j_row.
