(* Proofs for piece talg-nf-sorts. Statements: Spec/talg_nf_sorts.v
  : talg_nf_sorts_trans_x_proof and talg_nf_sorts_repr_proof.
   (b) is the round trip of saturation (Proofs.base_saturate_roundtrip).
   (a) goes by induction on the term u, through has_sort (the sort check
   against I's declarations gives has_sort; has_sort of the translation
   against A's declarations gives the sort check back). What it reads of
   saturation: saturate_gens_have_rows and saturate_fk_total (rows of the
   entity a term lands in); of A: talg_of_null_gens, talg_of_att_gens and
   talg_of_gens_exact (first entry of a generator in talg_sks A). *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_collage Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.base_term_type.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.base_saturate Proofs.base_saturate_roundtrip Proofs.base_talg
  Proofs.talg_gens_exact.
From CqlCoq Require Spec.talg_nf_sorts Spec.pi_types Spec.talg_gens_exact
  Spec.base_instance_check.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

(* ------------------------------------------------------------------ *)
(* Generic helpers on first entries.                                    *)
(* ------------------------------------------------------------------ *)

Lemma tns_kl_al {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) :
  key_lookup dec k l = assoc_lookup dec k l.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [reflexivity|].
  destruct (dec k k0); [reflexivity|exact IH].
Qed.

Lemma tns_kl_first {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  key_lookup dec k l = Some v -> In (k, v) (first_keys dec l).
Proof.
  induction l as [|[k0 v0] l IH]; simpl; intro H; [discriminate|].
  destruct (dec k k0) as [E|N].
  - injection H as <-. subst. left. reflexivity.
  - right. apply filter_In. split; [apply IH; exact H|].
    simpl. destruct (dec k k0) as [E|_]; [contradiction|reflexivity].
Qed.

Lemma tns_maps_kl {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  maps_to l k v -> key_lookup dec k l = Some v.
Proof.
  intro H. rewrite tns_kl_al.
  exact (proj2 (assoc_lookup_correct_proof K X dec l k v) H).
Qed.

Lemma tns_maps_first {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  maps_to l k v -> In (k, v) (first_keys dec l).
Proof. intro H. apply tns_kl_first, tns_maps_kl, H. Qed.

Lemma tns_has_sort_declared {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
    (ctxt : list (V * Ty)) (ctxe : list (V * En))
    (t : term V Ty Sym Fk Att Gen Sk Obj) (s : sort Ty En) :
  has_sort obj_test D ctxt ctxe t s -> sort_declared D s.
Proof. intro H. inversion H; subst; assumption. Qed.

Lemma tns_maps_nil {K X : Type} (k : K) (v : X) : maps_to [] k v -> False.
Proof. intros (l1 & l2 & E & _). destruct l1; discriminate E. Qed.

(* ------------------------------------------------------------------ *)
(* (b)                                                                  *)
(* ------------------------------------------------------------------ *)

Lemma talg_nf_sorts_repr_proof : Spec.talg_nf_sorts.talg_nf_sorts_repr.
Proof.
  unfold Spec.talg_nf_sorts.talg_nf_sorts_repr.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec d fuel
    IP IT i u HS Hr.
  unfold sat_repr in Hr.
  destruct (key_lookup Nat.eq_dec i (sat_rows IT)) as [[e t]|] eqn:E;
    [|discriminate].
  injection Hr as H'. rewrite <- H'.
  exact (sat_roundtrip En_eq_dec Fk_eq_dec Gen_eq_dec (inst_sch IP) d fuel
           (inst_collage IP) IT HS t i e
           (key_lookup_in _ _ _ _ _ _ E)).
Qed.

(* ------------------------------------------------------------------ *)
(* (a)                                                                  *)
(* ------------------------------------------------------------------ *)

Section Gos.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable IT : sat_tables V Ty En Sym Fk Att Gen Sk Obj.

  Fixpoint tgo (ts : list (term V Ty Sym Fk Att Gen Sk Obj))
      : ta_run V Ty En Sym Fk Att Gen Sk Obj
          (list (talg_term V Ty Sym Sk Att Obj)) :=
    match ts with
    | [] => ta_ok []
    | u :: us =>
        match trans_x Fk_eq_dec Gen_eq_dec IT u with
        | ta_stop w => ta_stop w
        | ta_ok u' =>
            match tgo us with
            | ta_stop w => ta_stop w
            | ta_ok us' => ta_ok (u' :: us')
            end
        end
    end.

  Lemma tgo_sym f args :
    trans_x Fk_eq_dec Gen_eq_dec IT (t_sym f args)
    = match tgo args with
      | ta_stop w => ta_stop w
      | ta_ok args' => ta_ok (t_sym f args')
      end.
  Proof. reflexivity. Qed.
End Gos.

Section Sorts.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj).
  Variable fuel : nat.
  Variable IP : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable IT : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.
  Variable HS : saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel IP
                  = run_ok IT.
  Variable HA : talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (inst_sch IP) (inst_collage IP) IT = ta_ok A.

  Local Abbreviation ICD := (Spec.base_instance_check.ic_decls java_tys IP).
  Local Abbreviation PD := (Spec.pi_types.pi_types_decls
                          (sch_ts (inst_sch IP)) java_tys A).

  Lemma tns_in_sat_en en x tx :
    In (x, (en, tx)) (sat_rows IT) -> In x (sat_en En_eq_dec IT en).
  Proof.
    intro H. unfold sat_en, rows_of. apply in_map_iff.
    exists (x, tx). split; [reflexivity|].
    apply in_map_iff. exists (x, (en, tx)). split; [reflexivity|].
    apply filter_In. split; [exact H|]. simpl.
    destruct (En_eq_dec en en) as [_|N]; [reflexivity|contradiction N; reflexivity].
  Qed.

  (* the row of an entity-sorted term is a row of that entity *)
  Lemma tns_row_of_term (t : term V Ty Sym Fk Att Gen Sk Obj) en x :
    has_sort obj_test ICD [] [] t (s_en en) ->
    talg_nf Fk_eq_dec Gen_eq_dec IT t = Some x ->
    exists tx, In (x, (en, tx)) (sat_rows IT).
  Proof.
    revert en x.
    induction t as [v|f args|a arg IH|k arg IH|g|s|o ty]; intros en x H E;
      try (cbn in E; discriminate).
    - (* fk *)
      inversion H; subst.
      cbn [talg_nf] in E.
      destruct (talg_nf Fk_eq_dec Gen_eq_dec IT arg) as [y|] eqn:Ey;
        [|discriminate].
      destruct (IH _ _ ltac:(eassumption) eq_refl) as [ty Hy].
      destruct (saturate_fk_total_proof V Ty En Sym Fk Att Gen Sk Obj
                  En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (inst_sch IP)
                  (inst_collage IP) IT y en1 en ty k HS Hy
                  (tns_maps_first Fk_eq_dec _ _ _ ltac:(eassumption)))
        as (z & tz & Hz & Hr).
      rewrite Hz in E. injection E as <-. exists tz. exact Hr.
    - (* gen *)
      inversion H; subst.
      destruct (saturate_gens_have_rows_proof V Ty En Sym Fk Att Gen Sk Obj
                  En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (inst_sch IP)
                  (inst_collage IP) IT g en HS
                  (tns_maps_first Gen_eq_dec _ _ _ ltac:(eassumption)))
        as (z & tz & Hz & Hr).
      cbn [talg_nf] in E. rewrite Hz in E. injection E as <-.
      exists tz. exact Hr.
  Qed.

  Lemma tns_sk_gen s ty :
    maps_to (inst_sks IP) s ty -> maps_to (talg_sks A) (inl s) ty.
  Proof.
    intro Hm.
    pose proof (tns_maps_kl Sk_eq_dec _ _ _ Hm) as Hk.
    pose proof (tns_kl_first Sk_eq_dec _ _ _ Hk) as Hf.
    pose proof (talg_of_null_gens_proof V Ty En Sym Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec (inst_sch IP) (inst_collage IP) IT A s ty HA Hf)
      as Hin.
    destruct (proj2 (talg_of_gens_exact_proof V Ty En Sym Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec (inst_sch IP) (inst_collage IP) IT A HA)
      (inl s) (in_map fst _ _ Hin)) as (ty' & Hl & Hd).
    simpl in Hd. destruct Hd as [_ Hd].
    cbn in Hd. rewrite Hk in Hd. injection Hd as <-.
    exact (proj1 (assoc_lookup_correct_proof _ _ _ _ _ _) Hl).
  Qed.

  Lemma tns_att_gen a en ty arg x :
    maps_to (sch_atts (inst_sch IP)) a (en, ty) ->
    has_sort obj_test ICD [] [] arg (s_en en) ->
    talg_nf Fk_eq_dec Gen_eq_dec IT arg = Some x ->
    maps_to (talg_sks A) (inr (x, a)) ty.
  Proof.
    intros Hm Hs Hn.
    destruct (tns_row_of_term arg en x Hs Hn) as [tx Hrow].
    pose proof (tns_in_sat_en en x tx Hrow) as Hx.
    pose proof (tns_has_sort_declared _ _ _ _ _ _ Hs) as Hen.
    cbn in Hen.
    pose proof (tns_maps_kl Att_eq_dec _ _ _ Hm) as Hk.
    pose proof (tns_kl_first Att_eq_dec _ _ _ Hk) as Hf.
    pose proof (talg_of_att_gens_proof V Ty En Sym Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec (inst_sch IP) (inst_collage IP) IT A en x a ty
      HA Hen Hx Hf) as Hin.
    destruct (proj2 (talg_of_gens_exact_proof V Ty En Sym Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec (inst_sch IP) (inst_collage IP) IT A HA)
      (inr (x, a)) (in_map fst _ _ Hin)) as (ty' & Hl & Hd).
    simpl in Hd. destruct Hd as (en' & _ & _ & _ & Hk').
    rewrite Hk in Hk'. injection Hk' as <- <-.
    exact (proj1 (assoc_lookup_correct_proof _ _ _ _ _ _) Hl).
  Qed.

  Lemma tns_go (args : list (term V Ty Sym Fk Att Gen Sk Obj)) dom :
    Forall (fun u => forall w ty,
              has_sort obj_test ICD [] [] u (s_ty ty) ->
              trans_x Fk_eq_dec Gen_eq_dec IT u = ta_ok w ->
              has_sort obj_test PD [] [] w (s_ty ty)) args ->
    Forall2 (fun u dd => has_sort obj_test ICD [] [] u (s_ty dd)) args dom ->
    forall args', tgo Fk_eq_dec Gen_eq_dec IT args = ta_ok args' ->
    Forall2 (fun u dd => has_sort obj_test PD [] [] u (s_ty dd)) args' dom.
  Proof.
    intros HF H2. revert HF.
    induction H2 as [|a dd args dom Ha H2 IH]; intros HF args' E.
    - cbn in E. injection E as <-. constructor.
    - inversion HF as [|? ? Pa Pl]; subst.
      cbn [tgo] in E.
      destruct (trans_x Fk_eq_dec Gen_eq_dec IT a) as [a'|] eqn:Ea;
        [|discriminate].
      destruct (tgo Fk_eq_dec Gen_eq_dec IT args) as [r|] eqn:Er;
        [|discriminate].
      injection E as <-.
      constructor; [exact (Pa _ _ Ha eq_refl)|exact (IH Pl r eq_refl)].
  Qed.

  Lemma tns_main (u : term V Ty Sym Fk Att Gen Sk Obj) :
    forall w ty,
      has_sort obj_test ICD [] [] u (s_ty ty) ->
      trans_x Fk_eq_dec Gen_eq_dec IT u = ta_ok w ->
      has_sort obj_test PD [] [] w (s_ty ty).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun u => forall w ty,
         has_sort obj_test ICD [] [] u (s_ty ty) ->
         trans_x Fk_eq_dec Gen_eq_dec IT u = ta_ok w ->
         has_sort obj_test PD [] [] w (s_ty ty))
      _ _ _ _ _ _ _ u).
    - (* var *)
      intros x w ty H E. inversion H; subst.
      exfalso. eapply tns_maps_nil. eassumption.
    - (* sym *)
      intros f args IH w ty H E. inversion H; subst.
      rewrite tgo_sym in E.
      destruct (tgo Fk_eq_dec Gen_eq_dec IT args) as [args'|] eqn:Eg;
        [|discriminate].
      injection E as <-.
      eapply hs_sym; [eassumption| |eassumption].
      exact (tns_go args dom IH ltac:(eassumption) _ Eg).
    - (* att *)
      intros a arg IH w ty H E. inversion H; subst.
      cbn [trans_x] in E.
      destruct (talg_nf Fk_eq_dec Gen_eq_dec IT arg) as [x|] eqn:Enf;
        [|discriminate].
      injection E as <-.
      eapply hs_sk; [|eassumption].
      exact (tns_att_gen _ _ _ _ _ ltac:(eassumption) ltac:(eassumption) Enf).
    - (* fk *)
      intros k arg IH w ty H E. inversion H.
    - (* gen *)
      intros g w ty H E. inversion H.
    - (* sk *)
      intros s w ty H E. inversion H; subst.
      cbn [trans_x] in E. injection E as <-.
      eapply hs_sk; [|eassumption].
      apply tns_sk_gen. assumption.
    - (* obj *)
      intros o ty0 w ty H E. inversion H; subst.
      cbn [trans_x] in E. injection E as <-.
      eapply hs_obj; eassumption.
  Qed.
End Sorts.

Lemma talg_nf_sorts_trans_x_proof : Spec.talg_nf_sorts.talg_nf_sorts_trans_x.
Proof.
  unfold Spec.talg_nf_sorts.talg_nf_sorts_trans_x.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    d fuel IP IT A u w ty HS HA Hty Htr.
  pose proof (proj1 (term_type_correct_proof V Ty En Sym Fk Att Gen Sk Obj Cls
    obj_test _ [] [] V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec u (s_ty ty)) Hty) as Hs.
  pose proof (tns_main java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel IP IT A HS HA
    u w ty Hs Htr) as Hp.
  unfold Spec.pi_types.pi_types_sort.
  exact (proj2 (term_type_correct_proof V Ty Empty_set Sym Empty_set Empty_set
    Empty_set (talg_gen Sk Att) Obj Cls obj_test _ [] [] V_eq_dec Ty_eq_dec
    empty_set_eq_dec Sym_eq_dec empty_set_eq_dec empty_set_eq_dec
    empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) w (s_ty ty)) Hp).
Qed.

Print Assumptions talg_nf_sorts_repr_proof.
Print Assumptions talg_nf_sorts_trans_x_proof.
