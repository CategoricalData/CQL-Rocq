(* Step s06tasch (pi-universal-nodup): the schema-equation
   core of part (e) of step pun_step_onto_HB,
   Proofs.pi_universal_nodup_s06_taeqs.pun6t_core_sch. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.delta_inst Spec.base_transform.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_onto
  Proofs.pi_universal_nodup_s06_parts Proofs.pi_universal_nodup_s06_taeqs
  Proofs.pi_universal_nodup_s06_atteqs
  Spec.pi_universal_nodup Spec.pi_universal Spec.pi_inst_complete Spec.pi_inst
  Spec.base_term Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_decide Spec.base_collage Spec.base_term_type
  Spec.base_talg Spec.base_transform Spec.base_transform_check Spec.delta_inst
  Spec.delta_inst_valid Proofs.delta_inst_valid Proofs.delta_functor
  Proofs.base_term Proofs.base_term_type.
From CqlCoq Require Proofs.pi_universal_nodup_s06_fkeqs Proofs.pi_universal_nodup_yon1
  Proofs.pi_universal_nodup_yon2 Proofs.pi_universal_nodup_yon3 Proofs.pi_universal_nodup_s07
  Proofs.pi_fk_path_comp_reduce Proofs.pi_repr Proofs.pu_eq_with_trans
  Proofs.delta_comp_nested_finishes Proofs.delta_id_comp Proofs.sd_nat_gap_counit_ty
  Proofs.talg_nf_sorts Spec.talg_nf_sorts Proofs.eval_query_read Proofs.base_talg
  Spec.base_saturate_correct Spec.pi_repr
  Proofs.pi_universal_nodup_s10_ty Proofs.pi_values_complete Proofs.pi_universal_nodup_s08
  Proofs.base_saturate_correct Proofs.check_sort_to_sort_of Proofs.sort_with_check_agree
  Proofs.pi_universal_nodup_base Spec.base_schema_check Spec.base_transform_shape
  Spec.sort_with_check_agree Spec.base_instance_check Proofs.delta_null_types
  Proofs.pi_types Proofs.sd_base.
Set Warnings "-register-all,-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* The converse of p6t_sch_eq_in: every row of a kept schema equation's
   entity gives translated sides, equal or listed in the type algebra. *)
Section Conv.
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
  Local Abbreviation EQB := (Spec.base_talg.talg_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec
                              Att_eq_dec Sk_eq_dec Obj_eq_dec).

  Definition p7_ok T l r k : Prop :=
    exists l' r', TX T l = Spec.base_talg.ta_ok l' /\ TX T r = Spec.base_talg.ta_ok r'
      /\ (EQB l' r' = true \/ In (l', r') k).

  Lemma p7_trans_eq T l r k :
    TE T l r = Spec.base_talg.ta_ok k -> p7_ok T l r k.
  Proof.
    unfold Spec.base_talg.trans_eq, p7_ok. intros H.
    destruct (TX T l) as [l'|w]; [|discriminate H].
    destruct (TX T r) as [r'|w]; [|discriminate H].
    exists l', r'. split; [reflexivity|]. split; [reflexivity|].
    destruct (EQB l' r') eqn:E; [left; reflexivity|].
    injection H as <-. right. left. reflexivity.
  Qed.

  Lemma p7_ok_app_l T l r k k' : p7_ok T l r k -> p7_ok T l r (k ++ k').
  Proof.
    intros (l' & r' & H1 & H2 & H3). exists l', r'. split; [exact H1|]. split; [exact H2|].
    destruct H3 as [H3|H3]; [left; exact H3|right; apply in_or_app; left; exact H3].
  Qed.

  Lemma p7_ok_app_r T l r k k' : p7_ok T l r k' -> p7_ok T l r (k ++ k').
  Proof.
    intros (l' & r' & H1 & H2 & H3). exists l', r'. split; [exact H1|]. split; [exact H2|].
    destruct H3 as [H3|H3]; [left; exact H3|right; apply in_or_app; right; exact H3].
  Qed.

  Local Abbreviation SUB se q t :=
    (Spec.base_talg.subst1 V_eq_dec (Spec.base_schema.sch_eq_var se) q
       (Spec.base_collage.col_sch_lift t)).

  Lemma p7_sch_eq T se k x q :
    Spec.base_talg.talg_sch_eq V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T se = Spec.base_talg.ta_ok k ->
    In x (Spec.base_saturate.sat_en En_eq_dec T (Spec.base_schema.sch_eq_en se)) ->
    Spec.base_saturate.sat_repr T x = Some q ->
    p7_ok T (SUB se q (Spec.base_schema.sch_eq_lhs se))
            (SUB se q (Spec.base_schema.sch_eq_rhs se)) k.
  Proof.
    unfold Spec.base_talg.talg_sch_eq.
    generalize (Spec.base_saturate.sat_en En_eq_dec T (Spec.base_schema.sch_eq_en se)) as xs.
    intro xs. revert k. induction xs as [|x0 xs IH]; intros k H Hin Hq.
    - destruct Hin.
    - cbn beta iota fix in H.
      destruct (Spec.base_saturate.sat_repr T x0) as [q0|] eqn:Eq; [|discriminate H].
      match type of H with
      | context [match TE T ?l ?r with _ => _ end] =>
          destruct (TE T l r) as [k1|w] eqn:E1; [|discriminate H]
      end.
      match type of H with
      | context [match ?X with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
          destruct X as [k2|w] eqn:E2; [|discriminate H]
      end.
      injection H as <-. destruct Hin as [<-|Hin].
      + rewrite Hq in Eq. injection Eq as <-.
        apply p7_ok_app_l. exact (p7_trans_eq _ _ _ _ E1).
      + apply p7_ok_app_r. exact (IH k2 eq_refl Hin Hq).
  Qed.

  Lemma p7_sch_eqs T es k se x q :
    Spec.base_talg.talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T es = Spec.base_talg.ta_ok k ->
    In se es ->
    Spec.base_saturate.sch_side_is_entity (Spec.base_schema.sch_eq_lhs se) = false ->
    In x (Spec.base_saturate.sat_en En_eq_dec T (Spec.base_schema.sch_eq_en se)) ->
    Spec.base_saturate.sat_repr T x = Some q ->
    p7_ok T (SUB se q (Spec.base_schema.sch_eq_lhs se))
            (SUB se q (Spec.base_schema.sch_eq_rhs se)) k.
  Proof.
    revert k. induction es as [|se0 es IH]; intros k H Hin Hs Hx Hq.
    - destruct Hin.
    - cbn [Spec.base_talg.talg_sch_eqs] in H.
      destruct (Spec.base_saturate.sch_side_is_entity (Spec.base_schema.sch_eq_lhs se0)) eqn:Es.
      + destruct Hin as [<-|Hin]; [congruence|].
        exact (IH k H Hin Hs Hx Hq).
      + destruct (Spec.base_talg.talg_sch_eq V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T se0)
          as [k1|w] eqn:E1; [|discriminate H].
        destruct (Spec.base_talg.talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T es)
          as [k2|w] eqn:E2; [|discriminate H].
        injection H as <-. destruct Hin as [<-|Hin].
        * apply p7_ok_app_l. exact (p7_sch_eq _ _ _ _ _ E1 Hx Hq).
        * apply p7_ok_app_r. exact (IH k2 eq_refl Hin Hs Hx Hq).
  Qed.

  Lemma p7_talg_of sc C T A se x q :
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = Spec.base_talg.ta_ok A ->
    In se (Spec.base_schema.sch_eqs sc) ->
    Spec.base_saturate.sch_side_is_entity (Spec.base_schema.sch_eq_lhs se) = false ->
    In x (Spec.base_saturate.sat_en En_eq_dec T (Spec.base_schema.sch_eq_en se)) ->
    Spec.base_saturate.sat_repr T x = Some q ->
    p7_ok T (SUB se q (Spec.base_schema.sch_eq_lhs se))
            (SUB se q (Spec.base_schema.sch_eq_rhs se)) (Spec.base_talg.talg_eqs A).
  Proof.
    unfold Spec.base_talg.talg_of. intros H Hin Hs Hx Hq.
    destruct (Spec.base_talg.talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec T (Spec.base_collage.col_eqs C))
      as [e1|w] eqn:E1; [|discriminate H].
    destruct (Spec.base_talg.talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T (Spec.base_schema.sch_eqs sc))
      as [e2|w] eqn:E2; [|discriminate H].
    injection H as <-. cbn [Spec.base_talg.talg_eqs].
    apply p7_ok_app_r. exact (p7_sch_eqs _ _ _ _ _ _ E2 Hin Hs Hx Hq).
  Qed.
End Conv.

Print Assumptions p7_talg_of.

(* trans_x on a list of arguments. *)
Fixpoint p7_mapt {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (ts : list (term V Ty Sym Fk Att Gen Sk Obj))
    : Spec.base_talg.ta_run V Ty En Sym Fk Att Gen Sk Obj
        (list (Spec.base_talg.talg_term V Ty Sym Sk Att Obj)) :=
  match ts with
  | [] => Spec.base_talg.ta_ok []
  | u :: us =>
      match Spec.base_talg.trans_x Fkd Gend J u with
      | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
      | Spec.base_talg.ta_ok u' =>
          match p7_mapt Fkd Gend J us with
          | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
          | Spec.base_talg.ta_ok us' => Spec.base_talg.ta_ok (u' :: us')
          end
      end
  end.

Lemma p7_tx_sym {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    g (us : list (term V Ty Sym Fk Att Gen Sk Obj)) :
  Spec.base_talg.trans_x Fkd Gend J (t_sym g us) =
  match p7_mapt Fkd Gend J us with
  | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
  | Spec.base_talg.ta_ok l => Spec.base_talg.ta_ok (t_sym g l)
  end.
Proof.
  cbn [Spec.base_talg.trans_x].
  first [reflexivity
        | lazymatch goal with |- context [match ?X with _ => _ end] =>
            replace X with (p7_mapt Fkd Gend J us);
            [reflexivity|] end;
          induction us as [|a us IH];
          [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma p7_maps_nil {K X : Type} (k : K) (v : X) : ~ Spec.base_term_type.maps_to [] k v.
Proof. intros (l1 & l2 & E & _). destruct l1; discriminate E. Qed.

(* An entity-sorted side: its path, and where it lands from row x. *)
Section Ent.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable S : Spec.base_schema.schema V Ty En Sym Fk Att Obj.
  Variable v : V.
  Variable fM : En.
  Variable J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable r : term V Ty Sym Fk Att Gen Sk Obj.
  Variable x : nat.
  Hypothesis Hr : Spec.base_talg.talg_nf Fk_eq_dec Gen_eq_dec J r = Some x.

  Lemma p7_ent (s : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) :
    forall e0 y,
    Spec.base_term_type.has_sort obj_test (Spec.base_schema_check.sch_decls java_tys S)
      [] [(v, fM)] s (Spec.base_term_type.s_en e0) ->
    Spec.base_talg.talg_nf Fk_eq_dec Gen_eq_dec J
      (Spec.base_talg.subst1 V_eq_dec v r (Spec.base_collage.col_sch_lift s)) = Some y ->
    Spec.delta_inst_valid.path_end En_eq_dec Fk_eq_dec S fM
      (Proofs.pi_universal_nodup_s06_atteqs.p6a_path s) = Some e0
    /\ Spec.delta_inst_valid.tables_path Fk_eq_dec J
         (Proofs.pi_universal_nodup_s06_atteqs.p6a_path s) x = Some y.
  Proof.
    induction s as [w| f args| a arg IH| k arg IH| g| s0| ob ty]; intros e0 y Hs Hy.
    - inversion Hs as [|w0 en Hm _ _ Ew Een| | | | | |].
      apply Proofs.delta_comp_nested_finishes.dcn_maps_to_in in Hm.
      destruct Hm as [Hm|[]]. injection Hm as Hv Hf.
      rewrite <- Ew, <- Hv, <- Hf in *.
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1] in Hy.
      destruct (V_eq_dec v v) as [_|C]; [|congruence].
      rewrite Hr in Hy. injection Hy as <-.
      cbn. split; reflexivity.
    - inversion Hs.
    - inversion Hs.
    - inversion Hs as [| | | | |k0 arg0 en1 en2 Hm Harg _ Ek Ee| |].
      subst k0 arg0 en2.
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1
           Spec.base_talg.talg_nf] in Hy.
      destruct (Spec.base_talg.talg_nf Fk_eq_dec Gen_eq_dec J
                  (Spec.base_talg.subst1 V_eq_dec v r (Spec.base_collage.col_sch_lift arg)))
        as [y0|] eqn:Ey0; [|discriminate Hy].
      destruct (IH en1 y0 Harg eq_refl) as [Hp Ht].
      cbn [Proofs.pi_universal_nodup_s06_atteqs.p6a_path].
      split.
      + apply (Proofs.pi_universal_nodup_s06_atteqs.p6a_pe_app En_eq_dec Fk_eq_dec S _ [k]
                 fM en1 e0 Hp).
        cbn [Spec.base_term_type.td_fks Spec.base_schema_check.sch_decls] in Hm.
        cbn. rewrite (Proofs.delta_comp_nested_finishes.dcn_kl_maps_to Fk_eq_dec _ _ _ Hm).
        destruct (En_eq_dec en1 en1) as [_|C]; [reflexivity|congruence].
      + rewrite Proofs.delta_id_comp.dic_tables_path_app, Ht.
        cbn [Spec.delta_inst_valid.tables_path]. rewrite Hy. reflexivity.
    - destruct g.
    - destruct s0.
    - inversion Hs.
  Qed.
End Ent.

Print Assumptions p7_ent.

(* A type-sorted side, instantiated at a row of y(t) and at a row of J:
   f's image of the J value is T's image of the y(t) value, and it has
   the side's type in I. *)
Section D7.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GY SY GJ SJ Gen Sk Obj Cls : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable GY_eq_dec   : forall x y : GY,   {x = y} + {x <> y}.
  Variable GJ_eq_dec   : forall x y : GJ,   {x = y} + {x <> y}.
  Variable RdY : forall x y : Spec.delta_inst.delta_row En1, {x = y} + {x <> y}.
  Variable RdJ : forall x y : Spec.delta_inst.delta_row En1, {x = y} + {x <> y}.
  Variable GdY : forall x y : Spec.base_talg.talg_gen SY Att2, {x = y} + {x <> y}.
  Variable GdJ : forall x y : Spec.base_talg.talg_gen SJ Att2, {x = y} + {x <> y}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable S : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj.
  Variable v : V.
  Variable fM : En2.
  Variable JY : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GY SY Obj.
  Variable JJ : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GJ SJ Obj.
  Variable T : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SY Att2) Gen Sk Obj.
  Variable f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SJ Att2) Gen Sk Obj.
  Variable qY : term V Ty Sym Fk2 Att2 GY SY Obj.
  Variable rJ : term V Ty Sym Fk2 Att2 GJ SJ Obj.
  Variable xY xJ : nat.
  Hypothesis HnY : Spec.base_talg.talg_nf Fk2_eq_dec GY_eq_dec JY qY = Some xY.
  Hypothesis HnJ : Spec.base_talg.talg_nf Fk2_eq_dec GJ_eq_dec JJ rJ = Some xJ.
  Variable DI : Spec.base_term_type.term_decls Ty En1 Sym Fk1 Att1 Gen Sk Cls.
  Hypothesis Hsig : Spec.base_term_type.td_sig DI
                    = Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S).
  Hypothesis Hjt : Spec.base_term_type.td_java_tys DI = java_tys.
  Hypothesis Leaf : forall p e0 yY yJ b ty,
    Spec.delta_inst_valid.path_end En2_eq_dec Fk2_eq_dec S fM p = Some e0 ->
    Spec.delta_inst_valid.tables_path Fk2_eq_dec JY p xY = Some yY ->
    Spec.delta_inst_valid.tables_path Fk2_eq_dec JJ p xJ = Some yJ ->
    Spec.base_term_type.maps_to (Spec.base_schema.sch_atts S) b (e0, ty) ->
    exists u,
      Spec.base_transform.tf_sk_img GdJ f (inr (yJ, b)) = Some u
      /\ Spec.base_transform.tf_sk_img GdY T (inr (yY, b)) = Some u
      /\ Spec.base_term_type.has_sort obj_test DI [] [] u (Spec.base_term_type.s_ty ty).

  Local Abbreviation TXY := (Spec.base_talg.trans_x Fk2_eq_dec GY_eq_dec JY).
  Local Abbreviation TXJ := (Spec.base_talg.trans_x Fk2_eq_dec GJ_eq_dec JJ).
  Local Abbreviation EMBY := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               GY SY Obj).
  Local Abbreviation EMBJ := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               GJ SJ Obj).
  Local Abbreviation TFT := (Spec.base_transform.tf_apply RdY GdY T).
  Local Abbreviation TFf := (Spec.base_transform.tf_apply RdJ GdJ f).
  Local Abbreviation SD := (Spec.base_schema_check.sch_decls java_tys S).

  Definition p7_DP (s : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) : Prop :=
    forall ty,
    Spec.base_term_type.has_sort obj_test SD [] [(v, fM)] s (Spec.base_term_type.s_ty ty) ->
    forall a aJ ea eaJ,
      TXY (Spec.base_talg.subst1 V_eq_dec v qY (Spec.base_collage.col_sch_lift s))
        = Spec.base_talg.ta_ok a ->
      TXJ (Spec.base_talg.subst1 V_eq_dec v rJ (Spec.base_collage.col_sch_lift s))
        = Spec.base_talg.ta_ok aJ ->
      EMBY a = Spec.delta_inst.dl_ok ea -> EMBJ aJ = Spec.delta_inst.dl_ok eaJ ->
      exists z, TFf eaJ = inl z /\ TFT ea = inl z
        /\ Spec.base_term_type.has_sort obj_test DI [] [] z (Spec.base_term_type.s_ty ty).

  Lemma p7_D_list args :
    Forall p7_DP args ->
    forall dom,
    Forall2 (fun u d => Spec.base_term_type.has_sort obj_test SD [] [(v, fM)] u
                          (Spec.base_term_type.s_ty d)) args dom ->
    forall l1 l1J l2 l2J,
      p7_mapt Fk2_eq_dec GY_eq_dec JY
        (map (fun u => Spec.base_talg.subst1 V_eq_dec v qY (Spec.base_collage.col_sch_lift u))
           args) = Spec.base_talg.ta_ok l1 ->
      p7_mapt Fk2_eq_dec GJ_eq_dec JJ
        (map (fun u => Spec.base_talg.subst1 V_eq_dec v rJ (Spec.base_collage.col_sch_lift u))
           args) = Spec.base_talg.ta_ok l1J ->
      Proofs.pi_universal_nodup_s06_atteqs.p6a_mapr EMBY l1 = Spec.delta_inst.dl_ok l2 ->
      Proofs.pi_universal_nodup_s06_atteqs.p6a_mapr EMBJ l1J = Spec.delta_inst.dl_ok l2J ->
      exists zs, Proofs.pi_universal_nodup_s06_atteqs.p6a_tfl TFf l2J = inl zs
        /\ Proofs.pi_universal_nodup_s06_atteqs.p6a_tfl TFT l2 = inl zs
        /\ Forall2 (fun z d => Spec.base_term_type.has_sort obj_test DI [] [] z
                                 (Spec.base_term_type.s_ty d)) zs dom.
  Proof.
    induction args as [|s args IH]; intros HP dom HF l1 l1J l2 l2J H1 H2 H3 H4.
    - cbn in H1, H2. injection H1 as <-. injection H2 as <-.
      cbn in H3, H4. injection H3 as <-. injection H4 as <-.
      destruct dom as [|d dom]; [|inversion HF].
      exists []. split; [reflexivity|]. split; [reflexivity|constructor].
    - destruct dom as [|d dom]; [inversion HF|].
      inversion HF as [|u0 d0 us0 ds0 Hs HF']; subst u0 d0 us0 ds0.
      cbn [map p7_mapt] in H1, H2.
      destruct (TXY (Spec.base_talg.subst1 V_eq_dec v qY (Spec.base_collage.col_sch_lift s)))
        as [a|w] eqn:Ea; [|discriminate H1].
      match type of H1 with
      | context [match ?X with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
          destruct X as [l1'|w] eqn:El1; [|discriminate H1]
      end.
      injection H1 as <-.
      destruct (TXJ (Spec.base_talg.subst1 V_eq_dec v rJ (Spec.base_collage.col_sch_lift s)))
        as [aJ|w] eqn:EaJ; [|discriminate H2].
      match type of H2 with
      | context [match ?X with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
          destruct X as [l1J'|w] eqn:El1J; [|discriminate H2]
      end.
      injection H2 as <-.
      cbn [Proofs.pi_universal_nodup_s06_atteqs.p6a_mapr] in H3, H4.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [ea [Eea H3a]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3a) as [l2' [El2 H3b]].
      injection H3b as <-.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H4) as [eaJ [EeaJ H4a]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H4a) as [l2J' [El2J H4b]].
      injection H4b as <-.
      destruct (Forall_inv HP d Hs a aJ ea eaJ Ea EaJ Eea EeaJ) as (z & Hz1 & Hz2 & Hz3).
      destruct (IH (Forall_inv_tail HP) dom HF' l1' l1J' l2' l2J' eq_refl eq_refl El2 El2J)
        as (zs & Hs1 & Hs2 & Hs3).
      exists (z :: zs). cbn [Proofs.pi_universal_nodup_s06_atteqs.p6a_tfl].
      rewrite Hz1, Hs1, Hz2, Hs2.
      split; [reflexivity|]. split; [reflexivity|]. constructor; assumption.
  Qed.

  Lemma p7_D : forall s, p7_DP s.
  Proof.
    apply Proofs.sd_nat_gap_counit_ty.sdng8_term_ind.
    - intros w. unfold p7_DP. intros ty Hs.
      exfalso. inversion Hs.
      match goal with H : Spec.base_term_type.maps_to [] _ _ |- _ =>
        exact (p7_maps_nil _ _ H) end.
    - intros g args IH. unfold p7_DP. intros ty Hs a aJ ea eaJ Ha HaJ Hea HeaJ.
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1] in Ha, HaJ.
      rewrite map_map in Ha. rewrite map_map in HaJ. rewrite p7_tx_sym in Ha. rewrite p7_tx_sym in HaJ.
      match type of Ha with
      | context [match ?X with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
          destruct X as [l1|w] eqn:El1; [|discriminate Ha]
      end.
      injection Ha as <-.
      match type of HaJ with
      | context [match ?X with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
          destruct X as [l1J|w] eqn:El1J; [|discriminate HaJ]
      end.
      injection HaJ as <-.
      rewrite Proofs.pi_universal_nodup_s06_atteqs.p6a_emb_sym in Hea. rewrite Proofs.pi_universal_nodup_s06_atteqs.p6a_emb_sym in HeaJ.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hea) as [l2 [El2 Hea']].
      injection Hea' as <-.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HeaJ) as [l2J [El2J HeaJ']].
      injection HeaJ' as <-.
      inversion Hs as [| | |g0 args0 dom cod Hm HF Hd| | | |].
      destruct (p7_D_list args IH dom HF l1 l1J l2 l2J El1 El1J El2 El2J)
        as (zs & Hz1 & Hz2 & Hz3).
      exists (t_sym g zs).
      rewrite !Proofs.pi_universal_nodup_s06_atteqs.p6a_tf_sym, Hz1, Hz2.
      split; [reflexivity|]. split; [reflexivity|].
      apply Spec.base_term_type.hs_sym with (dom := dom).
      + rewrite Hsig. exact Hm.
      + exact Hz3.
      + unfold Spec.base_term_type.sort_declared in Hd |- *. rewrite Hsig. exact Hd.
    - intros b arg _. unfold p7_DP. intros ty Hs a aJ ea eaJ Ha HaJ Hea HeaJ.
      inversion Hs as [| | | |b0 arg0 en ty0 Hm Harg Hd| | |].
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1 Spec.base_talg.trans_x] in Ha, HaJ.
      destruct (Spec.base_talg.talg_nf Fk2_eq_dec GY_eq_dec JY
                  (Spec.base_talg.subst1 V_eq_dec v qY (Spec.base_collage.col_sch_lift arg)))
        as [yY|] eqn:EyY; [|discriminate Ha].
      injection Ha as <-.
      destruct (Spec.base_talg.talg_nf Fk2_eq_dec GJ_eq_dec JJ
                  (Spec.base_talg.subst1 V_eq_dec v rJ (Spec.base_collage.col_sch_lift arg)))
        as [yJ|] eqn:EyJ; [|discriminate HaJ].
      injection HaJ as <-.
      destruct (p7_ent V_eq_dec En2_eq_dec Fk2_eq_dec GY_eq_dec java_tys obj_test S v fM JY qY xY
                  HnY arg en yY Harg EyY) as [Hpe HpY].
      destruct (p7_ent V_eq_dec En2_eq_dec Fk2_eq_dec GJ_eq_dec java_tys obj_test S v fM JJ rJ xJ
                  HnJ arg en yJ Harg EyJ) as [_ HpJ].
      cbn [Spec.delta_inst.delta_embed] in Hea, HeaJ.
      injection Hea as <-. injection HeaJ as <-.
      destruct (Leaf _ en yY yJ b ty Hpe HpY HpJ Hm) as (u & Hu1 & Hu2 & Hu3).
      exists u. cbn [Spec.base_transform.tf_apply]. rewrite Hu1, Hu2.
      split; [reflexivity|]. split; [reflexivity|exact Hu3].
    - intros k arg _. unfold p7_DP. intros ty Hs a aJ ea eaJ Ha.
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1 Spec.base_talg.trans_x] in Ha.
      discriminate Ha.
    - intros g0. destruct g0.
    - intros s0. destruct s0.
    - intros ob ty0. unfold p7_DP. intros ty Hs a aJ ea eaJ Ha HaJ Hea HeaJ.
      inversion Hs as [| |ob0 ty1 c Hc Ho Hd| | | | |].
      subst ob0 ty1 ty0.
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1 Spec.base_talg.trans_x] in Ha, HaJ.
      injection Ha as <-. injection HaJ as <-.
      cbn [Spec.delta_inst.delta_embed] in Hea, HeaJ.
      injection Hea as <-. injection HeaJ as <-.
      exists (t_obj ob ty). cbn [Spec.base_transform.tf_apply].
      split; [reflexivity|]. split; [reflexivity|].
      apply Spec.base_term_type.hs_obj with (c := c).
      + rewrite Hjt. exact Hc.
      + exact Ho.
      + unfold Spec.base_term_type.sort_declared in Hd |- *. rewrite Hsig. exact Hd.
  Qed.
End D7.

Print Assumptions p7_D.

(* A type-sorted side, instantiated at a row, translates to a term that
   Delta's embedding accepts. *)
Section E7.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GJ SJ Obj Cls : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable GJ_eq_dec   : forall x y : GJ,   {x = y} + {x <> y}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable S : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj.
  Variable v : V.
  Variable fM : En2.
  Variable JJ : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GJ SJ Obj.
  Variable rJ : term V Ty Sym Fk2 Att2 GJ SJ Obj.

  Local Abbreviation TXJ := (Spec.base_talg.trans_x Fk2_eq_dec GJ_eq_dec JJ).
  Local Abbreviation EMBJ := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                               GJ SJ Obj).
  Local Abbreviation SD := (Spec.base_schema_check.sch_decls java_tys S).

  Definition p7_EP (s : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) : Prop :=
    forall ty,
    Spec.base_term_type.has_sort obj_test SD [] [(v, fM)] s (Spec.base_term_type.s_ty ty) ->
    forall aJ,
      TXJ (Spec.base_talg.subst1 V_eq_dec v rJ (Spec.base_collage.col_sch_lift s))
        = Spec.base_talg.ta_ok aJ ->
      exists eaJ, EMBJ aJ = Spec.delta_inst.dl_ok eaJ.

  Lemma p7_E_list args :
    Forall p7_EP args ->
    forall dom,
    Forall2 (fun u d => Spec.base_term_type.has_sort obj_test SD [] [(v, fM)] u
                          (Spec.base_term_type.s_ty d)) args dom ->
    forall l1J,
      p7_mapt Fk2_eq_dec GJ_eq_dec JJ
        (map (fun u => Spec.base_talg.subst1 V_eq_dec v rJ (Spec.base_collage.col_sch_lift u))
           args) = Spec.base_talg.ta_ok l1J ->
      exists l2J, Proofs.pi_universal_nodup_s06_atteqs.p6a_mapr EMBJ l1J
                  = Spec.delta_inst.dl_ok l2J.
  Proof.
    induction args as [|s args IH]; intros HP dom HF l1J H2.
    - cbn in H2. injection H2 as <-. exists []. reflexivity.
    - destruct dom as [|d dom]; [inversion HF|].
      inversion HF as [|u0 d0 us0 ds0 Hs HF']; subst u0 d0 us0 ds0.
      cbn [map p7_mapt] in H2.
      destruct (TXJ (Spec.base_talg.subst1 V_eq_dec v rJ (Spec.base_collage.col_sch_lift s)))
        as [aJ|w] eqn:EaJ; [|discriminate H2].
      match type of H2 with
      | context [match ?X with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
          destruct X as [l1J'|w] eqn:El1J; [|discriminate H2]
      end.
      injection H2 as <-.
      destruct (Forall_inv HP d Hs aJ EaJ) as [eaJ HeaJ].
      destruct (IH (Forall_inv_tail HP) dom HF' l1J' eq_refl) as [l2J' Hl2J'].
      exists (eaJ :: l2J'). cbn [Proofs.pi_universal_nodup_s06_atteqs.p6a_mapr].
      rewrite HeaJ. cbn [Spec.delta_inst.dl_bind]. rewrite Hl2J'. reflexivity.
  Qed.

  Lemma p7_E : forall s, p7_EP s.
  Proof.
    apply Proofs.sd_nat_gap_counit_ty.sdng8_term_ind.
    - intros w. unfold p7_EP. intros ty Hs.
      exfalso. inversion Hs.
      match goal with H : Spec.base_term_type.maps_to [] _ _ |- _ =>
        exact (p7_maps_nil _ _ H) end.
    - intros g args IH. unfold p7_EP. intros ty Hs aJ HaJ.
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1] in HaJ.
      rewrite map_map in HaJ. rewrite p7_tx_sym in HaJ.
      match type of HaJ with
      | context [match ?X with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
          destruct X as [l1J|w] eqn:El1J; [|discriminate HaJ]
      end.
      injection HaJ as <-.
      inversion Hs as [| | |g0 args0 dom cod Hm HF Hd| | | |].
      destruct (p7_E_list args IH dom HF l1J El1J) as [l2J Hl2J].
      exists (t_sym g l2J).
      rewrite Proofs.pi_universal_nodup_s06_atteqs.p6a_emb_sym, Hl2J. reflexivity.
    - intros b arg _. unfold p7_EP. intros ty Hs aJ HaJ.
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1 Spec.base_talg.trans_x] in HaJ.
      destruct (Spec.base_talg.talg_nf Fk2_eq_dec GJ_eq_dec JJ
                  (Spec.base_talg.subst1 V_eq_dec v rJ (Spec.base_collage.col_sch_lift arg)))
        as [yJ|] eqn:EyJ; [|discriminate HaJ].
      injection HaJ as <-. eexists. reflexivity.
    - intros k arg _. unfold p7_EP. intros ty Hs aJ HaJ.
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1 Spec.base_talg.trans_x] in HaJ.
      discriminate HaJ.
    - intros g0. destruct g0.
    - intros s0. destruct s0.
    - intros ob ty0. unfold p7_EP. intros ty Hs aJ HaJ.
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1 Spec.base_talg.trans_x] in HaJ.
      injection HaJ as <-. eexists. reflexivity.
  Qed.
End E7.

Print Assumptions p7_E.

(* The sch core: a schema equation lhs = rhs of y(t) at the row x. Its
   two sides, at x and at the J row x0 of u' (the row of g that x is the
   image of), are built leaf by leaf from attribute nulls on which T and
   f agree (p7_D). At x0 the equation is either trivial or an equation of
   J's type algebra (p7_talg_of), which Delta keeps and f respects. *)
Lemma pun6t_core_sch_proof : Proofs.pi_universal_nodup_s06_taeqs.pun6t_core_sch.
Proof.
  unfold Proofs.pi_universal_nodup_s06_taeqs.pun6t_core_sch.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t P YA T
    Hen Hpi Hnd1 Hnd2 HJ Hf Hg Hpart Hdelta HTs HTd HTG HTS
    se x q a b ea eb Hse Hs Hx Hq Ha Hb Ea Eb.
  (* ---- YA is y(t)'s type algebra (as in pun6t_reduce) ---- *)
  pose proof Hpi as (HswS & HswD & Hts & HW & _ & HschI & HIwf & _ & _ & Hpinst).
  pose proof (Proofs.pi_universal_nodup_s06_taeqs.p6t_part_prep java_tys obj_test cls_enum
                V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpinst Hpart)
    as Hprep.
  destruct (Proofs.pi_universal_nodup_s06_taeqs.p6t_prep_talg V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t _ _ _ Hprep)
    as (YA0 & Htalg & Hdl0).
  assert (EYA : YA = YA0).
  { rewrite <- (Proofs.pi_universal_nodup_s06_taeqs.p6t_dlo_talg
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hdelta).
    exact (Proofs.pi_universal_nodup_s06_taeqs.p6t_dlo_talg
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hdl0). }
  subst YA0.
  (* ---- settings (as in pun6a_core_proof) ---- *)
  pose proof HJ as (HschJ & _ & HdJ & HSJ & HJA & HDJ).
  assert (HP' := Hpart). unfold Spec.pi_universal.pu_part in HP'.
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts _ _ _ _ _ _ _ _ _ _ _ _ _
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpinst HP')
    as (_ & _ & HYT & _).
  destruct (Proofs.pi_repr.repr_ok_is_saturation_proof _ _ _ _ _ _ _ _ _ En2_eq_dec
              Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel _ tt t _ HYT) as [_ HSYi].
  pose proof (Proofs.pi_universal_nodup_yon1.pyo_sat_presents java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec En2_eq_dec dJ fuelJ JP JT HdJ HSJ) as (HN & _ & HC & _).
  pose proof (fun x1 x2 e1 e2 r1 r2 =>
    Proofs.pi_universal_nodup_yon3.pun_yon_J_rows_unique_proof _ _ _ _ _ _ _ _ _ _ _ _ _
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      M dJ fuelJ JP JT JA DJ x1 x2 e1 e2 r1 r2 HJ) as Y3.
  pose proof (fun u v H => Proofs.pu_eq_with_trans.pu_eq_with_symm_proof
    _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u v H) as EqS.
  pose proof (fun u v w => Proofs.pi_universal_nodup_s07.pun_s07_eqJ_trans java_tys
    obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec En2_eq_dec JP u v w) as EqT.
  pose proof (fun i u0 =>
    Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      i u0 HSYi) as HNFY.
  pose proof (fun i u0 =>
    Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      i u0 HSJ) as HNFJ.
  set (fM := Spec.base_schema.sch_eq_en se) in *.
  (* ---- the y(t) row x, at fM ---- *)
  destruct (Proofs.pi_universal_nodup_s07.pun_s07_sat_repr_in _ x q Hq) as [e1 HxY].
  destruct (Proofs.base_saturate_correct.sat_x En2_eq_dec Fk2_eq_dec
              Spec.pi_inst.pi_unit_eq_dec _ (fun _ _ => True) (fun _ _ _ _ _ _ => I)
              dY fuel _ _ (fun _ _ _ => I) HSYi) as (HNY & _).
  pose proof (Proofs.pi_universal_nodup_s06_fkeqs.fk6_row_en En2_eq_dec _ x e1 fM q
                HNY Hx HxY) as ->.
  (* ---- paths: q = p0(tt); u' = p0(g) has the J row x0 ---- *)
  destruct (Proofs.pi_universal_nodup_yon1.pyo_yrow_paths java_tys obj_test cls_enum
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
              o t P x fM q Hpinst Hpart HxY) as (p0 & Ew & Hp0end).
  set (u' := Spec.pi_repr.fk_path p0
               (@Spec.base_term.t_gen V Ty Sym Fk2 Att2 GenJ SkJ Obj g)).
  assert (Eu' : u' = Spec.pi_repr.fk_path p0 (Spec.base_term.t_gen g)) by reflexivity.
  assert (Ob' : Spec.base_collage.term_objs u' = []).
  { rewrite Eu', Proofs.pi_universal_nodup_s07.pun_s07_objs_path. reflexivity. }
  assert (Hpg : Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP
                  (Spec.base_term.t_gen g) t)
    by (apply Proofs.pi_universal_nodup_onto.pun_path_gen; exact Hg).
  assert (Hpu' : Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u' fM).
  { rewrite Eu'. eapply Proofs.pi_universal_nodup_yon1.pyo_path_fk_path;
      [exact Hpg|exact Hp0end]. }
  assert (He' : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP fM u').
  { eapply Proofs.pi_universal_nodup_yon1.pyo_path_en; [exact HschJ|exact Hpu']. }
  destruct (HC fM u' He') as (x0 & r0 & Hnf0 & Hrow0 & Hprov0).
  pose proof (HNFY x q Hq) as Hnfq.
  pose proof (Proofs.sd_base.sdb_sat_repr_row JT x0 fM r0 HN Hrow0) as Hrepr0.
  pose proof (HNFJ x0 r0 Hrepr0) as Hnfr0.
  pose proof (Proofs.pi_universal_nodup_s08.s08_in_sat_en En2_eq_dec JT x0 fM r0 Hrow0)
    as Hx0.
  (* ---- D's and Delta_M(J)'s labelled nulls ---- *)
  assert (Hsks : Spec.base_instance.inst_sks
                   (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))
                 = Spec.base_talg.talg_sks YA).
  { pose proof Hdelta as HD. unfold Spec.delta_inst.delta_inst in HD.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HD) as [rows [Er0 H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e7 [E7 H3]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e9 [E9 H4]].
    cbv beta zeta in H4. injection H4 as H4. rewrite <- H4. reflexivity. }
  assert (HsksJ : Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)
                 = Spec.base_talg.talg_sks JA).
  { pose proof HDJ as HD. unfold Spec.delta_inst.delta_inst in HD.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HD) as [rows [Er0 H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e7 [E7 H3]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e9 [E9 H4]].
    cbv beta zeta in H4. injection H4 as H4. rewrite <- H4. reflexivity. }
  (* ---- the leaves: T and f agree at y.b (as in pun6a_core_proof) ---- *)
  assert (LeafA : forall p e0 yY yJ b u,
    Spec.delta_inst_valid.path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) fM p
      = Some e0 ->
    Spec.delta_inst_valid.tables_path Fk2_eq_dec (Spec.pi_inst.pp_ytab P) p x = Some yY ->
    Spec.delta_inst_valid.tables_path Fk2_eq_dec JT p x0 = Some yJ ->
    (exists ty0, In (inr (yY, b), ty0) (Spec.base_talg.talg_sks YA)) ->
    Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec)
      f (inr (yJ, b)) = Some u ->
    Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
      T (inr (yY, b)) = Some u).
  { intros p e0 yY yJ b0 u Hpe HpY HpJ [ty0 Hin0] Hu.
    rewrite <- Hsks in Hin0.
    destruct (Proofs.eval_query_read.has_first
                (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) _ _ _ Hin0) as [ty1 Hm].
    destruct (HTS yY b0 ty1 Hm)
      as (e2 & w2 & u2' & x2 & rx2 & u2 & HyYr & Hw2 & Hgr2 & Hx2 & Hrx2 & Heq2 & _
          & Hfu2 & HTu2).
    enough (Ex2 : yJ = x2).
    { subst x2. rewrite Hfu2 in Hu. injection Hu as <-. exact HTu2. }
    destruct (Proofs.pi_universal_nodup_yon1.pyo_yrow_paths java_tys obj_test cls_enum
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
                o t P yY e2 w2 Hpinst Hpart HyYr) as (p2 & Ew2 & _).
    assert (Eu'2 : u2' = Spec.pi_repr.fk_path p2 (Spec.base_term.t_gen g)).
    { rewrite Ew2 in Hgr2.
      rewrite (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (Spec.base_term.t_gen g) p2
                 (Spec.base_term.t_gen tt) (Spec.base_term.t_gen g) eq_refl) in Hgr2.
      injection Hgr2 as <-. reflexivity. }
    assert (Ob'2 : Spec.base_collage.term_objs u2' = []).
    { rewrite Eu'2, Proofs.pi_universal_nodup_s07.pun_s07_objs_path. reflexivity. }
    assert (HpeF : Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec
                     (Spec.base_mapping.map_dst M) fM p = Some e0).
    { rewrite <- Proofs.pi_universal_nodup_s06_fkeqs.fk6_path_end. exact Hpe. }
    assert (Hpu'' : Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP
                      (Spec.pi_repr.fk_path p u') e0).
    { eapply Proofs.pi_universal_nodup_yon1.pyo_path_fk_path; [exact Hpu'|exact HpeF]. }
    assert (He'' : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
                    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP e0
                    (Spec.pi_repr.fk_path p u')).
    { eapply Proofs.pi_universal_nodup_yon1.pyo_path_en; [exact HschJ|exact Hpu'']. }
    destruct (HC e0 _ He'') as (z0 & rz & Hnfz & Hrowz & Hprovz).
    rewrite (Proofs.pi_universal_nodup_s06_fkeqs.fk6_sat_nf_path Fk2_eq_dec GenJ_eq_dec JT
               p u' x0 yJ Hnf0 HpJ) in Hnfz.
    injection Hnfz as <-.
    assert (Hqz : Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
                    Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                    En2_eq_dec JP [] (Spec.pi_repr.fk_path p u') rz).
    { eapply Proofs.pi_universal_nodup_yon1.pyo_provable_eq_with. exact Hprovz. }
    assert (Hend : Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec
                     (Spec.base_mapping.map_dst M) t (p0 ++ p) = Some e0)
      by exact (Proofs.pi_universal_nodup_s06_fkeqs.fk6_path_end_app En2_eq_dec Fk2_eq_dec
                  _ p0 p t fM e0 Hp0end HpeF).
    assert (Hnf2 : Spec.base_talg.talg_nf Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                     (Spec.pi_inst.pp_ytab P)
                     (Spec.pi_repr.fk_path (p0 ++ p)
                        (@Spec.base_term.t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt))
                   = Some yY).
    { rewrite Proofs.pi_universal_nodup_s06_fkeqs.fk6_fk_path_app, <- Ew.
      exact (Proofs.pi_universal_nodup_s06_fkeqs.fk6_talg_nf_path Fk2_eq_dec
               Spec.pi_inst.pi_unit_eq_dec _ p q x yY Hnfq HpY). }
    destruct (Proofs.pi_universal_nodup_yon2.pun_yon_nf_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size
                M IP o dJ fuelJ JP JT JA DJ (Spec.base_term.t_gen g) t P (p0 ++ p) e0 yY w2
                Hpi HJ Hpg Hpart Hend Hnf2 Hw2) as (u1 & u3 & G1 & G2 & Heq12).
    rewrite Proofs.pi_universal_nodup_s06_fkeqs.fk6_fk_path_app in G1.
    rewrite (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (Spec.base_term.t_gen g) p
               _ _ (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path (Spec.base_term.t_gen g) p0
                      (Spec.base_term.t_gen tt) (Spec.base_term.t_gen g) eq_refl)) in G1.
    injection G1 as <-.
    rewrite Hgr2 in G2. injection G2 as <-.
    assert (Ob'' : Spec.base_collage.term_objs (Spec.pi_repr.fk_path p u') = []).
    { rewrite Proofs.pi_universal_nodup_s07.pun_s07_objs_path. exact Ob'. }
    exact (Y3 yJ x2 e0 e2 rz rx2 Hrowz Hx2
      (EqT rz (Spec.pi_repr.fk_path p u') rx2 Ob'' (EqS _ rz Hqz)
         (EqT _ u2' rx2 Ob'2 Heq12 Heq2))). }
  (* ---- the leaves, with f's image and its type ---- *)
  assert (HswI : Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_instance.inst_sch IP)).
  { rewrite HschI. exact HswS. }
  assert (Leaf2 : forall p e0 yY yJ b0 ty,
    Spec.delta_inst_valid.path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) fM p
      = Some e0 ->
    Spec.delta_inst_valid.tables_path Fk2_eq_dec (Spec.pi_inst.pp_ytab P) p x = Some yY ->
    Spec.delta_inst_valid.tables_path Fk2_eq_dec JT p x0 = Some yJ ->
    Spec.base_term_type.maps_to (Spec.base_schema.sch_atts (Spec.base_mapping.map_dst M))
      b0 (e0, ty) ->
    exists u,
      Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec)
        f (inr (yJ, b0)) = Some u
      /\ Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
           T (inr (yY, b0)) = Some u
      /\ Spec.base_term_type.has_sort obj_test
           (Spec.base_instance_check.ic_decls java_tys IP) [] []
           u (Spec.base_term_type.s_ty ty)).
  { intros p e0 yY yJ b0 ty Hpe HpY HpJ Hm.
    pose proof (Proofs.base_term_type.maps_to_in _ _ _ Hm) as Hin.
    pose proof HswD as (_ & _ & _ & HattD & _).
    pose proof (proj2 (HattD b0 e0 ty Hin)) as He0.
    pose proof (Proofs.base_saturate_correct.key_first _ _ Att2_eq_dec _ _ _
                  (Proofs.delta_comp_nested_finishes.dcn_kl_maps_to Att2_eq_dec _ _ _ Hm))
      as Hfk.
    destruct (Proofs.delta_inst_valid.tables_path_lands En2_eq_dec Fk2_eq_dec
                Spec.pi_inst.pi_unit_eq_dec _ dY fuel _ _ HSYi p fM e0 x Hx Hpe)
      as (yY' & HpY' & HyY).
    rewrite HpY in HpY'. injection HpY' as <-.
    assert (HpeJ : Spec.delta_inst_valid.path_end En2_eq_dec Fk2_eq_dec
                     (Spec.base_instance.inst_sch JP) fM p = Some e0).
    { rewrite HschJ. exact Hpe. }
    destruct (Proofs.delta_inst_valid.tables_path_lands En2_eq_dec Fk2_eq_dec
                GenJ_eq_dec _ dJ fuelJ _ _ HSJ p fM e0 x0 Hx0 HpeJ)
      as (yJ' & HpJ' & HyJ).
    rewrite HpJ in HpJ'. injection HpJ' as <-.
    pose proof (Proofs.base_talg.talg_of_att_gens_proof _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
                  _ _ _ _ e0 yY b0 ty Htalg He0 HyY Hfk) as HinY.
    pose proof (Proofs.base_talg.talg_of_att_gens_proof _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                  _ _ _ _ e0 yJ b0 ty HJA He0 HyJ Hfk) as HinJ.
    pose proof (Proofs.delta_null_types.dnt_talg_sks V_eq_dec Ty_eq_dec En2_eq_dec
                  Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                  _ _ _ _ HJA) as EJ.
    pose proof HinJ as HinJ'. rewrite <- HsksJ in HinJ'.
    destruct (Proofs.eval_query_read.has_first
                (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) _ _ _ HinJ')
      as [ty1 HmJ].
    assert (Ety1 : ty1 = ty).
    { pose proof (Proofs.base_term_type.maps_to_in _ _ _ HmJ) as Hin1.
      rewrite HsksJ, EJ in Hin1. rewrite EJ in HinJ.
      exact (Proofs.pi_types.talg_gens_keys En2_eq_dec Att2_eq_dec SkJ_eq_dec _ _ _
               _ _ _ Hin1 HinJ). }
    subst ty1.
    pose proof Hf as (_ & _ & _ & Hfsk & _).
    destruct (Hfsk _ _ HmJ) as (u & Hu & Hus).
    exists u. split; [exact Hu|]. split.
    - exact (LeafA p e0 yY yJ b0 u Hpe HpY HpJ (ex_intro _ ty HinY) Hu).
    - exact (Proofs.sort_with_check_agree.swc_sort_with_has_sort java_tys obj_test
        V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec IP [] u (inl ty) HswI HIwf (fun p Hp => False_ind _ Hp) Hus). }
  (* ---- the equation at the J row x0 ---- *)
  destruct (p7_talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              GenJ_eq_dec SkJ_eq_dec Obj_eq_dec _ _ _ _ se x0 r0 HJA Hse Hs Hx0 Hrepr0)
    as (aJ & bJ & HaJ & HbJ & Hor).
  (* ---- the two sides have one type ---- *)
  pose proof HswD as (_ & _ & _ & _ & _ & HeqD).
  destruct (HeqD se Hse) as (_ & s0 & Hl & Hr).
  unfold Spec.base_schema_check.sch_has_sort, Spec.base_schema_check.eq_ctxt,
    Spec.base_schema_check.eq_ctxe in Hl, Hr.
  destruct s0 as [ty|e'].
  2:{ exfalso. clear - Hs Hl.
      destruct (Spec.base_schema.sch_eq_lhs se) eqn:El; cbn in Hs;
        try discriminate Hs; try (inversion Hl; fail);
        match goal with e : Empty_set |- _ => destruct e end. }
  assert (Hsig : Spec.base_term_type.td_sig (Spec.base_instance_check.ic_decls java_tys IP)
                 = Spec.base_typeside.ts_sig
                     (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M))).
  { unfold Spec.base_instance_check.ic_decls. cbn [Spec.base_term_type.td_sig].
    rewrite HschI, Hts. reflexivity. }
  pose proof (p7_D V_eq_dec En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec GenJ_eq_dec
                (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
                (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec)
                java_tys obj_test (Spec.base_mapping.map_dst M) (Spec.base_schema.sch_eq_var se)
                fM (Spec.pi_inst.pp_ytab P) JT T f q r0 x x0 Hnfq Hnfr0
                (Spec.base_instance_check.ic_decls java_tys IP) Hsig eq_refl Leaf2) as HD.
  assert (KEY : forall eaJ ebJ,
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj aJ
      = Spec.delta_inst.dl_ok eaJ ->
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj bJ
      = Spec.delta_inst.dl_ok ebJ ->
    (eaJ = ebJ \/ In (Spec.base_instance.Build_inst_eq eaJ ebJ)
                    (Spec.base_instance.inst_eqs (Spec.delta_inst.dlo_pres DJ))) ->
    exists l r1, Spec.base_transform_check.tfc_images (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                   (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) T
                   (@Spec.base_instance.Build_inst_eq V Ty Sym Fk1 Att1
                      (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2)
                      Obj ea eb) l r1
      /\ Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP l r1).
  { intros eaJ ebJ HeaJ HebJ Hor2.
    destruct (HD _ ty Hl a aJ ea eaJ Ha HaJ Ea HeaJ) as (zA & HzA1 & HzA2 & HzA3).
    destruct (HD _ ty Hr b bJ eb ebJ Hb HbJ Eb HebJ) as (zB & HzB1 & HzB2 & HzB3).
    exists zA, zB. split.
    { split; cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs];
        unfold Spec.base_transform_check.tfc_trans; assumption. }
    destruct Hor2 as [<-|Hin3].
    - rewrite HzA1 in HzB1. injection HzB1 as <-.
      assert (Ety : Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec Ty_eq_dec
                      En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T zA
                    = Spec.base_term_type.type_ok
                        (Spec.sort_with_check_agree.sws_sort (inl ty))).
      { unfold Spec.base_transform_check.tfc_dst_type, Spec.base_transform_shape.tsh_type.
        cbn [Spec.sort_with_check_agree.sws_sort].
        apply Proofs.base_term_type.term_type_correct_proof.
        unfold Spec.base_transform_shape.tsh_decls. rewrite HTd. exact HzA3. }
      pose proof (Proofs.check_sort_to_sort_of.check_sort_to_sort_with_proof
                    _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec
                    Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                    T [] _ _ Ety) as Hsort.
      rewrite HTd in Hsort.
      exists []. split; [intros p []|].
      exact (Proofs.pi_universal_nodup_base.pun_refl_of_sort java_tys obj_test
               V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
               Sk_eq_dec Obj_eq_dec En1_eq_dec IP [] _ _ Hsort).
    - pose proof Hf as (Hfs & _ & _ & _ & Hresp).
      assert (Hin4 : In (Spec.base_instance.Build_inst_eq eaJ ebJ)
                        (Spec.base_instance.inst_eqs (Spec.base_transform.tf_src f))).
      { rewrite Hfs. exact Hin3. }
      destruct (Hresp _ Hin4) as (l & r & [Hl' Hr'] & Hlr).
      cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs] in Hl', Hr'.
      unfold Spec.base_transform_check.tfc_trans in Hl', Hr'.
      rewrite HzA1 in Hl'. rewrite HzB1 in Hr'.
      injection Hl' as <-. injection Hr' as <-. exact Hlr. }
  destruct Hor as [Eq|Hin2].
  - unfold Spec.base_talg.talg_term_eqb in Eq.
    apply Proofs.base_term.term_eqb_correct_proof in Eq. subst bJ.
    destruct (p7_E (En1:=En1) (Fk1:=Fk1) (Att1:=Att1) V_eq_dec Fk2_eq_dec GenJ_eq_dec
                java_tys obj_test (Spec.base_mapping.map_dst M) (Spec.base_schema.sch_eq_var se)
                fM JT r0 _ ty Hl aJ HaJ) as [eaJ HeaJ].
    exact (KEY eaJ eaJ HeaJ HeaJ (or_introl eq_refl)).
  - destruct (Proofs.pi_universal_nodup_s10_ty.s10t_delta_talg_eq
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                M JT JA DJ _ _ HDJ Hin2) as (x1 & y1 & Ex1 & Ey1 & Hxy).
    exact (KEY x1 y1 Ex1 Ey1 Hxy).
Qed.

Print Assumptions pun6t_core_sch_proof.
