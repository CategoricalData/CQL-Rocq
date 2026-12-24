(* Gap E of piece delta-pres-shift-eqs:
   dpse_gap_eqs of Proofs/delta_pres_shift_eqs_reduce.v.

   dpse_gap_eqs_proof is closed with Qed; Print Assumptions at the end
   reports "Closed under the global context". Nothing Admitted, no axioms.

   Layout:
   1. ge_assoc_in, ge_omap_lookup: list facts.
   2. Section Tr: ge_transport (a well-sorted source term, empty
      declarations, goes under h to a term of the same sort in the
      target with js declared; copied from gap_cong's GEN block),
      ge_restrict (values on Dm's equations need no declaring),
      ge_img (both sides of a well-sorted equation of tf_src h have
      images of its sort). Section Ax: ge_ax (an equation of P, both
      sides of one sort, is provable by pv_ax), ge_src_gen.
   3. Section Inst: ge_cls (Delta's equations are trivial, fk, att or
      type-algebra ones), ge_fk_fwd, ge_att_fwd (recover D's fk / att
      equations at a row).
   4. dpse_gap_eqs_proof: classify e; trivial -> pv_refl; fk -> D1 +
      ge_fk_fwd + ge_ax; att -> D2, then pv_symm or pv_trans through
      D's att equation (sort of its right side from prov_ws);
      type algebra -> D3. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_transform
  Spec.base_saturate_correct Spec.pi_inst Spec.prov_eq_cong_declared
  Spec.delta_inst.
From CqlCoq Require Spec.base_talg Spec.base_mapping Spec.base_saturate
  Spec.base_schema Spec.delta_pres_shift_eqs Spec.pi_fk_path_comp.
From CqlCoq Require Proofs.delta_pres_shift_eqs_gap_struct Proofs.base_term
  Proofs.prov_eq_transform_cong Proofs.delta_inst_valid
  Proofs.delta_pres_shift_eqs_gap_vals Proofs.delta_pres_shift_eqs_reduce
  Proofs.delta_pres_shift_eqs_reduce2 Proofs.map_trans_respects_tables
  Proofs.declare_monotone Proofs.delta_pres_obs_eqs Proofs.ytab_nf_compose_b
  Proofs.delta_pres_shift_eqs_row Proofs.base_decide_sound.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Part 1. Generic list facts.                                         *)
(* ------------------------------------------------------------------ *)

Lemma ge_assoc_in {K X : Type} (kd : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  assoc_lookup kd k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k0 v0] l IH]; cbn [assoc_lookup]; [discriminate|].
  destruct (kd k k0) as [->|N].
  - intro E. injection E as <-. left. reflexivity.
  - intro E. right. apply IH, E.
Qed.

Lemma ge_omap_lookup {K A B : Type} (kd : forall x y : K, {x = y} + {x <> y})
    (f : A -> option (K * B)) :
  forall l gs k u,
    Spec.pi_fk_path_comp.pfc_omap f l = Some gs ->
    assoc_lookup kd k gs = Some u ->
    exists p, In p l /\ f p = Some (k, u).
Proof.
  intro l. induction l as [|a l IH]; intros gs k u Hl Hk.
  - cbn in Hl. injection Hl as <-. discriminate Hk.
  - cbn [Spec.pi_fk_path_comp.pfc_omap] in Hl.
    destruct (f a) as [[k0 b0]|] eqn:Ea; [|discriminate Hl].
    destruct (Spec.pi_fk_path_comp.pfc_omap f l) as [gs'|] eqn:El; [|discriminate Hl].
    injection Hl as <-. cbn [assoc_lookup] in Hk.
    destruct (kd k k0) as [->|N].
    + injection Hk as <-. exists a. split; [left; reflexivity|exact Ea].
    + destruct (IH gs' k u eq_refl Hk) as [p [Hp Fp]].
      exists p. split; [right; exact Hp|exact Fp].
Qed.

(* ------------------------------------------------------------------ *)
(* Part 2. Images of well-sorted equation sides, and pv_ax.            *)
(* ------------------------------------------------------------------ *)

Section Tr.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable En_eq_dec   : forall x y : En,   {x = y} + {x <> y}.

  Local Abbreviation so1 := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation so2 := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation pv2 := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation app := (tf_apply Gen1_eq_dec Sk1_eq_dec).

  (* The values of an equation of P lie on P's collage equations. *)
  Lemma ge_eq_objs (P : inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj) e p :
    In e (inst_eqs P) ->
    In p (term_objs (ieq_lhs e)) \/ In p (term_objs (ieq_rhs e)) ->
    In p (Proofs.map_trans_respects_tables.col_objs (inst_collage P)).
  Proof.
    intros He Hp. unfold Proofs.map_trans_respects_tables.col_objs.
    apply in_flat_map. exists (inst_eq_to_col e). split.
    - unfold inst_collage. cbv zeta. cbn [col_eqs].
      apply in_or_app. right. apply in_map. exact He.
    - cbn [inst_eq_to_col ceq_lhs ceq_rhs]. apply in_or_app. exact Hp.
  Qed.

  Lemma ge_restrict (P : inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj) js' t s :
    (forall p, In p (term_objs t) ->
       In p (Proofs.map_trans_respects_tables.col_objs (inst_collage P))) ->
    so1 (col_theory (pi_declare (inst_collage P) js')) [] t = Some s ->
    so1 (col_theory (pi_declare (inst_collage P) [])) [] t = Some s.
  Proof.
    intros Ho H.
    exact (Proofs.map_trans_respects_tables.ks_wv_restrict
             (inst_collage P) js' [] [] t s H (fun p Hp => or_introl (Ho p Hp))).
  Qed.

  Variable js : list (Obj * Ty).
  Variable h : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.

  Local Abbreviation th1 L := (col_theory (pi_declare (inst_collage (tf_src h)) L)).
  Local Abbreviation th2 L := (col_theory (pi_declare (inst_collage (tf_dst h)) L)).

  Hypothesis Hcov : @Proofs.delta_pres_shift_eqs_reduce2.dpse_vals_cover
    V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj js (tf_src h) (tf_dst h).
  Hypothesis Hsch : inst_sch (tf_src h) = inst_sch (tf_dst h).
  Hypothesis Hg : Proofs.delta_pres_shift_eqs_reduce.dpse_wv_gens V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
    En_eq_dec js h.
  Hypothesis Hk : Proofs.delta_pres_shift_eqs_reduce.dpse_wv_sks V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
    En_eq_dec js h.

  Lemma ge_transport : forall t s0,
    so1 (th1 []) [] t = Some s0 ->
    exists u, app h t = inl u /\ so2 (th2 js) [] u = Some s0.
  Proof.
    intros t s0 E.
    refine (Proofs.prov_eq_transform_cong.transport h
              (kb_syms_of (pi_declare (inst_collage (tf_src h)) []))
              (kb_syms_of (pi_declare (inst_collage (tf_dst h)) js))
              _ t [] s0 E).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - intro f. rewrite !Proofs.prov_eq_transform_cong.lk_syms_sym.
      cbn. rewrite Hsch. reflexivity.
    - intro k. rewrite !Proofs.prov_eq_transform_cong.lk_syms_fk.
      cbn. rewrite Hsch. reflexivity.
    - intro a0. rewrite !Proofs.prov_eq_transform_cong.lk_syms_att.
      cbn. rewrite Hsch. reflexivity.
    - intros o ty e El.
      destruct (Proofs.map_trans_respects_tables.lk_obj_out
                  (pi_declare (inst_collage (tf_src h)) []) o ty e El) as [-> Hin].
      apply (Proofs.map_trans_respects_tables.lk_obj_in
               (pi_declare (inst_collage (tf_dst h)) js)).
      apply (proj2 (Proofs.map_trans_respects_tables.colobjs_wv
                      (inst_collage (tf_dst h)) js (o, ty))).
      apply (proj1 (Proofs.map_trans_respects_tables.colobjs_wv
                      (inst_collage (tf_src h)) [] (o, ty))) in Hin.
      destruct Hin as [Hin|[]].
      destruct (Hcov (o, ty) Hin) as [H|H]; [right; exact H | left; exact H].
    - intros g ss r El. rewrite Proofs.prov_eq_transform_cong.lk_syms_gen in El.
      destruct (assoc_lookup Gen1_eq_dec g
                  (col_gens (pi_declare (inst_collage (tf_src h)) []))) as [en|] eqn:E1;
        [|discriminate El].
      cbn in El. injection El as <- <-.
      change (assoc_lookup Gen1_eq_dec g (inst_gens (tf_src h)) = Some en) in E1.
      destruct (Hg g en (Proofs.prov_eq_transform_cong.assoc_maps_to _ _ _ _ E1))
        as [u [Hu Ku]].
      split; [reflexivity|]. exists u. split; [exact Hu|].
      unfold pcd_sort, pcd_th_dst in Ku.
      rewrite Proofs.declare_monotone.dm_pd_dec in Ku. exact Ku.
    - intros g ss r El. rewrite Proofs.prov_eq_transform_cong.lk_syms_sk in El.
      destruct (assoc_lookup Sk1_eq_dec g
                  (col_sks (pi_declare (inst_collage (tf_src h)) []))) as [ty|] eqn:E1;
        [|discriminate El].
      cbn in El. injection El as <- <-.
      change (assoc_lookup Sk1_eq_dec g (inst_sks (tf_src h)) = Some ty) in E1.
      destruct (Hk g ty (Proofs.prov_eq_transform_cong.assoc_maps_to _ _ _ _ E1))
        as [u [Hu Ku]].
      split; [reflexivity|]. exists u. split; [exact Hu|].
      unfold pcd_sort, pcd_th_dst in Ku.
      rewrite Proofs.declare_monotone.dm_pd_dec in Ku. exact Ku.
  Qed.

  Lemma ge_img e js' s :
    In e (inst_eqs (tf_src h)) ->
    so1 (th1 js') [] (ieq_lhs e) = Some s ->
    so1 (th1 js') [] (ieq_rhs e) = Some s ->
    exists l r, app h (ieq_lhs e) = inl l /\ app h (ieq_rhs e) = inl r /\
      so2 (th2 js) [] l = Some s /\ so2 (th2 js) [] r = Some s.
  Proof.
    intros He Sl Sr.
    apply ge_restrict in Sl; [|intros p Hp; apply (ge_eq_objs _ e p He); left; exact Hp].
    apply ge_restrict in Sr; [|intros p Hp; apply (ge_eq_objs _ e p He); right; exact Hp].
    destruct (ge_transport _ _ Sl) as [l [El Kl]].
    destruct (ge_transport _ _ Sr) as [r [Er Kr]].
    exists l, r. repeat split; assumption.
  Qed.

End Tr.

Section Ax.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable En_eq_dec   : forall x y : En,   {x = y} + {x <> y}.

  Local Abbreviation so := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation pv := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma ge_ax (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) js e s :
    In e (inst_eqs P) ->
    so (col_theory (pi_declare (inst_collage P) js)) [] (ieq_lhs e) = Some s ->
    so (col_theory (pi_declare (inst_collage P) js)) [] (ieq_rhs e) = Some s ->
    pv (col_theory (pi_declare (inst_collage P) js)) [] (ieq_lhs e) (ieq_rhs e).
  Proof.
    intros He Sl Sr.
    apply pv_ax with (s := s); [| intros x s' [] | exact Sl | exact Sr].
    cbn [col_theory col_to_kb kb_eqs pi_declare inst_collage col_eqs].
    rewrite !map_app, !in_app_iff. left; right.
    apply in_map_iff. exists (inst_eq_to_col e). split; [reflexivity|].
    apply in_map. exact He.
  Qed.

  (* The sort of a generator in a source theory. *)
  Lemma ge_src_gen (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) js g s :
    so (col_theory (pi_declare (inst_collage P) js)) [] (t_gen g) = Some s ->
    exists en, assoc_lookup Gen_eq_dec g (inst_gens P) = Some en /\ s = inr en.
  Proof.
    intro H. unfold sort_of in H.
    cbn [col_theory col_to_kb kb_syms kb_sort] in H.
    rewrite Proofs.delta_pres_shift_eqs_gap_struct.gs_sl_gen in H.
    change (col_gens (pi_declare (inst_collage P) js)) with (inst_gens P) in H.
    destruct (assoc_lookup Gen_eq_dec g (inst_gens P)) as [en|] eqn:E;
      [|discriminate H].
    cbn in H. injection H as <-. exists en. split; [reflexivity|reflexivity].
  Qed.
End Ax.

(* ------------------------------------------------------------------ *)
(* Part 3. Delta's equations: classification and recovery.            *)
(* ------------------------------------------------------------------ *)

Section Inst.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation TM1 := (term V Ty Sym Fk1 Att1 (delta_row En1)
                               (Spec.base_talg.talg_gen Sk Att2) Obj).
  Local Abbreviation EQIF := (delta_eq_if V Ty Sym En1 Fk1 Att1 Att2 Sk Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       Att2_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation DI := (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation DFK := (delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Fk1_eq_dec Fk2_eq_dec).
  Local Abbreviation DATT := (delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
  Local Abbreviation EMB := (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation BIE := (@Build_inst_eq V Ty Sym Fk1 Att1 (delta_row En1)
                               (Spec.base_talg.talg_gen Sk Att2) Obj).

  Lemma ge_eq_if_neq (l r : TM1) : l <> r -> In (BIE l r) (EQIF l r).
  Proof.
    intro N. unfold delta_eq_if.
    destruct (delta_term_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r) eqn:E.
    - unfold delta_term_eqb in E.
      apply (proj1 (Proofs.base_term.term_eqb_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r))
        in E.
      contradiction.
    - left. reflexivity.
  Qed.

  Lemma ge_eq_if_cases' (l r : TM1) : l = r \/ In (BIE l r) (EQIF l r).
  Proof.
    unfold delta_eq_if.
    destruct (delta_term_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r) eqn:E.
    - left. unfold delta_term_eqb in E.
      exact (proj1 (Proofs.base_term.term_eqb_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r) E).
    - right. left. reflexivity.
  Qed.

  Lemma ge_cls M J A out ie :
    DI M J A = dl_ok out ->
    In ie (inst_eqs (dlo_pres out)) ->
    ieq_lhs ie = ieq_rhs ie
    \/ (exists r en k e2 r',
          In (r, en) (dlo_rows out) /\
          In (k, e2) (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                        (Spec.base_mapping.map_src M) en) /\
          DFK M J k r = dl_ok r' /\
          ie = BIE (t_fk k (t_gen r)) (t_gen r'))
    \/ (exists r en att ty v em,
          In (r, en) (dlo_rows out) /\
          In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                          (Spec.base_mapping.map_src M) en) /\
          DATT M J A att r = dl_ok v /\
          EMB v = dl_ok em /\
          ie = BIE (t_att att (t_gen r)) em)
    \/ (exists a b ea eb,
          In (a, b) (Spec.base_talg.talg_eqs A) /\
          EMB a = dl_ok ea /\ EMB b = dl_ok eb /\
          ie = BIE ea eb).
  Proof.
    intros H Hie. unfold delta_inst in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [rows [Er H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e1 [E1 H3]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e9 [E2 H4]].
    cbv beta zeta in H4. injection H4 as <-.
    cbn [dlo_pres dlo_rows inst_eqs] in Hie |- *.
    destruct (in_app_or _ _ _ Hie) as [Hg|Hie2].
    { apply in_flat_map in Hg. destruct Hg as [q [_ Hq]].
      cbv beta in Hq.
      apply Proofs.delta_pres_shift_eqs_gap_vals.dgv_eq_if_in in Hq. subst ie.
      left. reflexivity. }
    destruct (in_app_or _ _ _ Hie2) as [Hrw|Hie3].
    { apply in_flat_map in Hrw. destruct Hrw as [d [Hd Hied]].
      destruct (Proofs.delta_pres_shift_eqs_gap_vals.dgv_dl_map_inv _ _ _ _ Ed Hd)
        as [[r en] [Hre Erd]].
      cbn [fst snd] in Erd. unfold delta_row_data in Erd.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Erd) as [fks [Efk R1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ R1) as [atts [Eat R2]].
      cbv beta zeta in R2. injection R2 as <-. cbn [snd] in Hied.
      destruct (in_app_or _ _ _ Hied) as [Hf|Ha].
      - apply in_flat_map in Hf. destruct Hf as [q [Hq Hqi]].
        cbv beta in Hqi.
        apply Proofs.delta_pres_shift_eqs_gap_vals.dgv_eq_if_in in Hqi. subst ie.
        destruct (Proofs.delta_pres_shift_eqs_gap_vals.dgv_dl_map_inv _ _ _ _ Efk Hq)
          as [[k e7] [Hk Eq]].
        cbn [fst] in Eq.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eq) as [y [Ey Q1]].
        injection Q1 as <-. cbn [fst snd].
        right; left. exists r, en, k, e7, y.
        split; [exact Hre|]. split; [exact Hk|]. split; [exact Ey|reflexivity].
      - apply in_flat_map in Ha. destruct Ha as [q [Hq Hqi]].
        cbv beta in Hqi.
        apply Proofs.delta_pres_shift_eqs_gap_vals.dgv_eq_if_in in Hqi. subst ie.
        destruct (Proofs.delta_pres_shift_eqs_gap_vals.dgv_dl_map_inv _ _ _ _ Eat Hq)
          as [[att ty] [Hat Eq]].
        cbn [fst] in Eq.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eq) as [v [Ev Q1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Q1) as [e [Ee Q2]].
        injection Q2 as <-. cbn [fst snd].
        right; right; left. exists r, en, att, ty, v, e.
        split; [exact Hre|]. split; [exact Hat|]. split; [exact Ev|].
        split; [exact Ee|reflexivity]. }
    destruct (in_app_or _ _ _ Hie3) as [Hc|Hc]; apply in_concat in Hc;
      destruct Hc as [l1 [Hl1 Hie4]].
    - destruct (Proofs.delta_pres_shift_eqs_gap_vals.dgv_dl_map_inv _ _ _ _ E1 Hl1)
        as [[a b] [Hab Eab]].
      cbn [fst snd] in Eab.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eab) as [a' [Ea Q1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Q1) as [b' [Eb Q2]].
      injection Q2 as <-.
      apply Proofs.delta_pres_shift_eqs_gap_vals.dgv_eq_if_in in Hie4. subst ie.
      right; right; right. exists a, b, a', b'.
      split; [exact Hab|]. split; [exact Ea|]. split; [exact Eb|reflexivity].
    - destruct (Proofs.delta_pres_shift_eqs_gap_vals.dgv_dl_map_inv _ _ _ _ E2 Hl1)
        as [[s ty] [_ Es]].
      cbn [fst snd] in Es.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Es) as [a' [Ea Q1]].
      injection Q1 as <-.
      apply Proofs.delta_pres_shift_eqs_gap_vals.dgv_eq_if_in in Hie4. subst ie.
      cbn in Ea. injection Ea as <-. left. reflexivity.
  Qed.

  Lemma ge_fk_fwd M J A out r en k e2 r' :
    DI M J A = dl_ok out ->
    In (r, en) (dlo_rows out) ->
    In (k, e2) (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                  (Spec.base_mapping.map_src M) en) ->
    DFK M J k r = dl_ok r' ->
    In (BIE (t_fk k (t_gen r)) (t_gen r')) (inst_eqs (dlo_pres out)).
  Proof.
    intros H Hr Hk Ek. unfold delta_inst in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [rows [Er H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e1 [E1 H3]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e3 [E3 H4]].
    cbv beta zeta in H4. injection H4 as <-.
    cbn [dlo_pres dlo_rows inst_eqs] in Hr |- *.
    destruct (Proofs.delta_pres_obs_eqs.dpo_dl_map_in _ _ _ (r, en) Ed Hr) as [d [Ed1 Hd]].
    cbn [fst snd] in Ed1. unfold delta_row_data in Ed1.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ed1) as [fks [Efk R1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ R1) as [atts [Eat R2]].
    cbv beta zeta in R2. injection R2 as <-.
    destruct (Proofs.delta_pres_obs_eqs.dpo_dl_map_in _ _ _ (k, e2) Efk Hk) as [q [Eq Hq]].
    cbn [fst] in Eq. rewrite Ek in Eq. cbn in Eq. injection Eq as <-.
    apply in_or_app. right. apply in_or_app. left.
    apply in_flat_map. eexists. split; [exact Hd|]. cbn [snd].
    apply in_or_app. left. apply in_flat_map. exists (k, r').
    split; [exact Hq|]. cbn [fst snd].
    apply ge_eq_if_neq. discriminate.
  Qed.

  Lemma ge_att_fwd M J A out r en att ty :
    DI M J A = dl_ok out ->
    In (r, en) (dlo_rows out) ->
    In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                    (Spec.base_mapping.map_src M) en) ->
    exists v e, DATT M J A att r = dl_ok v /\ EMB v = dl_ok e /\
      (t_att att (t_gen r) = e \/
       In (BIE (t_att att (t_gen r)) e) (inst_eqs (dlo_pres out))).
  Proof.
    intros H Hr Hat. unfold delta_inst in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [rows [Er H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e1 [E1 H3]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e3 [E3 H4]].
    cbv beta zeta in H4. injection H4 as <-.
    cbn [dlo_pres dlo_rows inst_eqs] in Hr |- *.
    destruct (Proofs.delta_pres_obs_eqs.dpo_dl_map_in _ _ _ (r, en) Ed Hr) as [d [Ed1 Hd]].
    cbn [fst snd] in Ed1. unfold delta_row_data in Ed1.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ed1) as [fks [Efk R1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ R1) as [atts [Eat R2]].
    cbv beta zeta in R2. injection R2 as <-.
    destruct (Proofs.delta_pres_obs_eqs.dpo_dl_map_in _ _ _ (att, ty) Eat Hat) as [q [Eq Hq]].
    cbn [fst] in Eq.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eq) as [v [Ev Q1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Q1) as [e [Ee Q2]].
    injection Q2 as <-.
    exists v, e. split; [exact Ev|]. split; [exact Ee|].
    destruct (ge_eq_if_cases' (t_att att (t_gen r)) e) as [Q|Q]; [left; exact Q|right].
    apply in_or_app. right. apply in_or_app. left.
    apply in_flat_map. eexists. split; [exact Hd|]. cbn [snd].
    apply in_or_app. right. apply in_flat_map. exists ((att, v), e).
    split; [exact Hq|]. cbn [fst snd]. exact Q.
  Qed.
End Inst.

(* ------------------------------------------------------------------ *)
(* Part 4. The gap.                                                    *)
(* ------------------------------------------------------------------ *)

Lemma dpse_gap_eqs_proof : Proofs.delta_pres_shift_eqs_reduce.dpse_gap_eqs.
Proof.
  unfold Proofs.delta_pres_shift_eqs_reduce.dpse_gap_eqs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm D1 D2 D3 Hh h Eh.
  pose proof (Proofs.delta_pres_shift_eqs_gap_vals.dpse_gap_vals_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
                YT YTm YA YAm DO DOm Hh) as Hcov.
  destruct (Proofs.delta_pres_shift_eqs_gap_struct.dpse_gap_gens_sks_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
                YT YTm YA YAm DO DOm Hh h Eh) as [HG HK].
  specialize (D1 Hh). specialize (D2 Hh h Eh). specialize (D3 Hh h Eh).
  pose proof Hh as Hh'.
  destruct Hh' as (Hwf & Hts & HT & HA & HD & HTm & HAm & HDm & Hans & Hansm & Hks).
  pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                En2_eq_dec dY fuel _ t YT HT Hans) as SP.
  pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                En2_eq_dec dY fuel _ tm YTm HTm Hansm) as SPm.
  rewrite Proofs.ytab_nf_compose_b.yb_pend in Hks.
  (* The shape of h. *)
  pose proof Eh as Eh2. unfold Spec.delta_pres_shift_eqs.dpse_tf in Eh2.
  destruct (Spec.pi_fk_path_comp.pfc_omap _ (inst_gens (dlo_pres DOm)))
    as [gs|] eqn:Eg; [|discriminate Eh2].
  destruct (Spec.pi_fk_path_comp.pfc_omap _ (inst_sks (dlo_pres DOm)))
    as [ss|] eqn:Es; [|discriminate Eh2].
  injection Eh2 as Eh3.
  assert (Es1 : tf_src h = dlo_pres DOm) by (rewrite <- Eh3; reflexivity).
  assert (Ed1 : tf_dst h = dlo_pres DO) by (rewrite <- Eh3; reflexivity).
  assert (Eg1 : tf_gens h = gs) by (rewrite <- Eh3; reflexivity).
  assert (Hsch : inst_sch (tf_src h) = inst_sch (tf_dst h)).
  { rewrite Es1, Ed1.
    rewrite (Proofs.delta_pres_shift_eqs_reduce.dpse_pres_sch
               _ _ _ _ _ _ _ _ _ _ _ _ M YTm YAm DOm HDm).
    rewrite (Proofs.delta_pres_shift_eqs_reduce.dpse_pres_sch
               _ _ _ _ _ _ _ _ _ _ _ _ M YT YA DO HD).
    reflexivity. }
  set (dm := Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test Ty_eq_dec
                (dlo_pres DOm)) in *.
  rewrite <- Es1, <- Ed1 in Hcov.
  destruct (Proofs.delta_pres_shift_eqs_row.dpse_pres_gens_sks V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
              Obj_eq_dec M YTm YAm DOm HDm) as [Egm _].
  destruct (Proofs.delta_pres_shift_eqs_row.dpse_pres_gens_sks V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
              Obj_eq_dec M YT YA DO HD) as [EgD _].
  (* Rows of Dm and their images. *)
  assert (Hgen : forall g en, In (g, en) (dlo_rows DOm) ->
            exists x,
              Spec.delta_pres_shift_eqs.dpse_row Fk2_eq_dec YT YTm ks (snd g) = Some x
              /\ fst g = en
              /\ tf_gen_img (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) h g = Some (t_gen (en, x))
              /\ In ((en, x), en) (dlo_rows DO)).
  { intros g en Hin.
    destruct (Proofs.delta_pres_shift_eqs_gap_struct.gs_gen
                (YT:=YT) (YTm:=YTm) (YA:=YA) (YAm:=YAm) (DO:=DO) (DOm:=DOm)
                (t:=t) (tm:=tm) (ks:=ks) (M:=M) (dY:=dY) (fuel:=fuel)
                HT HTm SP SPm HD HDm Hks h g en Eh Hin) as [x [Hi Hl]].
    pose proof Hi as Hi'. unfold tf_gen_img in Hi'. rewrite Eg1 in Hi'.
    destruct (ge_omap_lookup _ _ _ _ _ _ Eg Hi') as [p [Hp Fp]].
    unfold Spec.delta_pres_shift_eqs.dpse_gen_img in Fp.
    destruct p as [[a xm] b]. cbn [fst] in Fp.
    destruct (Spec.delta_pres_shift_eqs.dpse_row Fk2_eq_dec YT YTm ks xm) as [n|] eqn:Ex;
      [|discriminate Fp].
    inversion Fp; subst. cbn [fst snd].
    eexists. split; [exact Ex|]. split; [reflexivity|]. split; [exact Hi|].
    rewrite <- EgD. apply ge_assoc_in with (kd := Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
    exact Hl. }
  (* The equations. *)
  unfold Proofs.delta_pres_shift_eqs_reduce.dpse_wv_eqs.
  intros e He [js' [s [Sl Sr]]].
  destruct (ge_img V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
              (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
              (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
              (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
              Obj_eq_dec En1_eq_dec _ h Hcov Hsch HG HK e js' s He Sl Sr)
    as (l & r & El & Er & Kl & Kr).
  exists l, r. split; [exact El|]. split; [exact Er|].
  unfold pcd_eq, pcd_th_dst. rewrite Proofs.declare_monotone.dm_pd_dec.
  rewrite Ed1 in Kl, Kr |- *. rewrite Es1 in He, Sl, Sr.
  destruct (ge_cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
              Spec.base_talg.empty_set_eq_dec Obj_eq_dec M YTm YAm DOm e HDm He)
    as [Q|[(r0 & en & k & e2 & r' & Hr0 & Hk & Ek & ->)
         |[(r0 & en & att & ty & v & em & Hr0 & Hat & Ev & Eem & ->)
          |(a & b & ea & eb & Hab & Ea & Eb & ->)]]].
  - (* trivial equation *)
    rewrite Q in El. rewrite El in Er. injection Er as <-.
    apply pv_refl with (s := s); [intros x s' []|exact Kl].
  - (* foreign key *)
    destruct (ge_src_gen V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                Obj_eq_dec En1_eq_dec _ js' r' s Sr) as [en' [Hl' _]].
    apply ge_assoc_in in Hl'. rewrite Egm in Hl'.
    destruct (Hgen r0 en Hr0) as (x & Hx & Hf & Hi & HinD).
    destruct (Hgen r' en' Hl') as (x' & Hx' & Hf' & Hi' & HinD').
    pose proof (D1 r0 r' en e2 k x x' Hr0 Hk Ek Hx Hx') as F.
    rewrite Hf, Hf' in F.
    pose proof (ge_fk_fwd V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                  Spec.base_talg.empty_set_eq_dec Obj_eq_dec M YT YA DO
                  (en, x) en k e2 (en', x') HD HinD Hk F) as Hin.
    cbn [tf_apply ieq_lhs ieq_rhs] in El, Er.
    rewrite Hi in El. rewrite Hi' in Er.
    injection El as <-. injection Er as <-.
    exact (ge_ax V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
             (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
             (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
             Obj_eq_dec En1_eq_dec (dlo_pres DO) _ _ s Hin Kl Kr).
  - (* attribute *)
    destruct (Hgen r0 en Hr0) as (x & Hx & Hf & Hi & HinD).
    subst en.
    destruct (ge_att_fwd V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                Spec.base_talg.empty_set_eq_dec Obj_eq_dec M YT YA DO
                _ _ att ty HD HinD Hat) as (v' & e' & Ev' & Ee' & Hc).
    assert (Hsrt : Proofs.delta_pres_shift_eqs_reduce.dpse_src_sorted V_eq_dec Ty_eq_dec
                     Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec
                     Obj_eq_dec DOm (t_att att (t_gen r0)) em).
    { exists js', s. split; [exact Sl|exact Sr]. }
    pose proof (D2 r0 _ att ty x v v' em r e' Hr0 Hat Hx Ev Eem Hsrt Er Ev' Ee') as Q.
    unfold Proofs.delta_pres_shift_eqs_reduce.dpse_eqD,
      Proofs.delta_pres_shift_eqs_reduce.dpse_dm, pcd_eq, pcd_th_dst in Q.
    rewrite Proofs.declare_monotone.dm_pd_dec in Q.
    cbn [tf_apply ieq_lhs ieq_rhs] in El.
    rewrite Hi in El. injection El as <-.
    destruct Hc as [Hc|Hc].
    + rewrite <- Hc in Q. apply pv_symm. exact Q.
    + destruct (Proofs.prov_eq_transform_cong.prov_ws _ _ _ _ _ _ Q) as [s' [S1 S2]].
      change (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
                (col_theory (pi_declare (inst_collage (dlo_pres DO)) dm)) [] r = Some s') in S1.
      change (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
                (col_theory (pi_declare (inst_collage (dlo_pres DO)) dm)) [] e' = Some s') in S2.
      rewrite Kr in S1. injection S1 as <-.
      apply pv_trans with (t' := e').
      * exact (ge_ax V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                 (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                 (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                 Obj_eq_dec En1_eq_dec (dlo_pres DO) _ _ s Hc Kl S2).
      * apply pv_symm. exact Q.
  - (* type algebra *)
    assert (Hsrt : Proofs.delta_pres_shift_eqs_reduce.dpse_src_sorted V_eq_dec Ty_eq_dec
                     Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec
                     Obj_eq_dec DOm ea eb).
    { exists js', s. split; [exact Sl|exact Sr]. }
    pose proof (D3 a b ea eb l r Hab Ea Eb Hsrt El Er) as Q.
    unfold Proofs.delta_pres_shift_eqs_reduce.dpse_eqD,
      Proofs.delta_pres_shift_eqs_reduce.dpse_dm, pcd_eq, pcd_th_dst in Q.
    rewrite Proofs.declare_monotone.dm_pd_dec in Q.
    exact Q.
Qed.

Print Assumptions dpse_gap_eqs_proof.
