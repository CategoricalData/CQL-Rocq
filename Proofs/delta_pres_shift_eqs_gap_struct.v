(* Gaps B and E of piece delta-pres-shift-eqs: dpse_gap_gens_sks and dpse_gap_eqs of
   Proofs/delta_pres_shift_eqs_reduce.v.

   This file proves dpse_gap_gens_sks (dpse_gap_gens_sks_proof, Qed,
   closed). dpse_gap_eqs is proved in Proofs/delta_pres_shift_eqs_gap_eqs.v. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_schema_check Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_sig Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_transform_check
  Spec.base_decide_sound Spec.base_saturate_correct Spec.delta_inst
  Spec.pi_repr Spec.pi_inst Spec.pi_universal Spec.pi_fk_path_comp
  Spec.prov_eq_cong_declared Spec.delta_pres_shift_eqs
  Spec.base_decide_cong Spec.base_decide_free Spec.delta_inst_valid.
From CqlCoq Require Proofs.ytab_nf_compose_b Proofs.delta_pres_shift_eqs_row
  Proofs.delta_pres_shift_eqs_reduce Proofs.delta_inst_valid
  Proofs.prov_eq_transform_cong Proofs.base_saturate.

Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments Spec.base_term.h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments Spec.base_term.h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments Spec.base_term.h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments Spec.base_term.h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Generic list facts.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma gs_omap_assoc {K A B : Type} (kd : forall x y : K, {x = y} + {x <> y})
    (f : K * A -> option (K * B)) :
  (forall p q, f p = Some q -> fst q = fst p) ->
  (forall p p', fst p = fst p' -> f p = f p') ->
  forall l gs k a q,
    Spec.pi_fk_path_comp.pfc_omap f l = Some gs -> In (k, a) l -> f (k, a) = Some q ->
    Spec.base_term_type.assoc_lookup kd k gs = Some (snd q).
Proof.
  intros Hf Hc l. induction l as [|[k0 a0] l IH]; intros gs k a q Hl Hin Hq;
    [destruct Hin|].
  cbn [Spec.pi_fk_path_comp.pfc_omap] in Hl.
  destruct (f (k0, a0)) as [q0|] eqn:E0; [|discriminate Hl].
  destruct (Spec.pi_fk_path_comp.pfc_omap f l) as [gs'|] eqn:E1; [|discriminate Hl].
  injection Hl as <-.
  pose proof (Hf _ _ E0) as F0.
  destruct q0 as [k1 b1]. cbn [fst] in F0. subst k1.
  cbn [Spec.base_term_type.assoc_lookup].
  destruct (kd k k0) as [->|N].
  - rewrite (Hc (k0, a) (k0, a0) eq_refl), E0 in Hq. injection Hq as <-. reflexivity.
  - destruct Hin as [Hin|Hin].
    + exfalso. apply N. injection Hin as E _. symmetry. exact E.
    + exact (IH gs' k a q eq_refl Hin Hq).
Qed.

Lemma gs_assoc_in {K X : Type} (kd : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  In (k, v) l -> exists v', Spec.base_term_type.assoc_lookup kd k l = Some v' /\ In (k, v') l.
Proof.
  induction l as [|[k0 v0] l IH]; intro H; [destruct H|].
  cbn [Spec.base_term_type.assoc_lookup]. destruct (kd k k0) as [->|N].
  - exists v0. split; [reflexivity|left; reflexivity].
  - destruct H as [H|H]; [injection H as E _; congruence|].
    destruct (IH H) as [v' [E1 E2]]. exists v'. split; [exact E1|right; exact E2].
Qed.

Lemma gs_maps_in {K X : Type} (l : list (K * X)) k v :
  Spec.base_term_type.maps_to l k v -> In (k, v) l.
Proof.
  intros [l1 [l2 [-> _]]]. apply in_or_app. right. left. reflexivity.
Qed.

Lemma gs_talg_gens_inv {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) y a ty :
  In (inr (y, a), ty) (Spec.base_talg.talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T) ->
  exists en, In en (Spec.base_schema.sch_ens sc)
    /\ In y (Spec.base_saturate.sat_en En_eq_dec T en)
    /\ In (a, ty) (Spec.base_talg.atts_from En_eq_dec Att_eq_dec sc en).
Proof.
  unfold Spec.base_talg.talg_gens. intro H. apply in_app_or in H. destruct H as [H|H].
  - apply in_map_iff in H. destruct H as [p [E _]]. discriminate E.
  - apply in_flat_map in H. destruct H as [en [Hen H]].
    apply in_flat_map in H. destruct H as [x [Hx H]].
    apply in_map_iff in H. destruct H as [[p1 p2] [E Hp]].
    cbn [fst snd] in E. injection E as E1 E2 E3. subst.
    exists en. split; [exact Hen|]. split; [exact Hx|exact Hp].
Qed.

Lemma gs_talg_gens_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) y a ty en :
  In en (Spec.base_schema.sch_ens sc) ->
  In y (Spec.base_saturate.sat_en En_eq_dec T en) ->
  In (a, ty) (Spec.base_talg.atts_from En_eq_dec Att_eq_dec sc en) ->
  In (inr (y, a), ty) (Spec.base_talg.talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T).
Proof.
  intros Hen Hy Ha. unfold Spec.base_talg.talg_gens. apply in_or_app. right.
  apply in_flat_map. exists en. split; [exact Hen|].
  apply in_flat_map. exists y. split; [exact Hy|].
  apply in_map_iff. exists (a, ty). split; [reflexivity|exact Ha].
Qed.

(* ------------------------------------------------------------------ *)
(* Sorts of generators and labelled nulls in pcd_th_dst.               *)
(* ------------------------------------------------------------------ *)

Section SortD.

Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

Lemma gs_sl_gen (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj) g :
  Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (Spec.base_term.h_gen g) (Spec.base_collage.kb_syms_of C)
  = option_map (fun v : En => ([], inr v))
      (Spec.base_term_type.assoc_lookup Gen_eq_dec g (Spec.base_collage.col_gens C)).
Proof.
  exact (Proofs.prov_eq_transform_cong.lk_syms_gen (Ty_eq_dec:=Ty_eq_dec)
           (Sym_eq_dec:=Sym_eq_dec) (Fk_eq_dec:=Fk_eq_dec)
           (Att_eq_dec:=Att_eq_dec) (Obj_eq_dec:=Obj_eq_dec) Gen_eq_dec Sk_eq_dec C g).
Qed.

Lemma gs_sl_sk (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj) s :
  Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (Spec.base_term.h_sk s) (Spec.base_collage.kb_syms_of C)
  = option_map (fun v : Ty => ([], inl v))
      (Spec.base_term_type.assoc_lookup Sk_eq_dec s (Spec.base_collage.col_sks C)).
Proof.
  exact (Proofs.prov_eq_transform_cong.lk_syms_sk (Ty_eq_dec:=Ty_eq_dec)
           (Sym_eq_dec:=Sym_eq_dec) (Fk_eq_dec:=Fk_eq_dec)
           (Att_eq_dec:=Att_eq_dec) (Obj_eq_dec:=Obj_eq_dec) Gen_eq_dec Sk_eq_dec C s).
Qed.

Lemma gs_dst_gen (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty)) g en :
  Spec.base_term_type.assoc_lookup Gen_eq_dec g (Spec.base_instance.inst_gens P) = Some en ->
  Spec.prov_eq_cong_declared.pcd_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.prov_eq_cong_declared.pcd_th_dst P js) (Spec.base_term.t_gen g)
  = Some (inr en).
Proof.
  intro H.
  assert (Eg : Spec.base_collage.col_gens (Spec.pi_inst.pi_dec_collage P js)
               = Spec.base_instance.inst_gens P) by (destruct js; reflexivity).
  unfold Spec.prov_eq_cong_declared.pcd_sort, Spec.base_decide_sound.sort_of,
    Spec.prov_eq_cong_declared.pcd_th_dst.
  cbn [Spec.base_saturate_correct.col_theory Spec.base_collage.col_to_kb
       Spec.base_decide_free.kb_syms Spec.base_decide_cong.kb_sort].
  rewrite gs_sl_gen, Eg, H. reflexivity.
Qed.

Lemma gs_dst_sk (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty)) s ty :
  Spec.base_term_type.assoc_lookup Sk_eq_dec s (Spec.base_instance.inst_sks P) = Some ty ->
  Spec.prov_eq_cong_declared.pcd_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.prov_eq_cong_declared.pcd_th_dst P js) (Spec.base_term.t_sk s)
  = Some (inl ty).
Proof.
  intro H.
  assert (Eg : Spec.base_collage.col_sks (Spec.pi_inst.pi_dec_collage P js)
               = Spec.base_instance.inst_sks P) by (destruct js; reflexivity).
  unfold Spec.prov_eq_cong_declared.pcd_sort, Spec.base_decide_sound.sort_of,
    Spec.prov_eq_cong_declared.pcd_th_dst.
  cbn [Spec.base_saturate_correct.col_theory Spec.base_collage.col_to_kb
       Spec.base_decide_free.kb_syms Spec.base_decide_cong.kb_sort].
  rewrite gs_sl_sk, Eg, H. reflexivity.
Qed.

End SortD.

(* ------------------------------------------------------------------ *)
(* The setting.                                                        *)
(* ------------------------------------------------------------------ *)

Section Gap.

Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.
Context {V_eq_dec    : forall x y : V,    {x = y} + {x <> y}}
        {Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}}
        {Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}}
        {En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}}
        {Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}}
        {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}
        {En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}}
        {Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}}
        {Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}}
        {Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}}.
Context {dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)}
        {fuel : nat}
        {M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
        {t tm : En2} {ks : list Fk2}
        {YT YTm : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj}
        {YA YAm : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj}
        {DO DOm : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj}.

Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
Local Abbreviation ed := Spec.base_talg.empty_set_eq_dec.
Local Abbreviation rd := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
Local Abbreviation yd := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).
Local Abbreviation TS := (Spec.base_mapping.map_dst M).
Local Abbreviation D := (Spec.delta_inst.dlo_pres DO).
Local Abbreviation Dm := (Spec.delta_inst.dlo_pres DOm).
Local Abbreviation reprP := (fun e : En2 =>
  @Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj TS tt e).
Local Abbreviation dprow := (Spec.delta_pres_shift_eqs.dpse_row Fk2_eq_dec YT YTm ks).
Local Abbreviation dtf := (Spec.delta_pres_shift_eqs.dpse_tf Fk2_eq_dec YT YTm ks Dm D).
Local Abbreviation gimg := (Spec.delta_pres_shift_eqs.dpse_gen_img (Fk1:=Fk1) (Att1:=Att1)
                              Fk2_eq_dec YT YTm ks).
Local Abbreviation simg := (Spec.delta_pres_shift_eqs.dpse_sk_img (En1:=En1) (Fk1:=Fk1)
                              (Att1:=Att1) Fk2_eq_dec YT YTm ks).

Hypothesis HT : Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec ud dY fuel TS tt t
                = Spec.pi_repr.rr_ok YT.
Hypothesis HTm : Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec ud dY fuel TS tt tm
                 = Spec.pi_repr.rr_ok YTm.
Hypothesis SP : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec ud ed Obj_eq_dec En2_eq_dec (reprP t) YT.
Hypothesis SPm : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec ud ed Obj_eq_dec En2_eq_dec (reprP tm) YTm.
Hypothesis HA : Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec ud ed Obj_eq_dec TS (Spec.base_collage.inst_collage (reprP t)) YT
  = Spec.base_talg.ta_ok YA.
Hypothesis HAm : Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec ud ed Obj_eq_dec TS (Spec.base_collage.inst_collage (reprP tm)) YTm
  = Spec.base_talg.ta_ok YAm.
Hypothesis HD : Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec ud ed Obj_eq_dec M YT YA
  = Spec.delta_inst.dl_ok DO.
Hypothesis HDm : Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec ud ed Obj_eq_dec M YTm YAm
  = Spec.delta_inst.dl_ok DOm.
Hypothesis Hks : Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some tm.

Lemma gs_row xm en2 :
  In xm (Spec.base_saturate.sat_en En2_eq_dec YTm en2) ->
  exists x, dprow xm = Some x /\ In x (Spec.base_saturate.sat_en En2_eq_dec YT en2).
Proof.
  intro Hx.
  destruct (Proofs.delta_pres_shift_eqs_row.dpse_sat_en_row En2_eq_dec YTm en2 xm Hx)
    as [r Hr].
  destruct (Proofs.delta_pres_shift_eqs_row.dpse_row_on_row V Ty En2 Sym Fk2 Att2 Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec
              dY fuel TS t tm YT YTm ks xm en2 r HT HTm SP SPm Hks Hr)
    as (p & x & r' & _ & _ & _ & Hx' & Hinr & _).
  exists x. split; [exact Hx'|].
  unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of.
  apply in_map_iff. exists (x, r'). split; [reflexivity|].
  apply in_map_iff. exists (x, (en2, r')). split; [reflexivity|].
  apply filter_In. split; [exact Hinr|]. cbn [fst snd].
  destruct (En2_eq_dec en2 en2) as [_|N]; [reflexivity|contradiction N; reflexivity].
Qed.

Lemma gs_tf h :
  dtf = Some h ->
  Spec.base_transform.tf_src h = Dm /\ Spec.base_transform.tf_dst h = D
  /\ Spec.pi_fk_path_comp.pfc_omap gimg (Spec.base_instance.inst_gens Dm)
     = Some (Spec.base_transform.tf_gens h)
  /\ Spec.pi_fk_path_comp.pfc_omap simg (Spec.base_instance.inst_sks Dm)
     = Some (Spec.base_transform.tf_sks h).
Proof.
  intro Eh. unfold Spec.delta_pres_shift_eqs.dpse_tf in Eh.
  destruct (Spec.pi_fk_path_comp.pfc_omap _ (Spec.base_instance.inst_gens Dm))
    as [gs|] eqn:E1; [|discriminate Eh].
  destruct (Spec.pi_fk_path_comp.pfc_omap _ (Spec.base_instance.inst_sks Dm))
    as [ss|] eqn:E2; [|discriminate Eh].
  injection Eh as <-.
  exact (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))).
Qed.

Lemma gs_rows_iff_m r en :
  In (r, en) (Spec.delta_inst.dlo_rows DOm)
  <-> In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))
      /\ exists en2 x,
           Spec.base_mapping.map_en_img En1_eq_dec M en = Some en2
           /\ In x (Spec.base_saturate.sat_en En2_eq_dec YTm en2)
           /\ r = (en, x).
Proof.
  exact (Proofs.delta_inst_valid.delta_inst_rows_proof V Ty Sym En1 Fk1 Att1
           En2 Fk2 Att2 unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           ud ed Obj_eq_dec M YTm YAm DOm r en HDm).
Qed.

Lemma gs_rows_iff r en :
  In (r, en) (Spec.delta_inst.dlo_rows DO)
  <-> In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))
      /\ exists en2 x,
           Spec.base_mapping.map_en_img En1_eq_dec M en = Some en2
           /\ In x (Spec.base_saturate.sat_en En2_eq_dec YT en2)
           /\ r = (en, x).
Proof.
  exact (Proofs.delta_inst_valid.delta_inst_rows_proof V Ty Sym En1 Fk1 Att1
           En2 Fk2 Att2 unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           ud ed Obj_eq_dec M YT YA DO r en HD).
Qed.

Lemma gs_gimg_fst : forall (p : Spec.delta_inst.delta_row En1 * En1) q, gimg p = Some q -> fst q = fst p.
Proof.
  intros [[e0 x0] e1] q E. unfold Spec.delta_pres_shift_eqs.dpse_gen_img in E.
  cbn [fst] in E.
  destruct (Spec.delta_pres_shift_eqs.dpse_row Fk2_eq_dec YT YTm ks x0);
    [injection E as <-; reflexivity|discriminate E].
Qed.

Lemma gs_gimg_key : forall p p' : Spec.delta_inst.delta_row En1 * En1, fst p = fst p' -> gimg p = gimg p'.
Proof.
  intros [k0 a0] [k1 a1] E. cbn [fst] in E. subst k1.
  unfold Spec.delta_pres_shift_eqs.dpse_gen_img. cbn [fst]. reflexivity.
Qed.

Lemma gs_simg_fst : forall (p : Spec.base_talg.talg_gen Empty_set Att2 * Ty) q, simg p = Some q -> fst q = fst p.
Proof.
  intros [[e|[x0 a0]] ty0] q E; [destruct e|].
  unfold Spec.delta_pres_shift_eqs.dpse_sk_img in E. cbn [fst] in E.
  destruct (Spec.delta_pres_shift_eqs.dpse_row Fk2_eq_dec YT YTm ks x0);
    [injection E as <-; reflexivity|discriminate E].
Qed.

Lemma gs_simg_key : forall p p' : Spec.base_talg.talg_gen Empty_set Att2 * Ty, fst p = fst p' -> simg p = simg p'.
Proof.
  intros [k0 a0] [k1 a1] E. cbn [fst] in E. subst k1.
  unfold Spec.delta_pres_shift_eqs.dpse_sk_img. cbn [fst]. reflexivity.
Qed.

(* Generators: (en, xm) of entity en goes to (en, x), a generator of D
   of entity en. *)
Lemma gs_gen h g en :
  dtf = Some h ->
  In (g, en) (Spec.delta_inst.dlo_rows DOm) ->
  exists x,
    Spec.base_transform.tf_gen_img rd h g = Some (Spec.base_term.t_gen (en, x))
    /\ Spec.base_term_type.assoc_lookup rd (en, x) (Spec.base_instance.inst_gens D)
       = Some en.
Proof.
  intros Eh Hin.
  destruct (gs_tf h Eh) as [_ [_ [Eg _]]].
  destruct (Proofs.delta_pres_shift_eqs_row.dpse_pres_gens_sks V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec ud ed Obj_eq_dec M YTm YAm DOm HDm) as [Egm _].
  destruct (Proofs.delta_pres_shift_eqs_row.dpse_pres_gens_sks V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec ud ed Obj_eq_dec M YT YA DO HD) as [EgD _].
  pose proof Hin as Hin'. apply gs_rows_iff_m in Hin'.
  destruct Hin' as [Hen [en2 [xm [Hm [Hxm Er]]]]]. subst g.
  destruct (gs_row xm en2 Hxm) as [x [Hx HxD]].
  exists x. split.
  - unfold Spec.base_transform.tf_gen_img.
    rewrite Egm in Eg.
    refine (gs_omap_assoc rd gimg gs_gimg_fst gs_gimg_key _ _ (en, xm) en
              ((en, xm), Spec.base_term.t_gen (en, x)) Eg Hin _).
    unfold Spec.delta_pres_shift_eqs.dpse_gen_img. cbn [fst]. rewrite Hx. reflexivity.
  - assert (HinD : In ((en, x), en) (Spec.delta_inst.dlo_rows DO)).
    { apply gs_rows_iff. split; [exact Hen|].
      exists en2, x. split; [exact Hm|]. split; [exact HxD|reflexivity]. }
    rewrite EgD. destruct (gs_assoc_in rd _ _ _ HinD) as [v [Ev Hv]]. rewrite Ev.
    apply gs_rows_iff in Hv. destruct Hv as [_ [en2' [x0 [_ [_ Er']]]]].
    injection Er' as E1 _. rewrite E1. reflexivity.
Qed.

(* Labelled nulls: (xm, att) goes to (x, att), a labelled null of D of
   the same type. *)
Lemma gs_sk h s ty :
  dtf = Some h ->
  In (s, ty) (Spec.base_instance.inst_sks Dm) ->
  exists u,
    Spec.base_transform.tf_sk_img yd h s = Some (Spec.base_term.t_sk u)
    /\ Spec.base_term_type.assoc_lookup yd u (Spec.base_instance.inst_sks D) = Some ty.
Proof.
  intros Eh Hin.
  destruct (gs_tf h Eh) as [_ [_ [_ Es]]].
  destruct (Proofs.delta_pres_shift_eqs_row.dpse_pres_gens_sks V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec ud ed Obj_eq_dec M YTm YAm DOm HDm) as [_ Esm].
  destruct (Proofs.delta_pres_shift_eqs_row.dpse_pres_gens_sks V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec ud ed Obj_eq_dec M YT YA DO HD) as [_ EsD].
  pose proof Hin as Hin'.
  rewrite Esm in Hin'.
  rewrite (Proofs.delta_inst_valid.talg_of_sks_eq V_eq_dec Ty_eq_dec En2_eq_dec
             Sym_eq_dec Fk2_eq_dec Att2_eq_dec ud ed Obj_eq_dec _ _ _ _ HAm) in Hin'.
  destruct s as [e|[xm att]]; [destruct e|].
  destruct (gs_talg_gens_inv En2_eq_dec Att2_eq_dec ed _ _ _ xm att ty Hin')
    as [en2 [Hen [Hxm Hat]]].
  destruct (gs_row xm en2 Hxm) as [x [Hx HxD]].
  exists (inr (x, att)). split.
  - unfold Spec.base_transform.tf_sk_img.
    refine (gs_omap_assoc yd simg gs_simg_fst gs_simg_key _ _ (inr (xm, att)) ty
              (inr (xm, att), Spec.base_term.t_sk (inr (x, att))) Es Hin _).
    unfold Spec.delta_pres_shift_eqs.dpse_sk_img. cbn [fst]. rewrite Hx. reflexivity.
  - rewrite EsD.
    rewrite (Proofs.delta_inst_valid.talg_of_sks_eq V_eq_dec Ty_eq_dec En2_eq_dec
               Sym_eq_dec Fk2_eq_dec Att2_eq_dec ud ed Obj_eq_dec _ _ _ _ HA).
    pose proof (gs_talg_gens_in En2_eq_dec Att2_eq_dec ed TS
                  (Spec.base_collage.inst_collage (reprP t)) YT x att ty en2 Hen HxD Hat)
      as HinD.
    destruct (gs_assoc_in yd _ _ _ HinD) as [v [Ev Hv]]. rewrite Ev.
    destruct (gs_talg_gens_inv En2_eq_dec Att2_eq_dec ed _ _ _ x att v Hv)
      as [en2' [_ [_ Hat']]].
    apply Proofs.delta_inst_valid.atts_from_inv in Hat, Hat'.
    apply (Proofs.base_saturate.first_keys_key _ _ Att2_eq_dec) in Hat, Hat'.
    rewrite Hat in Hat'. injection Hat' as E0 E. rewrite E. reflexivity.
Qed.

Lemma gs_wv_gens js h :
  dtf = Some h ->
  Proofs.delta_pres_shift_eqs_reduce.dpse_wv_gens V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec rd rd yd Obj_eq_dec En1_eq_dec js h.
Proof.
  intros Eh g en Hm.
  destruct (gs_tf h Eh) as [Es [Ed _]].
  rewrite Es in Hm. rewrite Ed.
  apply gs_maps_in in Hm.
  rewrite (proj1 (Proofs.delta_pres_shift_eqs_row.dpse_pres_gens_sks V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec ud ed Obj_eq_dec M YTm YAm DOm HDm)) in Hm.
  destruct (gs_gen h g en Eh Hm) as [x [Hg Hl]].
  exists (Spec.base_term.t_gen (en, x)). split; [exact Hg|].
  exact (gs_dst_gen V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec rd yd
           Obj_eq_dec En1_eq_dec D js (en, x) en Hl).
Qed.

Lemma gs_wv_sks js h :
  dtf = Some h ->
  Proofs.delta_pres_shift_eqs_reduce.dpse_wv_sks V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec yd rd yd Obj_eq_dec En1_eq_dec js h.
Proof.
  intros Eh s ty Hm.
  destruct (gs_tf h Eh) as [Es [Ed _]].
  rewrite Es in Hm. rewrite Ed.
  apply gs_maps_in in Hm.
  destruct (gs_sk h s ty Eh Hm) as [u [Hs Hl]].
  exists (Spec.base_term.t_sk u). split; [exact Hs|].
  exact (gs_dst_sk V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec rd yd
           Obj_eq_dec En1_eq_dec D js u ty Hl).
Qed.

End Gap.

Lemma dpse_gap_gens_sks_proof :
  Proofs.delta_pres_shift_eqs_reduce.dpse_gap_gens_sks.
Proof.
  unfold Proofs.delta_pres_shift_eqs_reduce.dpse_gap_gens_sks.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm Hh h Eh.
  destruct Hh as (Hwf & Hts & HT & HA & HD & HTm & HAm & HDm & Hans & Hansm & Hks).
  pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                En2_eq_dec dY fuel _ t YT HT Hans) as SP.
  pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                En2_eq_dec dY fuel _ tm YTm HTm Hansm) as SPm.
  rewrite Proofs.ytab_nf_compose_b.yb_pend in Hks.
  split.
  - eapply (gs_wv_gens (YT:=YT) (YTm:=YTm) (YA:=YA) (YAm:=YAm) (DO:=DO) (DOm:=DOm)
              (t:=t) (tm:=tm) (ks:=ks) (M:=M) (dY:=dY) (fuel:=fuel)); eassumption.
  - eapply (gs_wv_sks (YT:=YT) (YTm:=YTm) (YA:=YA) (YAm:=YAm) (DO:=DO) (DOm:=DOm)
              (t:=t) (tm:=tm) (ks:=ks) (M:=M) (dY:=dY) (fuel:=fuel)); eassumption.
Qed.

Print Assumptions dpse_gap_gens_sks_proof.
