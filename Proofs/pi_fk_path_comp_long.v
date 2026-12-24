(* Nothing Admitted; Print Assumptions at the end reports "Closed under
   the global context" (7 reports). The gap pfl_fixed_gap is proved
   (pfl_fixed_gap_proof), and so is the conditional form
   pfl_want_long_all_given (pfl_want_long_all_given_proof).

   Long paths for piece pi-fk-path-comp: a conditional form of
   Proofs.pi_fk_path_comp_reduce.pfc_want_long_all.

   PREMISES (named Definitions):
     pfl_java_ok ob ty   ty has a Java class and obj_test accepts ob
                         (pu_obj_accepted without its "ty is a sort").
     pfl_inhab_I         (I side) every ty with an accepted value, or
                         with a value o declares, has a closed term
                         (dci_inhabited) in pu_th_with IP
                         (po_declared o) ts, for every ts. USED: the
                         middle value in transitivity, and ppf_d_values
                         dropped in step F.
     pfl_inhab_D         (Delta side) the same for the presentation
                         dlo_pres (pp_delta P) of every part P of o, js
                         = []. USED: ppf_y_values dropped (step B) and
                         dpse_dm_values dropped (step C).
     ppf_delta_faithful  unchanged, for every fk_var. USED in step B
                         (pi_plan_fixed_given_faithful_proof).

   PROVED (Qed):
     pfl_agree_path   induction on the path term: at EVERY plan null
                      x'.att of the reached row's part P', beta's value
                      is pu_eqI-equal to alpha's at x.att, x =
                      pfc_path_row P P' ks x'.
     pfl_want_of_agree, pfl_want_long_here,
     pfl_want_long_all_given_of_gap, pfl_want_long_all_of_gap,
     pfl_main_of_gap.
     pfl_fixed_step_proof / pfl_fixed_gap_here_proof /
     pfl_fixed_gap_proof: pfl_fixed_gap.  Route, for a plan entry
       (x'.att, Some s) of P' (D' = Delta(y(t')), D = Delta(y(t))):
       B  pfl_plan_eq_D: D' |- x'.att = s with [] declared, both sorted
          at one sort; s plain (only gen/fk/att/sym: pfl_plain, via
          pfl_plan_info and pi_apply_all_sorted).
       C  pfl_shift (delta_pres_shift_eqs_proof) gives h = dpse_tf and
          D |- h(x'.att) = h(s) with dpse_dm_values D' declared;
          pfl_shift_img: h(x'.att) = x.att, h's generator images are
          generators; pfl_sort_move (g_so_objs, terms with no external
          value) + pfl_drop_D (declare_conservative_inhabited_eq_with,
          pfl_inhab_D) give it with [] declared.
       D  pi_kept_preserves_eqI_proof on alpha: alpha(x.att) = u,
          alpha(h s) = u', u = u' in I with ppf_d_values D declared.
       E  pfl_plain_comp + pfl_gen_agree (Forall2 pfc_rel and
          pi_rows_gens_are_rows on alpha and beta): u' = beta(s) =
          beta(x'.att) (pi_plan_fixed_image_proof).
       F  ppf_d_values dropped (pfl_inhab_I, sorts from pfl_sorted),
          then pu_eq_with_symm: EQI beta(x'.att) alpha(x.att).
     pfl_want_long_all_given_proof: pfl_want_long_all_given
       (for every setting: faithful -> pfl_inhab_D -> pfl_inhab_I ->
        pfc_want_long).
   NOT proved here: the premises themselves (pfl_premises_all), so
   pfc_want_long_all / pi_fk_path_comp stay conditional on them
   (pfl_want_long_all_of_gap, pfl_main_of_gap). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.pi_inst Spec.pi_fk_path_comp.
From CqlCoq Require Spec.base_saturate Spec.base_schema Spec.base_mapping Spec.delta_inst
  Spec.base_talg Spec.pi_repr Spec.base_decide_sound Spec.base_instance Spec.base_collage
  Spec.base_transform Spec.base_term_type Spec.pi_universal Spec.pi_fk_sound
  Spec.pi_plan_fixed_given_faithful Spec.declare_conservative_inhabited
  Spec.declare_monotone Spec.pu_eq_with_trans Spec.ytab_nf_compose.
From CqlCoq Require Proofs.pi_fk_path_comp_reduce Proofs.pi_fk_path_comp_short
  Proofs.pi_fk_path_comp_want Proofs.pu_eq_with_trans Proofs.declare_conservative_inhabited
  Proofs.ytab_nf_compose Proofs.pi_fk_target_sound Proofs.ytab_nf_compose_b
  Proofs.base_transform_id_comp Spec.pi_apply_all_sorted Proofs.pi_apply_all_sorted
  Proofs.pi_plan_fixed_given_faithful Proofs.pi_values_complete_lemmas Spec.pi_plan_fixed_provable
  Proofs.pi_plan_fixed_provable Spec.delta_pres_shift_eqs Proofs.delta_pres_shift_eqs Proofs.pi_inst
  Proofs.delta_pres_shift_eqs_gap_struct Proofs.delta_pres_shift_eqs_row.
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Generic helpers.                                                    *)
(* ------------------------------------------------------------------ *)

(* ty is Java-backed and the class test accepts ob at it. *)
Definition pfl_java_ok {Ty Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (ob : Obj) (ty : Ty) : Prop :=
  match Spec.base_term_type.assoc_lookup Ty_eq_dec ty java_tys with
  | Some c => obj_test c ob = Spec.base_term_type.obj_ok
  | None => False
  end.

Lemma pfl_accepted_java {Ty Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (sorts : list Ty) (p : Obj * Ty) :
  Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec sorts p = true ->
  pfl_java_ok java_tys obj_test Ty_eq_dec (fst p) (snd p).
Proof.
  unfold Spec.pi_universal.pu_obj_accepted, pfl_java_ok. intro H.
  apply andb_prop in H. destruct H as [_ H].
  destruct (Spec.base_term_type.assoc_lookup Ty_eq_dec (snd p) java_tys) as [c|];
    [|discriminate H].
  destruct (obj_test c (fst p)); try discriminate H; reflexivity.
Qed.

Lemma pfl_key_some {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  In k (map fst l) -> exists v, Spec.base_saturate.key_lookup dec k l = Some v.
Proof.
  induction l as [|[k0 v0] l IH]; cbn [map fst In]; [intros []|].
  intros H. cbn [Spec.base_saturate.key_lookup].
  destruct (dec k k0) as [_|n]; [exists v0; reflexivity|].
  apply IH. destruct H as [H|H]; [subst; contradiction|exact H].
Qed.

Lemma pfl_assoc_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) v :
  Spec.base_term_type.assoc_lookup dec k l = Some v -> In k (map fst l).
Proof.
  induction l as [|[k0 v0] l IH]; cbn [map fst In]; [discriminate|].
  cbn [Spec.base_term_type.assoc_lookup].
  destruct (dec k k0) as [->|n]; [intros _; left; reflexivity|].
  intro H. right. exact (IH H).
Qed.

Lemma pfl_forall2_in_l {A B : Type} (R : A -> B -> Prop) (l : list A) (m : list B) a :
  Forall2 R l m -> In a l -> exists b, In b m /\ R a b.
Proof.
  intro H. induction H as [|a0 b0 l m Hr H IH]; [intros []|].
  intros [<-|Hin].
  - exists b0. split; [left; reflexivity|exact Hr].
  - destruct (IH Hin) as (b & Hb & Hab). exists b. split; [right; exact Hb|exact Hab].
Qed.

(* A lookup in a key-preserving pfc_omap image comes from an entry of
   the source list with the same key. *)
Lemma pfl_omap_assoc_inv {K A B : Type} (kd : forall x y : K, {x = y} + {x <> y})
    (f : K * A -> option (K * B)) :
  (forall p q, f p = Some q -> fst q = fst p) ->
  forall l gs k v,
    Spec.pi_fk_path_comp.pfc_omap f l = Some gs ->
    Spec.base_term_type.assoc_lookup kd k gs = Some v ->
    exists a, In (k, a) l /\ f (k, a) = Some (k, v).
Proof.
  intros Hf l. induction l as [|[k0 a0] l IH]; intros gs k v Hl Hk.
  - cbn [Spec.pi_fk_path_comp.pfc_omap] in Hl. injection Hl as <-. discriminate Hk.
  - cbn [Spec.pi_fk_path_comp.pfc_omap] in Hl.
    destruct (f (k0, a0)) as [q0|] eqn:E0; [|discriminate Hl].
    destruct (Spec.pi_fk_path_comp.pfc_omap f l) as [gs'|] eqn:E1; [|discriminate Hl].
    injection Hl as <-.
    pose proof (Hf _ _ E0) as F0. destruct q0 as [k1 b1]. cbn [fst] in F0. subst k1.
    cbn [Spec.base_term_type.assoc_lookup] in Hk.
    destruct (kd k k0) as [->|N].
    + injection Hk as <-. exists a0. split; [left; reflexivity|exact E0].
    + destruct (IH gs' k v eq_refl Hk) as (a & Ha & Fa).
      exists a. split; [right; exact Ha|exact Fa].
Qed.

Lemma pfl_assoc_in_pair {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) v :
  Spec.base_term_type.assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k0 v0] l IH]; cbn [Spec.base_term_type.assoc_lookup]; [discriminate|].
  destruct (dec k k0) as [->|n]; [intro H; injection H as <-; left; reflexivity|].
  intro H. right. exact (IH H).
Qed.

(* A key_lookup into the right list of a key-aligned Forall2. *)
Lemma pfl_forall2_key {K A X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (R : K * A -> K * X -> Prop) :
  (forall gp ri, R gp ri -> fst ri = fst gp) ->
  forall l m k i, Forall2 R l m -> Spec.base_saturate.key_lookup dec k m = Some i ->
    exists gp, In gp l /\ fst gp = k /\ R gp (k, i).
Proof.
  intros HR l m k i H. induction H as [|gp ri l m Hr H IH]; [discriminate|].
  destruct ri as [k0 i0]. cbn [Spec.base_saturate.key_lookup].
  destruct (dec k k0) as [->|N].
  - intro E. injection E as <-. exists gp. split; [left; reflexivity|].
    split; [|exact Hr]. symmetry. exact (HR _ _ Hr).
  - intro E. destruct (IH E) as (g & Hg & Hk & Hgr).
    exists g. split; [right; exact Hg|split; assumption].
Qed.

(* ------------------------------------------------------------------ *)
(* Plain terms: built from generators by foreign keys, attributes and  *)
(* function symbols only (no variable, labelled null or external       *)
(* value). The plan's search builds only such terms.                   *)
(* ------------------------------------------------------------------ *)

Inductive pfl_plain {V Ty Sym Fk Att Gen Sk Obj : Type}
    : term V Ty Sym Fk Att Gen Sk Obj -> Prop :=
| pfl_pl_gen g : pfl_plain (t_gen g)
| pfl_pl_fk k a : pfl_plain a -> pfl_plain (t_fk k a)
| pfl_pl_att k a : pfl_plain a -> pfl_plain (t_att k a)
| pfl_pl_sym f args : (forall a, In a args -> pfl_plain a) -> pfl_plain (t_sym f args).

Lemma pfl_plain_objs {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  pfl_plain t -> Spec.base_collage.term_objs t = [].
Proof.
  induction t as [x|f args IH|a arg IH|k arg IH|g|s|ob ty]
    using Proofs.base_transform_id_comp.term_ind2; intro Hp; inversion Hp; subst;
    cbn [Spec.base_collage.term_objs]; try reflexivity; try (apply IH; assumption).
  match goal with H : forall a, In a args -> pfl_plain a |- _ => rename H into Ha end.
  induction args as [|a0 args IHa]; [reflexivity|].
  cbn [flat_map]. rewrite (IH a0 (or_introl eq_refl) (Ha a0 (or_introl eq_refl))).
  cbn [app]. apply IHa.
  - intros a Hin. exact (IH a (or_intror Hin)).
  - constructor. intros a Hin. exact (Ha a (or_intror Hin)).
  - intros a Hin. exact (Ha a (or_intror Hin)).
Qed.

Section PlainApply.
Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}.
Variables (G1d : forall x y : Gen1, {x = y} + {x <> y})
          (S1d : forall x y : Sk1, {x = y} + {x <> y})
          (G2d : forall x y : Gen2, {x = y} + {x <> y})
          (S2d : forall x y : Sk2, {x = y} + {x <> y}).

(* A transform whose generator images are plain sends plain terms to
   plain terms. *)
Lemma pfl_plain_apply (T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) :
  (forall g y, Spec.base_transform.tf_gen_img G1d T g = Some y -> pfl_plain y) ->
  forall t t', pfl_plain t -> Spec.base_transform.tf_apply G1d S1d T t = inl t' ->
  pfl_plain t'.
Proof.
  intros Hg t.
  induction t as [x|f args IH|a arg IH|k arg IH|g|s|ob ty]
    using Proofs.base_transform_id_comp.term_ind2; intros t' Hp Ht; inversion Hp; subst.
  - destruct (Proofs.base_transform_id_comp.tfa_sym_inv _ _ _ _ _ _ Ht) as (ys & Hys & ->).
    constructor. intros y Hy.
    destruct (Proofs.base_transform_id_comp.tfa_list_in _ _ _ _ _ Hys y Hy) as (x & Hx & Hxy).
    match goal with H : forall a, In a args -> pfl_plain a |- _ => exact (IH x Hx y (H x Hx) Hxy) end.
  - destruct (Proofs.base_transform_id_comp.tfa_att_inv _ _ _ _ _ _ Ht) as (b & Hb & ->).
    constructor. exact (IH b H0 Hb).
  - destruct (Proofs.base_transform_id_comp.tfa_fk_inv _ _ _ _ _ _ Ht) as (b & Hb & ->).
    constructor. exact (IH b H0 Hb).
  - exact (Hg g t' (Proofs.base_transform_id_comp.tfa_gen_inv _ _ _ _ _ Ht)).
Qed.

(* Composition on plain terms: T2 then T3 agrees with T1 on a plain
   term when it agrees on every generator. *)
Lemma pfl_plain_comp
    (T1 : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj)
    (T2 : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (T3 : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj) :
  (forall g x y z, Spec.base_transform.tf_gen_img G1d T2 g = Some x ->
     Spec.base_transform.tf_apply G2d S2d T3 x = inl y ->
     Spec.base_transform.tf_gen_img G1d T1 g = Some z -> y = z) ->
  forall t b c w, pfl_plain t ->
  Spec.base_transform.tf_apply G1d S1d T2 t = inl b ->
  Spec.base_transform.tf_apply G2d S2d T3 b = inl c ->
  Spec.base_transform.tf_apply G1d S1d T1 t = inl w -> c = w.
Proof.
  intros Hg t.
  induction t as [x|f args IH|a arg IH|k arg IH|g|s|ob ty]
    using Proofs.base_transform_id_comp.term_ind2; intros b c w Hp Hb Hc Hw;
    inversion Hp; subst.
  - destruct (Proofs.base_transform_id_comp.tfa_sym_inv _ _ _ _ _ _ Hb) as (bs & Hbs & ->).
    destruct (Proofs.base_transform_id_comp.tfa_sym_inv _ _ _ _ _ _ Hc) as (cs & Hcs & ->).
    destruct (Proofs.base_transform_id_comp.tfa_sym_inv _ _ _ _ _ _ Hw) as (ws & Hws & ->).
    f_equal.
    match goal with H : forall a, In a args -> pfl_plain a |- _ => rename H into Hpa end.
    clear Hp Hb Hc Hw.
    revert bs cs ws Hbs Hcs Hws.
    induction args as [|a0 args IHa]; intros bs cs ws Hbs Hcs Hws.
    + apply Proofs.base_transform_id_comp.tfa_list_nil_inv in Hbs. subst bs.
      apply Proofs.base_transform_id_comp.tfa_list_nil_inv in Hcs.
      apply Proofs.base_transform_id_comp.tfa_list_nil_inv in Hws. congruence.
    + destruct (Proofs.base_transform_id_comp.tfa_list_cons_inv _ _ _ _ _ _ Hbs)
        as (b0 & bs' & -> & Hb0 & Hbs').
      destruct (Proofs.base_transform_id_comp.tfa_list_cons_inv _ _ _ _ _ _ Hcs)
        as (c0 & cs' & -> & Hc0 & Hcs').
      destruct (Proofs.base_transform_id_comp.tfa_list_cons_inv _ _ _ _ _ _ Hws)
        as (w0 & ws' & -> & Hw0 & Hws').
      f_equal.
      * exact (IH a0 (or_introl eq_refl) b0 c0 w0 (Hpa a0 (or_introl eq_refl)) Hb0 Hc0 Hw0).
      * refine (IHa _ _ bs' cs' ws' Hbs' Hcs' Hws').
        -- intros a Hin. exact (IH a (or_intror Hin)).
        -- intros a Hin. exact (Hpa a (or_intror Hin)).
  - destruct (Proofs.base_transform_id_comp.tfa_att_inv _ _ _ _ _ _ Hb) as (b1 & Hb1 & ->).
    destruct (Proofs.base_transform_id_comp.tfa_att_inv _ _ _ _ _ _ Hc) as (c1 & Hc1 & ->).
    destruct (Proofs.base_transform_id_comp.tfa_att_inv _ _ _ _ _ _ Hw) as (w1 & Hw1 & ->).
    f_equal. exact (IH b1 c1 w1 H0 Hb1 Hc1 Hw1).
  - destruct (Proofs.base_transform_id_comp.tfa_fk_inv _ _ _ _ _ _ Hb) as (b1 & Hb1 & ->).
    destruct (Proofs.base_transform_id_comp.tfa_fk_inv _ _ _ _ _ _ Hc) as (c1 & Hc1 & ->).
    destruct (Proofs.base_transform_id_comp.tfa_fk_inv _ _ _ _ _ _ Hw) as (w1 & Hw1 & ->).
    f_equal. exact (IH b1 c1 w1 H0 Hb1 Hc1 Hw1).
  - exact (Hg g b c w (Proofs.base_transform_id_comp.tfa_gen_inv _ _ _ _ _ Hb) Hc
             (Proofs.base_transform_id_comp.tfa_gen_inv _ _ _ _ _ Hw)).
Qed.

End PlainApply.


Section Long.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable cls_enum : Cls -> option (list Obj).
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
Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variables fuel size : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.

Local Abbreviation PART := (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
Local Abbreviation ELEM := (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).
Local Abbreviation PI := (@Spec.pi_inst.pi_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP).
Local Abbreviation LKP t := (Spec.base_saturate.key_lookup En2_eq_dec t
    (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o))).
Local Abbreviation GENS P := (Spec.base_instance.inst_gens
    (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))).
Local Abbreviation TS := (Spec.base_mapping.map_dst M).
Local Abbreviation DIR := (Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI).
Local Abbreviation DYR := (Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
    Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec dY).
Local Abbreviation EQI w v := (Spec.pi_universal.pu_eqI java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o w v).
Local Abbreviation IMG a g := (Spec.base_transform.tf_sk_img
    (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) (Spec.pi_inst.pe_tf a) g).
Local Abbreviation REL P P' ks alpha := (Proofs.pi_fk_path_comp_reduce.pfc_rel V Ty Sym En1 Fk1
    Att1 En2 Fk2 Att2 Gen Sk Obj En1_eq_dec Fk2_eq_dec P P' ks alpha).
Local Abbreviation THI ts := (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec IP
    (Spec.pi_inst.po_declared o) ts).
Local Abbreviation SORTI th w := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th [] w).

(* PREMISE (I side). Every type with an accepted external value, or
   with a value that o declares, has a closed term in I's theory with
   o's declared values and the values of any terms ts declared. *)
Definition pfl_inhab_I : Prop :=
  forall (ob : Obj) (ty : Ty) (ts : list (term V Ty Sym Fk1 Att1 Gen Sk Obj)),
    (pfl_java_ok java_tys obj_test Ty_eq_dec ob ty
     \/ In (ob, ty) (Spec.pi_inst.po_declared o)) ->
    Spec.declare_conservative_inhabited.dci_inhabited V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (THI ts) ty.

(* PREMISE (Delta side). For every part P of o, every type with an
   accepted external value has a closed term in the theory of
   D = Delta_M(y(pp_en P)) with the values of any terms ts declared. *)
Definition pfl_inhab_D : Prop :=
  forall (P : PART), In P (Spec.pi_inst.po_parts o) ->
  forall (ob : Obj) (ty : Ty)
         (ts : list (term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
                        (Spec.base_talg.talg_gen Empty_set Att2) Obj)),
    pfl_java_ok java_tys obj_test Ty_eq_dec ob ty ->
    Spec.declare_conservative_inhabited.dci_inhabited V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
         (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)) [] ts) ty.

(* At the null x'.att of P': beta's value w and alpha's value v at
   x.att, x the row y(ks) sends x' to, exist and are EQI-equal. *)
Definition pfl_agree_at (P P' : PART) (ks : list Fk2) (alpha beta : ELEM)
    (x' : nat) (att : Att2) : Prop :=
  exists x w v,
    pfc_path_row Fk2_eq_dec P P' ks x' = Some x
    /\ IMG beta (inr (x', att)) = Some w
    /\ IMG alpha (inr (x, att)) = Some v
    /\ EQI w v.

(*... at every null of P''s plan. *)
Definition pfl_agree (P P' : PART) (ks : list Fk2) (alpha beta : ELEM) : Prop :=
  forall x' att, In (inr (x', att)) (map fst (Spec.pi_inst.pp_plan P')) ->
    pfl_agree_at P P' ks alpha beta x' att.

(* THE GAP, at this setting: the plan-fixed nulls, along any path. *)
Definition pfl_fixed_step : Prop :=
  forall t j (P : PART) (alpha : ELEM) ks t' j' (P' : PART) (beta : ELEM) x' att s,
    LKP t = Some P -> nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
    pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some t' ->
    LKP t' = Some P' -> nth_error (Spec.pi_inst.pp_elems P') j' = Some beta ->
    Forall2 (REL P P' ks alpha) (GENS P') (Spec.pi_inst.pe_assign beta) ->
    Spec.base_saturate.key_lookup (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
      (inr (x', att)) (Spec.pi_inst.pp_plan P') = Some (Some s) ->
    pfl_agree_at P P' ks alpha beta x' att.

(* Transitivity of EQI between null images (sorted at one type), the
   middle term's values dropped with pfl_inhab_I. *)
Lemma pfl_eqI_trans (HiI : pfl_inhab_I) w m v ty :
  EQI w m -> EQI m v ->
  (forall us, SORTI (THI us) w = Some (inl ty)) ->
  (forall us, SORTI (THI us) v = Some (inl ty)) ->
  EQI w v.
Proof.
  intros H1 H2 Sw Sv.
  pose proof (Proofs.pu_eq_with_trans.pu_eq_with_trans_proof _ _ _ _ _ _ _ _ _ _
                java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP
                (Spec.pi_inst.po_declared o) w m v H1 H2) as H.
  unfold Spec.pi_universal.pu_eqI, Spec.pi_universal.pu_eq_with.
  refine (Proofs.declare_conservative_inhabited.declare_conservative_inhabited_th_with_proof
            _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP
            (Spec.pi_inst.po_declared o) (Spec.pi_inst.po_declared o) [w; v] [w; m; v]
            [] w v _ _ _ H).
  - intros p Hp. unfold Spec.declare_monotone.dm_declared in Hp.
    apply in_app_or in Hp. destruct p as [ob ty0]. cbn [snd].
    apply (HiI ob ty0 [w; v]). destruct Hp as [Hp|Hp]; [right; exact Hp|left].
    unfold Spec.pi_universal.pu_term_values in Hp. apply filter_In in Hp.
    exact (pfl_accepted_java _ _ _ _ (ob, ty0) (proj2 Hp)).
  - exists (inl ty). exact (Sw [w; v]).
  - exists (inl ty). exact (Sv [w; v]).
Qed.


(* ------------------------------------------------------------------ *)
(* The plan's terms are plain, and the plan's question is well sorted. *)
(* ------------------------------------------------------------------ *)

Local Abbreviation PAS := (Spec.pi_apply_all_sorted.pas_level V_eq_dec Ty_eq_dec
  Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec).
Local Abbreviation NEW l ts := (Spec.pi_inst.pi_new V Ty Sym En1 Fk1 Att1 Att2 Obj
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec
  Obj_eq_dec l ts).
Local Abbreviation APL D l := (Spec.pi_inst.pi_apply_all V Ty Sym En1 Fk1 Att1
  Att2 Obj Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec D l).
Local Abbreviation PLAIN l := (forall p, In p l -> pfl_plain (fst p)).

Lemma pfl_new_in l ts p : In p (NEW l ts) -> In p ts.
Proof.
  revert l. induction ts as [|p0 ts IH]; intros l H; [exact H|].
  cbn [Spec.pi_inst.pi_new] in H.
  destruct (Spec.pi_inst.pi_tm_mem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) in H.
  - right. exact (IH _ H).
  - destruct H as [H|H]; [left; exact H|right; exact (IH _ H)].
Qed.

Lemma pfl_args_in l tys us u :
  In us (Spec.pi_inst.pi_args V Ty Sym En1 Fk1 Att1 Att2 Obj Ty_eq_dec En1_eq_dec l tys) ->
  In u us -> exists p, In p l /\ u = fst p.
Proof.
  revert us. induction tys as [|ty tys IH]; intros us Hus Hu.
  - cbn [Spec.pi_inst.pi_args] in Hus. destruct Hus as [<-|[]]. destruct Hu.
  - cbn [Spec.pi_inst.pi_args] in Hus. apply in_flat_map in Hus.
    destruct Hus as (p & Hp & Hus).
    destruct (Spec.pi_inst.pi_sort_eqb _ _ _ _ _ _) in Hus; [|destruct Hus].
    apply in_map_iff in Hus. destruct Hus as (r & <- & Hr).
    destruct Hu as [<-|Hu]; [exists p; split; [exact Hp|reflexivity]|].
    exact (IH r Hr Hu).
Qed.

Lemma pfl_apl_plain D l : PLAIN l -> PLAIN (APL D l).
Proof.
  intros Hl p Hp. unfold Spec.pi_inst.pi_apply_all in Hp.
  apply in_app_or in Hp. destruct Hp as [Hp|Hp].
  { apply in_map_iff in Hp. destruct Hp as (q & <- & _). constructor. }
  apply in_app_or in Hp. destruct Hp as [Hp|Hp].
  { apply in_flat_map in Hp. destruct Hp as ([fk [src dst]] & _ & Hp).
    apply in_flat_map in Hp. destruct Hp as (q & Hq & Hp).
    destruct (Spec.pi_inst.pi_sort_eqb _ _ _ _ _ _) in Hp; [|destruct Hp].
    destruct Hp as [<-|[]]. constructor. exact (Hl q Hq). }
  apply in_app_or in Hp. destruct Hp as [Hp|Hp].
  { apply in_flat_map in Hp. destruct Hp as ([fk [src dst]] & _ & Hp).
    apply in_flat_map in Hp. destruct Hp as (q & Hq & Hp).
    destruct (Spec.pi_inst.pi_sort_eqb _ _ _ _ _ _) in Hp; [|destruct Hp].
    destruct Hp as [<-|[]]. constructor. exact (Hl q Hq). }
  apply in_flat_map in Hp. destruct Hp as ([f [args ty]] & _ & Hp).
  apply in_map_iff in Hp. destruct Hp as (us & <- & Hus). constructor.
  intros a Ha. destruct (pfl_args_in _ _ _ _ Hus Ha) as (q & Hq & ->). exact (Hl q Hq).
Qed.

Lemma pfl_level_plain D n : PLAIN (PAS D n).
Proof.
  induction n as [|n IH]; cbn [Spec.pi_apply_all_sorted.pas_level]; [intros p []|].
  intros p Hp. apply in_app_or in Hp. destruct Hp as [Hp|Hp]; [exact (IH p Hp)|].
  exact (pfl_apl_plain D _ IH p (pfl_new_in _ _ _ Hp)).
Qed.

Local Abbreviation RD := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
Local Abbreviation YD := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).
Local Abbreviation DPRES P := (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)).
Local Abbreviation SORTD th u := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec RD YD Obj_eq_dec En1_eq_dec th [] u).

(* A plan entry (g, Some s) of a part: the question null g = s is well
   sorted in D's own theory, and s is plain. *)
Lemma pfl_plan_info (P : PART) g s :
  PI = Spec.pi_inst.pi_ok o -> In P (Spec.pi_inst.po_parts o) ->
  In (g, Some s) (Spec.pi_inst.pp_plan P) ->
  Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec RD YD Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage (DPRES P)))
    [] (t_sk g) s
  /\ pfl_plain s.
Proof.
  intros Hrun HP Hpl.
  apply Proofs.pi_plan_fixed_given_faithful.part_inv3 in Hrun. destruct Hrun as (IT & _ & Hp).
  destruct (Hp P HP) as (t & YT & DO & pl & cs & Hprep & HPd & HPt & HPl & _).
  apply Proofs.pi_plan_fixed_given_faithful.pfg_prep in Hprep as (YA & E1 & E2 & E3 & Hplan).
  rewrite HPl in Hpl.
  unfold Spec.pi_inst.pi_plan in Hplan.
  destruct (Proofs.pi_plan_fixed_given_faithful.pfg_pmap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (g, Some s) pl Hplan Hpl) as ((g' & ty) & Hin & Hf).
  cbn [fst snd] in Hf.
  apply Proofs.pi_plan_fixed_given_faithful.pfg_pbind in Hf as (r & Hr & Hf2).
  cbn beta in Hf2; cbn in Hf2.
  assert (Hgr : g' = g /\ r = Some s) by (inversion Hf2; subst; split; reflexivity).
  destruct Hgr as [Hg Hrs]. subst g' r.
  destruct (Proofs.pi_plan_fixed_given_faithful.pfg_top _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ Hr) as (j' & so & Hnew & Hsort & Hq).
  pose proof (Proofs.pi_apply_all_sorted.pi_apply_all_sorted_proof V Ty Sym En1 Fk1
    Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t YT YA DO
    E1 E2 E3) as HA.
  cbn zeta in HA.
  destruct HA as (_ & _ & H3).
  pose proof (H3 j' g ty s so Hin Hnew Hsort) as HQ.
  rewrite HPd. split; [exact HQ|].
  exact (pfl_apl_plain _ _ (pfl_level_plain _ j') (s, so) (pfl_new_in _ _ _ Hnew)).
Qed.

Local Abbreviation FULL f :=(f V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o).

Section Inner.
Hypothesis Hpi : PI = Spec.pi_inst.pi_ok o.
Hypothesis HdI : DIR.
Hypothesis HdY : DYR.
Hypothesis Hsch : Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M.
Hypothesis HS : NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)).

Let Hans := Proofs.pi_fk_path_comp_want.pfw_dY_right V Ty Sym En2 Fk2 Att2 Obj Cls
              java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec dY fuel HdY.

(* Both values at a plan null of P', and its row x in P, exist and are
   sorted at one type. *)
Lemma pfl_sorted t (P : PART) (alpha : ELEM) ks t' (P' : PART) (beta : ELEM) x' att :
  LKP t = Some P -> In alpha (Spec.pi_inst.pp_elems P) ->
  pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some t' ->
  LKP t' = Some P' -> In beta (Spec.pi_inst.pp_elems P') ->
  In (inr (x', att)) (map fst (Spec.pi_inst.pp_plan P')) ->
  exists ty x w v,
    pfc_path_row Fk2_eq_dec P P' ks x' = Some x
    /\ IMG beta (inr (x', att)) = Some w
    /\ IMG alpha (inr (x, att)) = Some v
    /\ (forall us, SORTI (THI us) w = Some (inl ty))
    /\ (forall us, SORTI (THI us) v = Some (inl ty)).
Proof.
  intros HP Ha Hend HP' Hb Hin.
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part t P Hpi HP) as (_ & HT & _).
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part t' P' Hpi HP') as (_ & HT' & N1' & _).
  destruct (N1' x' att Hin) as (en & ty & Hen & Hx' & Hatt).
  destruct (Proofs.pi_fk_path_comp_want.pfw_path_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Obj_eq_dec dY fuel M P P' t t' ks x' en Hans HT HT' Hend Hx') as (x & Hrow & Hx).
  destruct (FULL Proofs.pi_fk_path_comp_short.pfs_img t' P' beta en x' att ty
              Hpi HdI Hsch HP' Hb Hen Hx' Hatt) as (w & Hw & Sw).
  destruct (FULL Proofs.pi_fk_path_comp_short.pfs_img t P alpha en x att ty
              Hpi HdI Hsch HP Ha Hen Hx Hatt) as (v & Hv & Sv).
  exists ty, x, w, v. repeat split; assumption.
Qed.

(* The empty path: every null agrees with itself. *)
Lemma pfl_agree_nil t (P : PART) (alpha : ELEM) :
  LKP t = Some P -> In alpha (Spec.pi_inst.pp_elems P) ->
  pfl_agree P P [] alpha alpha.
Proof.
  intros HP Ha x' att Hin.
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part t P Hpi HP) as (_ & HT & N1 & _).
  destruct (N1 x' att Hin) as (en & ty & Hen & Hx' & Hatt).
  destruct (Proofs.ytab_nf_compose.ytab_nf_repr_proof V Ty En2 Sym Fk2 Att2 unit Empty_set
              Obj En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel TS tt t
              (Spec.pi_inst.pp_ytab P) en x' HT Hx') as (r & Hr & Hnf).
  destruct (FULL Proofs.pi_fk_path_comp_short.pfs_img t P alpha en x' att ty
              Hpi HdI Hsch HP Ha Hen Hx' Hatt) as (v & Hv & Hs).
  exists x', v, v. split; [|split; [exact Hv|split; [exact Hv|]]].
  - unfold pfc_path_row. rewrite Hr. cbn [pfc_shift fold_right]. rewrite Hnf. reflexivity.
  - unfold Spec.pi_universal.pu_eqI, Spec.pi_universal.pu_eq_with.
    apply Spec.base_decide_sound.pv_refl with (s := inl ty).
    + intros x0 s0 Hin0. destruct Hin0.
    + exact (Hs [v; v]).
Qed.

(* Rows compose along ks0 then k. *)
Lemma pfl_row_compose t tm t' (P Pm P' : PART) ks0 k x' x1 x :
  LKP t = Some P -> LKP tm = Some Pm -> LKP t' = Some P' ->
  pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks0 = Some tm ->
  pfc_path_end En2_eq_dec Fk2_eq_dec TS tm [k] = Some t' ->
  pfc_path_row Fk2_eq_dec Pm P' [k] x' = Some x1 ->
  pfc_path_row Fk2_eq_dec P Pm ks0 x1 = Some x ->
  pfc_path_row Fk2_eq_dec P P' (ks0 ++ [k]) x' = Some x.
Proof.
  intros HP HPm HP' Hend0 Hend1 H1 H2.
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part t P Hpi HP) as (_ & HT & _).
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part tm Pm Hpi HPm) as (_ & HTm & _).
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part t' P' Hpi HP') as (_ & HT' & _).
  unfold pfc_path_row in *.
  destruct (Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P') x') as [rep|] eqn:Hr;
    [|discriminate H1].
  destruct (Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab Pm) x1) as [rep'|] eqn:Hr';
    [|discriminate H2].
  rewrite <- (Proofs.ytab_nf_compose.ytab_nf_compose_proof V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec
                dY fuel TS t tm t' (Spec.pi_inst.pp_ytab P) (Spec.pi_inst.pp_ytab Pm)
                (Spec.pi_inst.pp_ytab P') ks0 k x' x1 rep rep' HT HTm HT'
                (fun Z q _ Hq => Hans Z q Hq) (fun Z q _ Hq => Hans Z q Hq)
                Hend0 Hend1 Hr H1 Hr').
  exact H2.
Qed.

(* The induction on the path term: agreement at every plan null of the
   row the path reaches, given the gap (plan-fixed nulls) and
   pfl_inhab_I (transitivity across the middle row). *)
Lemma pfl_agree_path (Hfix : pfl_fixed_step) (HiI : pfl_inhab_I)
    (x : V) (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) :
  forall ks t j (P : PART) (alpha : ELEM) t' j' (P' : PART) (beta : ELEM),
  LKP t = Some P -> nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
  pfc_path_fks V_eq_dec x u = Some ks ->
  pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some t' ->
  Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x (t, j) u
    = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j')) ->
  LKP t' = Some P' -> nth_error (Spec.pi_inst.pp_elems P') j' = Some beta ->
  pfl_agree P P' ks alpha beta.
Proof.
  induction u as [v| | |k a IH| | |];
    intros ks t j P alpha t' j' P' beta HP Ha Hks Hend Hev HP' Hb;
    cbn [pfc_path_fks] in Hks; try discriminate Hks.
  - destruct (V_eq_dec v x) as [->|]; [|discriminate Hks].
    injection Hks as <-. cbn [pfc_path_end] in Hend. injection Hend as <-.
    cbn [Spec.pi_fk_sound.pfs_eval] in Hev.
    destruct (V_eq_dec x x) as [_|n]; [|contradiction].
    assert (Hj : j' = j) by congruence. subst j'.
    rewrite HP in HP'. injection HP' as <-. rewrite Ha in Hb. injection Hb as <-.
    exact (pfl_agree_nil t P alpha HP (nth_error_In _ _ Ha)).
  - destruct (pfc_path_fks V_eq_dec x a) as [ks0|] eqn:Ha0; [|discriminate Hks].
    injection Hks as <-.
    assert (Hks : pfc_path_fks V_eq_dec x (t_fk k a) = Some (ks0 ++ [k])).
    { cbn [pfc_path_fks]. rewrite Ha0. reflexivity. }
    destruct (Proofs.pi_fk_path_comp_reduce.pfc_path_end_snoc En2_eq_dec Fk2_eq_dec _ ks0 k t t' Hend)
      as (tm & Hend0 & Hk).
    assert (Hend1 : pfc_path_end En2_eq_dec Fk2_eq_dec TS tm [k] = Some t').
    { cbn [pfc_path_end]. rewrite Hk.
      destruct (En2_eq_dec tm tm) as [_|n]; [reflexivity|contradiction]. }
    destruct (Proofs.pi_fk_path_comp_reduce.pfc_reach java_tys obj_test cls_enum V_eq_dec
                Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o x a Hpi
                ks0 t j P alpha tm HP Ha Ha0 Hend0) as (jm & Pm & gamma & Hevm & HPm & Hgm).
    pose proof (IH ks0 t j P alpha tm jm Pm gamma HP Ha eq_refl Hend0 Hevm HPm Hgm) as HA0.
    destruct (Proofs.pi_fk_path_comp_reduce.pfc_step_exists java_tys obj_test cls_enum V_eq_dec
                Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o tm jm Pm
                gamma k t' Hpi HPm Hgm Hk) as (l & j1 & Hl & Hk1).
    pose proof Hev as Hev0.
    cbn [Spec.pi_fk_sound.pfs_eval] in Hev. rewrite Hevm in Hev.
    unfold Spec.pi_universal.pu_key_eq_dec in Hev. rewrite Hl, Hk1 in Hev.
    assert (Hj : j' = j1) by congruence. subst j'.
    destruct (FULL Proofs.pi_fk_path_comp_reduce.pfc_reach_rel x (t_fk k a) Hpi HdY HS
                (ks0 ++ [k]) t j P alpha t' HP Ha Hks Hend)
      as (j2 & P2 & beta2 & Hev2 & HP2 & Hb2 & HF).
    assert (Hj2 : j2 = j1) by congruence. subst j2.
    rewrite HP' in HP2. injection HP2 as <-. rewrite Hb in Hb2. injection Hb2 as <-.
    intros x' att Hin.
    destruct (pfl_key_some (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) _ _ Hin)
      as [[s|] Hlk].
    + exact (Hfix t j P alpha (ks0 ++ [k]) t' j1 P' beta x' att s
               HP Ha Hend HP' Hb HF Hlk).
    + assert (Hfree : In (inr (x', att))
                (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj
                   (Spec.pi_inst.pp_plan P'))).
      { unfold Spec.pi_inst.pi_free. apply in_map_iff.
        exists (inr (x', att), None). split; [reflexivity|].
        apply filter_In. split; [|reflexivity].
        exact (Proofs.pi_fk_target_sound.pft_key_lookup_in _ _ _ _ _ _ Hlk). }
      destruct (FULL Proofs.pi_fk_path_comp_short.pfs_want_one tm jm Pm gamma l k t' j1
                  P' beta Hpi HdI HdY Hsch HPm Hgm Hl Hk1 HP' Hb Hend1)
        as (want & Hw & HAw).
      pose proof Hw as Hw'. unfold pfc_pre_want in Hw'.
      apply Proofs.pi_fk_path_comp_short.pfs_omap_Forall2 in Hw'.
      destruct (pfl_forall2_in_l _ _ _ _ Hw' Hfree) as ([g0 v1] & Hin1 & Hf).
      cbv beta iota in Hf.
      destruct (pfc_path_row Fk2_eq_dec Pm P' [k] x') as [x1|] eqn:Hr1;
        [|discriminate Hf].
      destruct (IMG gamma (inr (x1, att))) as [v1'|] eqn:Hv1;
        [|discriminate Hf].
      injection Hf as Hg0 Hv0. subst g0 v1'.
      destruct (HAw (inr (x', att)) v1 Hin1) as (w & Hwimg & Heq1).
      destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part tm Pm Hpi HPm)
        as (HPmin & _ & _).
      assert (Hinm : In (inr (x1, att)) (map fst (Spec.pi_inst.pp_plan Pm))).
      { rewrite <- (FULL Proofs.pi_fk_path_comp_want.pfw_alpha_keys Pm gamma Hpi HPmin
                      (nth_error_In _ _ Hgm)).
        exact (pfl_assoc_in _ _ _ _ Hv1). }
      destruct (HA0 x1 att Hinm) as (xr & w2 & v & Hrow0 & Hw2 & Hv & Heq2).
      rewrite Hv1 in Hw2. injection Hw2 as <-.
      destruct (pfl_sorted t P alpha (ks0 ++ [k]) t' P' beta x' att HP
                  (nth_error_In _ _ Ha) Hend HP' (nth_error_In _ _ Hb) Hin)
        as (ty & x0 & w0 & v0 & Hr0 & Hw0 & Hv00 & Sw & Sv).
      rewrite (pfl_row_compose t tm t' P Pm P' ks0 k x' x1 xr HP HPm HP' Hend0 Hend1
                 Hr1 Hrow0) in Hr0.
      injection Hr0 as <-.
      rewrite Hwimg in Hw0. injection Hw0 as <-.
      rewrite Hv in Hv00. injection Hv00 as <-.
      exists xr, w, v. split; [|split; [exact Hwimg|split; [exact Hv|]]].
      * exact (pfl_row_compose t tm t' P Pm P' ks0 k x' x1 xr HP HPm HP' Hend0 Hend1
                 Hr1 Hrow0).
      * exact (pfl_eqI_trans HiI w v1 v ty Heq1 Heq2 Sw Sv).
Qed.

(* Agreement at the free nulls is the want part. *)
Lemma pfl_want_of_agree t (P : PART) (alpha : ELEM) ks t' (P' : PART) (beta : ELEM) :
  LKP t = Some P -> In alpha (Spec.pi_inst.pp_elems P) ->
  pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some t' ->
  LKP t' = Some P' ->
  pfl_agree P P' ks alpha beta ->
  exists want,
    pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' ks alpha = Some want
    /\ forall g v, In (g, v) want -> exists w, IMG beta g = Some w /\ EQI w v.
Proof.
  intros HP Ha Hend HP' HA.
  destruct (FULL Proofs.pi_fk_path_comp_want.pfc_want_exists t P alpha ks t' P'
              Hpi HdY HP Ha HP' Hend) as (want & Hw).
  exists want. split; [exact Hw|]. intros g v Hin.
  destruct (Proofs.pi_fk_path_comp_want.pfc_want_entry V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Fk2_eq_dec Att2_eq_dec P P' ks alpha want g v Hw Hin)
    as (x' & att & x & -> & Hfree & Hrow & Hv).
  destruct (HA x' att (Proofs.pi_fk_path_comp_want.pfw_free_in _ _ Hfree))
    as (x0 & w & v0 & Hrow0 & Hw0 & Hv0 & Heq).
  rewrite Hrow in Hrow0. injection Hrow0 as <-.
  rewrite Hv in Hv0. injection Hv0 as <-.
  exists w. split; [exact Hw0|exact Heq].
Qed.

End Inner.

Local Abbreviation FAITH fk_var := (Spec.pi_plan_fixed_given_faithful.ppf_delta_faithful
    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M).
Local Abbreviation SETTING fk_var := (Spec.pi_universal.pu_setting_pi java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o).

Local Abbreviation THD P js ts := (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
    P js ts).
Local Abbreviation EQD P js a b := (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec RD YD Obj_eq_dec En1_eq_dec P js a b).

(* A sort in D's own theory is a sort in D's theory with any values
   declared. *)
Lemma pfl_so_lift (D : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                     (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj)
    u x :
  SORTD (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage D)) u = Some x ->
  forall js ts, SORTD (THD D js ts) u = Some x.
Proof.
  intros H js ts. unfold Spec.pi_universal.pu_th_with.
  eapply Proofs.pi_values_complete_lemmas.pvc_so_mono; [|exact H].
  apply Proofs.pi_values_complete_lemmas.pvc_col_le_th.
  apply Proofs.pi_values_complete_lemmas.pvc_le_pdc.
Qed.

(* Step B: at a plan entry (g, Some s) of a part P, g = s in D's own
   theory (pi_plan_fixed_given_faithful, then ppf_y_values dropped with
   pfl_inhab_D); both sides sorted at one sort in every D theory; s
   plain. *)
Lemma pfl_plan_eq_D fk_var (Hset : SETTING fk_var) (Hfa : FAITH fk_var)
    (HiD : pfl_inhab_D) (P : PART) g s :
  In P (Spec.pi_inst.po_parts o) ->
  In (g, Some s) (Spec.pi_inst.pp_plan P) ->
  EQD (DPRES P) [] (t_sk g) s
  /\ (exists x, forall js ts, SORTD (THD (DPRES P) js ts) (t_sk g) = Some x
                          /\ SORTD (THD (DPRES P) js ts) s = Some x)
  /\ pfl_plain s.
Proof.
  intros HP Hpl.
  destruct Hset as (Hs1 & Hs2 & Hts & Hmw & _ & _ & _ & _ & Hdr & Hpi).
  destruct (pfl_plan_info P g s Hpi HP Hpl) as ((_ & x & Sx & Sy) & Hplain).
  assert (HS : forall js ts, SORTD (THD (DPRES P) js ts) (t_sk g) = Some x
                          /\ SORTD (THD (DPRES P) js ts) s = Some x).
  { intros js ts. split; apply pfl_so_lift; assumption. }
  split; [|split; [exists x; exact HS|exact Hplain]].
  pose proof (Proofs.pi_plan_fixed_given_faithful.pi_plan_fixed_given_faithful_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size
                M IP o P g s Hs1 Hs2 Hts Hmw Hdr Hfa Hpi HP Hpl) as Heq.
  refine (Proofs.declare_conservative_inhabited.declare_conservative_inhabited_eq_with_proof
            _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec RD YD Obj_eq_dec En1_eq_dec (DPRES P)
            [] _ (t_sk g) s _ _ _ Heq).
  - intros p Hp. unfold Spec.pi_plan_fixed_provable.ppf_y_values in Hp.
    unfold Spec.pi_universal.pu_term_values in Hp. apply filter_In in Hp.
    exact (HiD P HP (fst p) (snd p) _ (pfl_accepted_java _ _ _ _ p (proj2 Hp))).
  - exists x. exact (proj1 (HS [] _)).
  - exists x. exact (proj2 (HS [] _)).
Qed.

Local Abbreviation TFA T u := (Spec.base_transform.tf_apply RD YD T u).
Local Abbreviation SORTW P js u := (Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec RD YD Obj_eq_dec En1_eq_dec P js u).
Local Abbreviation DMV P := (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test
    Ty_eq_dec P).

(* The part keyed by t is at entity t. *)
Lemma pfl_lkp_en t (P : PART) : LKP t = Some P -> Spec.pi_inst.pp_en P = t.
Proof.
  intro HP. apply Proofs.pi_fk_target_sound.pft_key_lookup_in in HP. apply in_map_iff in HP.
  destruct HP as (q & Hq & _). injection Hq as Hen Hq. subst q. exact Hen.
Qed.

(* The runs of a part. *)
Lemma pfl_runs t (P : PART) :
  PI = Spec.pi_inst.pi_ok o -> LKP t = Some P ->
  exists YA,
    Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      dY fuel (Spec.base_mapping.map_dst M) tt t
      = Spec.pi_repr.rr_ok (Spec.pi_inst.pp_ytab P)
    /\ Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M)
      (Spec.base_collage.inst_collage
         (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst M) tt t))
      (Spec.pi_inst.pp_ytab P) = Spec.base_talg.ta_ok YA
    /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      M (Spec.pi_inst.pp_ytab P) YA = Spec.delta_inst.dl_ok (Spec.pi_inst.pp_delta P).
Proof.
  intros Hpi HP.
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part t P Hpi HP) as (HPin & HT & _).
  pose proof (pfl_lkp_en t P HP) as Hen.
  pose proof Hpi as Hpi'.
  apply Proofs.pi_plan_fixed_given_faithful.part_inv3 in Hpi'. destruct Hpi' as (IT & _ & Hp).
  destruct (Hp P HPin) as (t0 & YT & DO & pl & cs & Hprep & HPd & HPt & _ & _).
  apply Proofs.pi_plan_fixed_given_faithful.pfg_prep in Hprep as (YA & E1 & E2 & E3 & _).
  rewrite HPt in Hen. subst t0.
  rewrite HT in E1. injection E1 as E1. rewrite <- E1 in E2, E3.
  exists YA. rewrite HPd. split; [exact HT|]. split; [exact E2|exact E3].
Qed.

(* Step C: Delta_M(y(ks)) from the part P' at t' to the part P at t. *)
Lemma pfl_shift fk_var (Hset : SETTING fk_var) t t' ks (P P' : PART) :
  LKP t = Some P -> LKP t' = Some P' ->
  pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some t' ->
  exists h,
    Spec.delta_pres_shift_eqs.dpse_tf Fk2_eq_dec (Spec.pi_inst.pp_ytab P)
      (Spec.pi_inst.pp_ytab P') ks (DPRES P') (DPRES P) = Some h
    /\ forall a b s, SORTW (DPRES P') [] a = Some s -> EQD (DPRES P') [] a b ->
       exists a' b', TFA h a = inl a' /\ TFA h b = inl b'
         /\ EQD (DPRES P) (DMV (DPRES P')) a' b'
         /\ SORTW (DPRES P) (DMV (DPRES P')) a' = Some s
         /\ SORTW (DPRES P) (DMV (DPRES P')) b' = Some s.
Proof.
  intros HP HP' Hend.
  destruct Hset as (Hs1 & Hs2 & Hts & Hmw & _ & _ & _ & _ & HdY & Hpi).
  pose proof (Proofs.pi_fk_path_comp_want.pfw_dY_right V Ty Sym En2 Fk2 Att2 Obj Cls
              java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec dY fuel HdY) as Hans.
  destruct (pfl_runs t P Hpi HP) as (YA & E1 & E2 & E3).
  destruct (pfl_runs t' P' Hpi HP') as (YAm & E1m & E2m & E3m).
  exact (Proofs.delta_pres_shift_eqs.delta_pres_shift_eqs_proof V Ty Sym En1 Fk1 Att1
           En2 Fk2 Att2 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
           Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M
           t t' ks _ _ YA YAm _ _ Hs2 Hts E1 E2 E3 E1m E2m E3m
           (fun Z q _ Hq => Hans Z q Hq) (fun Z q _ Hq => Hans Z q Hq) Hend).
Qed.

(* What the shift h does to labelled nulls and generators. *)
Lemma pfl_shift_img fk_var (Hset : SETTING fk_var) t t' ks (P P' : PART) h :
  LKP t = Some P -> LKP t' = Some P' ->
  pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some t' ->
  Spec.delta_pres_shift_eqs.dpse_tf Fk2_eq_dec (Spec.pi_inst.pp_ytab P)
    (Spec.pi_inst.pp_ytab P') ks (DPRES P') (DPRES P) = Some h ->
  (forall x' att a', TFA h (t_sk (inr (x', att))) = inl a' ->
     exists x, pfc_path_row Fk2_eq_dec P P' ks x' = Some x /\ a' = t_sk (inr (x, att)))
  /\ (forall r' y, Spec.base_transform.tf_gen_img RD h r' = Some y ->
     exists x en, pfc_path_row Fk2_eq_dec P P' ks (snd r') = Some x
       /\ y = t_gen (fst r', x)
       /\ In (r', en) (GENS P') /\ In ((fst r', x), en) (GENS P)).
Proof.
  intros HP HP' Hend Eh.
  pose proof Eh as Eh'.
  unfold Spec.delta_pres_shift_eqs.dpse_tf in Eh'.
  destruct (Spec.pi_fk_path_comp.pfc_omap _ (Spec.base_instance.inst_gens (DPRES P')))
    as [gs|] eqn:Eg; [|discriminate Eh'].
  destruct (Spec.pi_fk_path_comp.pfc_omap _ (Spec.base_instance.inst_sks (DPRES P')))
    as [ss|] eqn:Es; [|discriminate Eh'].
  injection Eh' as Eh'. subst h.
  split.
  - intros x' att a' Ha.
    apply Proofs.base_transform_id_comp.tfa_sk_inv in Ha.
    unfold Spec.base_transform.tf_sk_img in Ha. cbn [Spec.base_transform.tf_sks] in Ha.
    refine (match pfl_omap_assoc_inv YD _ _ _ _ _ _ Es Ha with
            | ex_intro _ a (conj _ Fa) => _ end).
    + intros [[e|[x0 a0]] ty0] q E; [destruct e|].
      unfold Spec.delta_pres_shift_eqs.dpse_sk_img in E. cbn [fst] in E.
      destruct (Spec.delta_pres_shift_eqs.dpse_row Fk2_eq_dec _ _ ks x0);
        [injection E as <-; reflexivity|discriminate E].
    + unfold Spec.delta_pres_shift_eqs.dpse_sk_img in Fa. cbn [fst] in Fa.
      rewrite (Proofs.delta_pres_shift_eqs.dpse_row_is_pfc_proof _ _ _ _ _ _ _ _ _ _ _ _
                 Fk2_eq_dec P P' ks x') in Fa.
      destruct (pfc_path_row Fk2_eq_dec P P' ks x') as [x|]; [|discriminate Fa].
      injection Fa as Fa. exists x. split; [reflexivity|symmetry; exact Fa].
  - intros r' y Hy.
    unfold Spec.base_transform.tf_gen_img in Hy. cbn [Spec.base_transform.tf_gens] in Hy.
    assert (Hf : forall (p : Spec.delta_inst.delta_row En1 * En1) q,
                   Spec.delta_pres_shift_eqs.dpse_gen_img (Fk1:=Fk1) (Att1:=Att1)
                   Fk2_eq_dec (Spec.pi_inst.pp_ytab P) (Spec.pi_inst.pp_ytab P') ks p = Some q ->
                   fst q = fst p).
    { intros [[e0 x0] e1] q E. unfold Spec.delta_pres_shift_eqs.dpse_gen_img in E.
      cbn [fst] in E.
      destruct (Spec.delta_pres_shift_eqs.dpse_row Fk2_eq_dec _ _ ks x0);
        [injection E as <-; reflexivity|discriminate E]. }
    destruct (pfl_omap_assoc_inv RD _ Hf _ _ _ _ Eg Hy) as (a & Ha & Fa).
    destruct Hset as (Hs1 & Hs2 & Hts & Hmw & _ & _ & _ & _ & HdY & Hpi).
    pose proof (Proofs.pi_fk_path_comp_want.pfw_dY_right V Ty Sym En2 Fk2 Att2 Obj Cls
                java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Obj_eq_dec dY fuel HdY) as Hans.
    destruct (pfl_runs t P Hpi HP) as (YA & E1 & E2 & E3).
    destruct (pfl_runs t' P' Hpi HP') as (YAm & E1m & E2m & E3m).
    pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                En2_eq_dec dY fuel _ t _ E1 (fun Z q _ Hq => Hans Z q Hq)) as SP.
    pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                En2_eq_dec dY fuel _ t' _ E1m (fun Z q _ Hq => Hans Z q Hq)) as SPm.
    rewrite Proofs.ytab_nf_compose_b.yb_pend in Hend.
    destruct (Proofs.delta_pres_shift_eqs_row.dpse_pres_gens_sks V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
                Obj_eq_dec M _ _ _ E3m) as [Egm _].
    assert (Hrow : In (r', a) (Spec.delta_inst.dlo_rows (Spec.pi_inst.pp_delta P'))).
    { rewrite <- Egm. exact Ha. }
    destruct (Proofs.delta_pres_shift_eqs_gap_struct.gs_gen
                (V_eq_dec:=V_eq_dec) (Ty_eq_dec:=Ty_eq_dec) (Sym_eq_dec:=Sym_eq_dec)
                (En1_eq_dec:=En1_eq_dec) (Fk1_eq_dec:=Fk1_eq_dec) (Att1_eq_dec:=Att1_eq_dec)
                (En2_eq_dec:=En2_eq_dec) (Fk2_eq_dec:=Fk2_eq_dec) (Att2_eq_dec:=Att2_eq_dec)
                (Obj_eq_dec:=Obj_eq_dec)
                (YT:=Spec.pi_inst.pp_ytab P) (YTm:=Spec.pi_inst.pp_ytab P') (YA:=YA) (YAm:=YAm)
                (DO:=Spec.pi_inst.pp_delta P) (DOm:=Spec.pi_inst.pp_delta P')
                (t:=t) (tm:=t') (ks:=ks) (M:=M) (dY:=dY) (fuel:=fuel)
                E1 E1m SP SPm E3 E3m Hend _ r' a Eh Hrow) as (x2 & Hg2 & Hl2).
    unfold Spec.base_transform.tf_gen_img in Hg2. cbn [Spec.base_transform.tf_gens] in Hg2.
    rewrite Hy in Hg2. injection Hg2 as Hg2. subst y.
    destruct r' as [en0 xm]. unfold Spec.delta_pres_shift_eqs.dpse_gen_img in Fa.
    cbn [fst] in Fa.
    rewrite (Proofs.delta_pres_shift_eqs.dpse_row_is_pfc_proof _ _ _ _ _ _ _ _ _ _ _ _
               Fk2_eq_dec P P' ks xm) in Fa.
    destruct (pfc_path_row Fk2_eq_dec P P' ks xm) as [x|] eqn:Ex; [|discriminate Fa].
    injection Fa; intros; subst.
    eexists _, _. cbn [fst snd]. split; [exact Ex|]. split; [reflexivity|].
    split; [exact Ha|]. exact (pfl_assoc_in_pair RD _ _ _ Hl2).
Qed.

(* A term with no external value keeps its sort when the declared
   lists change. *)
Lemma pfl_sort_move (D : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                     (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj)
    js1 ts1 js2 ts2 u x :
  Spec.base_collage.term_objs u = [] ->
  SORTD (THD D js1 ts1) u = Some x -> SORTD (THD D js2 ts2) u = Some x.
Proof.
  intros Hu E. unfold Spec.pi_universal.pu_th_with in E |- *.
  destruct (Proofs.pi_values_complete_lemmas.pvc_le_pdc D
              (js1 ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
                        (Spec.base_sig.sig_sorts
                           (Spec.base_collage.col_sig (Spec.base_collage.inst_collage D))) ts1))
    as (S1 & _ & A1 & F1 & G1 & K1 & _).
  destruct (Proofs.pi_values_complete_lemmas.pvc_le_pdc D
              (js2 ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
                        (Spec.base_sig.sig_sorts
                           (Spec.base_collage.col_sig (Spec.base_collage.inst_collage D))) ts2))
    as (S2 & _ & A2 & F2 & G2 & K2 & _).
  refine (Proofs.pi_plan_fixed_provable.g_so_objs V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec RD YD Obj_eq_dec _ _ [] u x _ _ _ _ _ _ E).
  - rewrite <- S1, <- S2. reflexivity.
  - rewrite <- F1, <- F2. reflexivity.
  - rewrite <- A1, <- A2. reflexivity.
  - rewrite <- G1, <- G2. reflexivity.
  - rewrite <- K1, <- K2. reflexivity.
  - intros o' ty Hin. rewrite Hu in Hin. destruct Hin.
Qed.

(* Dropping Dm's values from an equation of D between two terms with no
   external value, each sorted in some theory of D. *)
Lemma pfl_drop_D (HiD : pfl_inhab_D) (P : PART)
    (Dm : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
            (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj) a b xa xb js1 ts1 js2 ts2 :
  In P (Spec.pi_inst.po_parts o) ->
  Spec.base_collage.term_objs a = [] -> Spec.base_collage.term_objs b = [] ->
  SORTD (THD (DPRES P) js1 ts1) a = Some xa ->
  SORTD (THD (DPRES P) js2 ts2) b = Some xb ->
  EQD (DPRES P) (DMV Dm) a b -> EQD (DPRES P) [] a b.
Proof.
  intros HP Ha Hb Sa Sb Heq.
  refine (Proofs.declare_conservative_inhabited.declare_conservative_inhabited_eq_with_proof
            _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec RD YD Obj_eq_dec En1_eq_dec (DPRES P)
            [] (DMV Dm) a b _ _ _ Heq).
  - intros p Hp. unfold Spec.delta_pres_shift_eqs.dpse_dm_values in Hp.
    unfold Spec.pi_universal.pu_term_values in Hp. apply filter_In in Hp.
    exact (HiD P HP (fst p) (snd p) _ (pfl_accepted_java _ _ _ _ p (proj2 Hp))).
  - exists xa. exact (pfl_sort_move _ _ _ _ _ a xa Ha Sa).
  - exists xb. exact (pfl_sort_move _ _ _ _ _ b xb Hb Sb).
Qed.

(* Step E's generator condition: on every generator r' of D', alpha
   after h agrees with beta (both are the representative of the row of
   I that beta's assignment, and alpha's at the shifted row, record). *)
Lemma pfl_gen_agree fk_var (Hset : SETTING fk_var) t t' ks (P P' : PART)
    (alpha beta : ELEM) h :
  LKP t = Some P -> LKP t' = Some P' ->
  pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some t' ->
  In alpha (Spec.pi_inst.pp_elems P) -> In beta (Spec.pi_inst.pp_elems P') ->
  Forall2 (REL P P' ks alpha) (GENS P') (Spec.pi_inst.pe_assign beta) ->
  Spec.delta_pres_shift_eqs.dpse_tf Fk2_eq_dec (Spec.pi_inst.pp_ytab P)
    (Spec.pi_inst.pp_ytab P') ks (DPRES P') (DPRES P) = Some h ->
  forall r' X Y Z,
    Spec.base_transform.tf_gen_img RD h r' = Some X ->
    TFA (Spec.pi_inst.pe_tf alpha) X = inl Y ->
    Spec.base_transform.tf_gen_img RD (Spec.pi_inst.pe_tf beta) r' = Some Z ->
    Y = Z.
Proof.
  intros HP HP' Hend Ha Hb HF Eh r' X Y Z HX HY HZ.
  destruct (pfl_shift_img fk_var Hset t t' ks P P' h HP HP' Hend Eh) as (_ & Hgen).
  destruct (Hgen r' X HX) as (x0 & en & Hrow & -> & Hin' & Hin).
  apply Proofs.base_transform_id_comp.tfa_gen_inv in HY.
  pose proof Hset as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hpi).
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part t P Hpi HP) as (HPin & _).
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part t' P' Hpi HP') as (HP'in & _).
  assert (Hs : exists IT, Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                  Gen_eq_dec dI fuel IP = Spec.base_saturate.run_ok IT).
  { pose proof Hpi as Hpi'. unfold Spec.pi_inst.pi_inst in Hpi'.
    destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                Gen_eq_dec dI fuel IP) as [IT|w] eqn:Hs;
      [exists IT; reflexivity | discriminate Hpi']. }
  destruct Hs as [IT Hs].
  destruct (Proofs.pi_inst.pi_rows_gens_are_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o P' beta r' en
              Hs Hpi HP'in Hb Hin') as (ib & ub & Kb & _ & Rb & Gb).
  destruct (Proofs.pi_inst.pi_rows_gens_are_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o P alpha _ en
              Hs Hpi HPin Ha Hin) as (ia & ua & Ka & _ & Ra & Ga).
  destruct (pfl_forall2_key RD (REL P P' ks alpha) (fun gp ri H => proj1 H) _ _ r' ib HF Kb)
    as (gp & _ & Egp & _ & x1 & Hx1 & Ka').
  rewrite Egp in Hx1, Ka'. rewrite Hrow in Hx1. injection Hx1 as <-.
  rewrite Ka in Ka'. injection Ka' as <-.
  rewrite Rb in Ra. injection Ra as <-.
  rewrite HY in Ga. injection Ga as <-.
  rewrite HZ in Gb. injection Gb as <-. reflexivity.
Qed.

(* The gap at this setting: steps B to F. *)
Lemma pfl_fixed_step_proof fk_var (Hfa : FAITH fk_var) (HiD : pfl_inhab_D)
    (HiI : pfl_inhab_I) (Hset : SETTING fk_var) : pfl_fixed_step.
Proof.
  unfold pfl_fixed_step.
  intros t j P alpha ks t' j' P' beta x' att s HP Ha Hend HP' Hb HF Hpl.
  apply nth_error_In in Ha, Hb.
  pose proof Hset as (Hs1 & Hs2 & Hts & Hmw & Hre & Hsch & Hiw & HdI & HdY & Hpi).
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part t P Hpi HP) as (HPin & _).
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part t' P' Hpi HP') as (HP'in & _).
  pose proof (Proofs.pi_fk_target_sound.pft_key_lookup_in _ _ _ _ _ _ Hpl) as Hpl'.
  (* B *)
  destruct (pfl_plan_eq_D fk_var Hset Hfa HiD P' _ s HP'in Hpl')
    as (Heq' & (y & HS') & Hpls).
  (* C *)
  destruct (pfl_shift fk_var Hset t t' ks P P' HP HP' Hend) as (h & Eh & Hsh).
  destruct (Hsh (t_sk (inr (x', att))) s y (proj1 (HS' [] [t_sk (inr (x', att))])) Heq')
    as (a' & b' & Ha' & Hb' & Heqd & Sa' & Sb').
  destruct (pfl_shift_img fk_var Hset t t' ks P P' h HP HP' Hend Eh) as (Hsk & Hgen).
  destruct (Hsk x' att a' Ha') as (x & Hrow & ->).
  assert (Hplb : pfl_plain b').
  { refine (pfl_plain_apply RD YD h _ s b' Hpls Hb').
    intros r' Y HY. destruct (Hgen r' Y HY) as (x0 & en & _ & -> & _). constructor. }
  assert (Hsa : SORTW (DPRES P) [] (t_sk (inr (x, att))) = Some y).
  { exact (pfl_sort_move _ _ _ _ _ (t_sk (inr (x, att))) y eq_refl Sa'). }
  assert (HeqD : EQD (DPRES P) [] (t_sk (inr (x, att))) b').
  { exact (pfl_drop_D HiD P (DPRES P') (t_sk (inr (x, att))) b' y y _ _ _ _ HPin eq_refl
             (pfl_plain_objs b' Hplb) Sa' Sb' Heqd). }
  (* D *)
  assert (Hsch' : Spec.base_schema_check.sch_wf java_tys obj_test
                    (Spec.base_instance.inst_sch IP)).
  { rewrite Hsch. exact Hs1. }
  destruct (Proofs.pi_plan_fixed_provable.pi_kept_preserves_eqI_proof V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P alpha _ b' y
              HdI Hsch' Hiw Hsch Hpi HPin Ha Hsa HeqD) as (u & u' & Hu & Hu' & HeqI & Su & Su').
  apply Proofs.base_transform_id_comp.tfa_sk_inv in Hu.
  (* E *)
  destruct (Proofs.pi_plan_fixed_provable.pi_plan_fixed_image_proof V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P' beta _ s
              Hpi HP'in Hb Hpl) as (w & Hw & Hws).
  assert (Euw : u' = w).
  { exact (pfl_plain_comp RD YD RD YD (Spec.pi_inst.pe_tf beta) h (Spec.pi_inst.pe_tf alpha)
             (pfl_gen_agree fk_var Hset t t' ks P P' alpha beta h HP HP' Hend Ha Hb HF Eh)
             s b' u' w Hpls Hb' Hu' Hws). }
  subst u'.
  (* F *)
  assert (Hin : In (inr (x', att)) (map fst (Spec.pi_inst.pp_plan P'))).
  { apply in_map_iff. exists (inr (x', att), Some s). split; [reflexivity|exact Hpl']. }
  destruct (pfl_sorted Hpi HdI HdY Hsch t P alpha ks t' P' beta x' att HP Ha Hend HP' Hb Hin)
    as (ty & x0 & w0 & v0 & Hrow0 & Hw0 & Hv0 & Sw & Sv).
  rewrite Hrow in Hrow0. injection Hrow0 as <-.
  rewrite Hw in Hw0. injection Hw0 as <-.
  rewrite Hu in Hv0. injection Hv0 as <-.
  exists x, w, u. split; [exact Hrow|]. split; [exact Hw|]. split; [exact Hu|].
  unfold Spec.pi_universal.pu_eqI.
  apply (Proofs.pu_eq_with_trans.pu_eq_with_symm_proof _ _ _ _ _ _ _ _ _ _
           java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
           Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP).
  refine (Proofs.declare_conservative_inhabited.declare_conservative_inhabited_eq_with_proof
            _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP
            (Spec.pi_inst.po_declared o) _ u w _ _ _ HeqI).
  - intros p Hp. unfold Spec.pi_plan_fixed_provable.ppf_d_values in Hp. cbv zeta in Hp.
    unfold Spec.pi_universal.pu_term_values in Hp. apply filter_In in Hp.
    exact (HiI (fst p) (snd p) [u; w] (or_introl (pfl_accepted_java _ _ _ _ p (proj2 Hp)))).
  - exists (inl ty). exact (Sv [u; w]).
  - exists (inl ty). exact (Sw [u; w]).
Qed.

(* THE GAP, for the data of this section: with the premises and the
   setting, the plan-fixed nulls agree along every path. *)
Definition pfl_fixed_gap_here : Prop :=
  forall fk_var : V,
    FAITH fk_var -> pfl_inhab_D -> pfl_inhab_I -> SETTING fk_var ->
    NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    pfl_fixed_step.

(* The conditional form, for the data of this section. *)
Lemma pfl_want_long_here :
  pfl_fixed_gap_here ->
  (forall fk_var : V, FAITH fk_var) -> pfl_inhab_D -> pfl_inhab_I ->
  FULL Proofs.pi_fk_path_comp_reduce.pfc_want_long.
Proof.
  intros Hgap Hfa HiD HiI.
  unfold Proofs.pi_fk_path_comp_reduce.pfc_want_long.
  intros fk_var x u ks t j alpha t' j' P P' beta _ Hset HS Hks Hend HP Ha Hev HP' Hb HF.
  pose proof Hset as Hset'.
  destruct Hset' as (_ & _ & _ & _ & _ & Hsch & _ & HdI & HdY & Hpi).
  pose proof (Hgap fk_var (Hfa fk_var) HiD HiI Hset HS) as Hfix.
  pose proof (pfl_agree_path Hpi HdI HdY Hsch HS Hfix HiI x u ks t j P alpha t' j' P' beta
                HP Ha Hks Hend Hev HP' Hb) as HA.
  unfold Proofs.pi_fk_path_comp_reduce.pfc_want_ok.
  exact (pfl_want_of_agree Hpi HdY t P alpha ks t' P' beta HP (nth_error_In _ _ Ha)
           Hend HP' HA).
Qed.

(* The gap at the data of this section, proved. *)
Lemma pfl_fixed_gap_here_proof : pfl_fixed_gap_here.
Proof.
  intros fk_var Hfa HiD HiI Hset _.
  exact (pfl_fixed_step_proof fk_var Hfa HiD HiI Hset).
Qed.

End Long.

(* ------------------------------------------------------------------ *)
(* Top level.                                                          *)
(* ------------------------------------------------------------------ *)

(* THE GAP (named Prop, NOT proved here): for every setting, with the
   premises, the plan-fixed nulls agree along every path. *)
Definition pfl_fixed_gap : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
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
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    pfl_fixed_gap_here V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
      M IP o.

(* THE CONDITIONAL FORM of pfc_want_long_all: for every setting, if
   ppf_delta_faithful holds (for every fk_var, as
   pi_plan_fixed_given_faithful takes it) and the two inhabitation
   premises hold, then pfc_want_long. *)
Definition pfl_want_long_all_given : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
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
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    (forall fk_var : V,
       Spec.pi_plan_fixed_given_faithful.ppf_delta_faithful java_tys obj_test V_eq_dec
         Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
         Att2_eq_dec Obj_eq_dec fk_var dY fuel M) ->
    pfl_inhab_D V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec
      Obj_eq_dec o ->
    pfl_inhab_I V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec IP o ->
    Proofs.pi_fk_path_comp_reduce.pfc_want_long V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
      M IP o.

Theorem pfl_want_long_all_given_of_gap : pfl_fixed_gap -> pfl_want_long_all_given.
Proof.
  intros Hgap. unfold pfl_want_long_all_given.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o Hfa HiD HiI.
  exact (pfl_want_long_here V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
      M IP o
           (Hgap V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
      M IP o) Hfa HiD HiI).
Qed.

(* The premises at every setting. *)
Definition pfl_premises_all : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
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
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    (forall fk_var : V,
       Spec.pi_plan_fixed_given_faithful.ppf_delta_faithful java_tys obj_test V_eq_dec
         Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
         Att2_eq_dec Obj_eq_dec fk_var dY fuel M)
    /\ pfl_inhab_D V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec
      Obj_eq_dec o
    /\ pfl_inhab_I V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec IP o.

(* pfc_want_long_all, and so the statement, from the gap and the
   premises at every setting. *)
Theorem pfl_want_long_all_of_gap :
  pfl_fixed_gap -> pfl_premises_all -> Proofs.pi_fk_path_comp_reduce.pfc_want_long_all.
Proof.
  intros Hgap Hpre. unfold Proofs.pi_fk_path_comp_reduce.pfc_want_long_all.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o.
  destruct (Hpre V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
      M IP o) as (Hfa & HiD & HiI).
  exact (pfl_want_long_all_given_of_gap Hgap V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
      M IP o Hfa HiD HiI).
Qed.

Theorem pfl_main_of_gap :
  pfl_fixed_gap -> pfl_premises_all -> Spec.pi_fk_path_comp.pi_fk_path_comp.
Proof.
  intros Hgap Hpre.
  exact (Proofs.pi_fk_path_comp_reduce.pfc_main_of_long_all (pfl_want_long_all_of_gap Hgap Hpre)).
Qed.

(* THE GAP, proved. *)
Theorem pfl_fixed_gap_proof : pfl_fixed_gap.
Proof.
  unfold pfl_fixed_gap. intros. apply pfl_fixed_gap_here_proof.
Qed.

(* THE CONDITIONAL FORM, proved. *)
Theorem pfl_want_long_all_given_proof : pfl_want_long_all_given.
Proof.
  exact (pfl_want_long_all_given_of_gap pfl_fixed_gap_proof).
Qed.

Print Assumptions pfl_agree_path.
Print Assumptions pfl_want_long_here.
Print Assumptions pfl_want_long_all_given_of_gap.
Print Assumptions pfl_want_long_all_of_gap.
Print Assumptions pfl_main_of_gap.
Print Assumptions pfl_fixed_gap_proof.
Print Assumptions pfl_want_long_all_given_proof.
