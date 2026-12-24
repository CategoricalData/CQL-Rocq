(* Piece sigma-types-commute: fact_sort (sigma_types_commute_assemble)
   from map_wf, via sort_transfer (sigma_types_commute_sort). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.base_mapping Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_talg
  Spec.base_saturate_correct Spec.base_mapping_check Spec.sigma_types_iff
  Spec.sigma_types_commute
  Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.sigma_types_commute_sort Proofs.sigma_types_commute_assemble.
Set Warnings "-register-all".

Section FSort.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable c : En1.
  Variable g : Gen.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable fk_var : V.

  Lemma fact_sort_of :
    map_wf java_tys obj_test fk_var M ->
    fact_sort V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g.
  Proof.
    intros Hwf v a p [s0 Hs].
    destruct Hwf as (_ & _ & _ & _ & _ & Hatt & _ & Hkey & _).
    unfold Spec.sigma_types_commute.sortS, obs_sort, vals_sort, sort_of in Hs.
    apply ksort_att_inv in Hs. destruct Hs as [s1 [Hk Hp]].
    rewrite lk_nonobj_wv in Hk by (intros; reflexivity).
    rewrite lk_att in Hk by reflexivity.
    destruct (assoc_lookup Att1_eq_dec a _) as [[en ty]|] eqn:Ea;
      [|discriminate].
    injection Hk as <- _.
    pose proof (sort_transfer V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (map_src M) _
      v c g p en Hp) as HT.
    apply (lk_some Att1_eq_dec) in Ea.
    change (maps_to (sch_atts (map_src M)) a (en, ty)) in Ea.
    assert (HIn : In (a, (en, ty)) (sch_atts (map_src M))).
    { destruct Ea as (l1 & l2 & E & _). rewrite E.
      apply in_or_app. right. left. reflexivity. }
    destruct (has_key_lookup Att1_eq_dec (map_atts M) a
                (Hkey a (ex_intro (fun w => In (a, w) _) (en, ty) HIn))) as [img0 Hl].
    pose proof (lk_some Att1_eq_dec _ _ _ Hl) as Hm.
    assert (HIn2 : In (a, img0) (map_atts M)).
    { destruct Hm as (l1 & l2 & E & _). rewrite E.
      apply in_or_app. right. left. reflexivity. }
    destruct (Hatt a img0 HIn2) as (en' & ty' & Ha' & He' & _).
    pose proof (maps_to_fun _ _ _ _ Ea Ha') as Eq.
    injection Eq as <- <-.
    exists en, (ai_en img0). split; [exact HT|]. split.
    - exact (maps_to_lookup En1_eq_dec _ _ _ He').
    - intros img Himg. unfold map_att_img in Himg. rewrite Hl in Himg.
      injection Himg as <-. reflexivity.
  Qed.
End FSort.

(* br_commute under the statement's hypotheses from the two facts still
   open: fact_tr and fact_tot (sigma_types_commute_assemble). *)
Section Two.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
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
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable c : En1.
  Variable g : Gen.
  Variable TI : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj.

  Lemma br_commute_of_tr_tot (java_tys : list (Ty * Cls))
        (obj_test : Cls -> Obj -> obj_verdict) (fk_var : V)
        (dv : Spec.base_diverge_guard.diverge_opts)
        (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
        (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
        (fuelI fuelJ : nat) (AI : talg V Ty Sym Sk Att1 Obj) :
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dI dJ M ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dv dI dJ fuelI fuelJ M
      (repr_inst (Sk := Sk) (map_src M) g c) TI AI o ->
    fact_tr V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g o ->
    fact_tot V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M o ->
    br_commute V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Fk2_eq_dec Gen_eq_dec Obj_eq_dec M c g TI o.
  Proof.
    intros Hset Hrun Ht Hto.
    pose proof Hset as Hset'.
    destruct Hset' as [_ [_ [Hwf _]]].
    exact (br_commute_of_facts V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec M c g TI o java_tys obj_test fk_var dv dI dJ
      fuelI fuelJ AI Hset Hrun
      (fact_sort_of V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
         Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g java_tys obj_test
         fk_var Hwf) Ht Hto).
  Qed.
End Two.
