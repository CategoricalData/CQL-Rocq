(* Step ecl_cv_B_eqs_fk of eval-comp-law (co-eval half).
   See the end of the file for the main proof. *)
From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.rel_query Spec.eval_inst
  Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.base_transform Spec.eval_coeval_chain Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_decide_cong Spec.base_decide_free
  Spec.base_instance_check Spec.eval_query_check.
From CqlCoq Require Proofs.base_saturate Proofs.eval_coeval_chain_pres
  Proofs.eval_coeval_chain_tf Proofs.eval_coeval_sat_presents
  Proofs.base_inst_model_sound_part1 Proofs.base_term_type
  Proofs.eval_query_check Proofs.eval_comp_law_o1eqs_s_carry_typed.
From CqlCoq Require Import Proofs.base_inst_model_sound_lookup
  Proofs.eval_comp_law_coeval_iface.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---- keyed lists ---- *)

Lemma cv_B_eqs_fk_nodup {A B : Type} (l : list (A * B)) :
  NoDup (map fst l) -> forall x a b, In (x, a) l -> In (x, b) l -> a = b.
Proof.
  induction l as [|[y c] l IH]; simpl; intros ND x a b Ha Hb;
    [contradiction|].
  inversion ND as [|? ? Hn ND']; subst.
  destruct Ha as [Ha|Ha], Hb as [Hb|Hb].
  - injection Ha as E1 E2. injection Hb as E3 E4. subst. reflexivity.
  - injection Ha as E1 E2. subst. exfalso. apply Hn.
    exact (in_map fst _ _ Hb).
  - injection Hb as E1 E2. subst. exfalso. apply Hn.
    exact (in_map fst _ _ Ha).
  - exact (IH ND' x a b Ha Hb).
Qed.

Section Gen1.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.

  Lemma cv_B_eqs_fk_en_in x e :
    In x (sat_en En_eq_dec T e) <->
    exists r, In (x, (e, r)) (sat_rows T).
  Proof.
    unfold sat_en. split.
    - intro H. apply in_map_iff in H. destruct H as [[x' r] [E H]].
      simpl in E. subst x'. exists r.
      exact (Proofs.base_saturate.rows_of_in _ _ _ _ _ H).
    - intros [r H]. apply in_map_iff. exists (x, r). split; [reflexivity|].
      exact (Proofs.base_saturate.rows_of_back _ _ _ _ _ H).
  Qed.

  Lemma cv_B_eqs_fk_repr x e r :
    NoDup (map fst (sat_rows T)) -> In (x, (e, r)) (sat_rows T) ->
    sat_repr T x = Some r.
  Proof.
    intros ND H. unfold sat_repr.
    destruct (Proofs.base_saturate.key_lookup_has _ _ Nat.eq_dec x
                (sat_rows T) (e, r) H) as [v E].
    rewrite E.
    pose proof (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ E) as I0.
    pose proof (cv_B_eqs_fk_nodup _ ND _ _ _ H I0) as Eq. subst v.
    reflexivity.
  Qed.
End Gen1.
Arguments cv_B_eqs_fk_en_in {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec T x e.
Arguments cv_B_eqs_fk_repr {V Ty En Sym Fk Att Gen Sk Obj} T x e r _ _.

(* ---- a foreign key applied to an entity term ---- *)

Section FkSort.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Lemma cv_B_eqs_fk_fk_sort (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      k (u : term V Ty Sym Fk Att Gen Sk Obj) e1 e2 :
    key_lookup Fk_eq_dec k (sch_fks (inst_sch P)) = Some (e1, e2) ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P e1 u ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P e2
      (t_fk k u).
  Proof.
    intros Hk Hu. unfold Spec.base_saturate_correct.pres_en_term,
      Spec.base_decide_sound.sort_of in *.
    eapply ks_fk_intro; [|exact Hu].
    cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
      col_to_kb].
    rewrite fk_lk.
    change (col_fks (inst_collage P)) with (sch_fks (inst_sch P)).
    rewrite Hk. reflexivity.
  Qed.
End FkSort.
Arguments cv_B_eqs_fk_fk_sort {V Ty En Sym Fk Att Gen Sk Obj} V_eq_dec
  Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  En_eq_dec P k u e1 e2 _ _.

(* ---- the equations of ce_fk_eqs ---- *)

Section FkInv.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma cv_B_eqs_fk_inv
      (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (t : En2) (j : nat) (fk : Fk2) (tt : En2) es eq :
    Spec.eval_coeval_pres.ce_fk_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JT Q t j fk tt = inl es ->
    In eq es ->
    exists T, q_fk_transform En2_eq_dec Fk2_eq_dec Q fk = inl T /\
      ((exists v0 en u rhs j',
          In (v0, en) (inst_gens (Spec.base_transform.tf_src T)) /\
          Spec.base_transform.tf_gen_img V_eq_dec T v0 = Some u /\
          Spec.eval_coeval_pres.ce_ent_image
            (fun x => (x, j, t) : Spec.eval_coeval_pres.ce_gen V En2) u
            = Some rhs /\
          sat_fk Fk2_eq_dec JT fk j = Some j' /\
          eq = Build_inst_eq
                 (t_gen ((v0, j', tt) : Spec.eval_coeval_pres.ce_gen V En2))
                 rhs)
       \/ (exists v0 ty, In (v0, ty) (inst_sks (Spec.base_transform.tf_src T)))).
  Proof.
    unfold Spec.eval_coeval_pres.ce_fk_eqs.
    destruct (q_fk_transform En2_eq_dec Fk2_eq_dec Q fk) as [T|m] eqn:ET;
      [|discriminate].
    cbv zeta.
    match goal with |- match Spec.eval_coeval_pres.ce_all ?f ?l with _ => _ end = _ -> _ =>
      destruct (Spec.eval_coeval_pres.ce_all f l) as [gs|er] eqn:Eg; [|discriminate] end.
    match goal with |- match Spec.eval_coeval_pres.ce_all ?f ?l with _ => _ end = _ -> _ =>
      destruct (Spec.eval_coeval_pres.ce_all f l) as [ss|er] eqn:Es; [|discriminate] end.
    intro H. injection H as <-. intro Hin. exists T. split; [reflexivity|].
    apply in_app_or in Hin as [Hin|Hin].
    - left.
      destruct (Proofs.eval_coeval_chain_pres.cep_all_in _ _ _ Eg eq Hin)
        as [[v0 en] [bs [Hp [Hf Hb]]]].
      cbn [fst] in Hf.
      destruct (Spec.base_transform.tf_gen_img V_eq_dec T v0) as [u|] eqn:Eu;
        [|discriminate].
      destruct (Spec.eval_coeval_pres.ce_ent_image _ u) as [rhs|] eqn:Er;
        [|discriminate].
      destruct (sat_fk Fk2_eq_dec JT fk j) as [j'|] eqn:Ej; [|discriminate].
      injection Hf as <-.
      unfold Spec.eval_coeval_pres.ce_eq_if in Hb.
      destruct (Spec.eval_coeval_pres.ce_term_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) in Hb;
        [destruct Hb|].
      destruct Hb as [<-|[]].
      exists v0, en, u, rhs, j'. repeat split; assumption.
    - right.
      destruct (Proofs.eval_coeval_chain_pres.cep_all_in _ _ _ Es eq Hin)
        as [[v0 ty] [bs [Hp _]]].
      exists v0, ty. exact Hp.
  Qed.
End FkInv.
Arguments cv_B_eqs_fk_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
  Att2_eq_dec Sk_eq_dec Obj_eq_dec JT Q t j fk tt es eq _ _.

(* ---- applying a transform to the image of a foreign key's variable ---- *)

Lemma cv_B_eqs_fk_no_vars {K X : Type} (k : K) (v : X) :
  ~ maps_to (@nil (K * X)) k v.
Proof. intros (l1 & l2 & E & _). destruct l1; discriminate E. Qed.

Section Img.
  Context {V Ty En Sym Fk Att Obj Cls G2 K2 G3 K3 : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att V V Cls.
  Variable G3d : forall x y : G3, {x = y} + {x <> y}.
  Variable K3d : forall x y : K3, {x = y} + {x <> y}.
  Variable Tr : Spec.base_transform.transform V Ty En Sym Fk Att G3 K3 G2 K2 Obj.
  Variable fg : V -> G3.
  Variable A : V -> term V Ty Sym Fk Att G2 K2 Obj.
  Hypothesis HA : forall x en, maps_to (td_gens D) x en ->
    Spec.base_transform.tf_apply G3d K3d Tr (t_gen (fg x)) = inl (A x).

  Lemma cv_B_eqs_fk_img (s : term V Ty Sym Fk Att V V Obj) srt :
    has_sort obj_test D [] [] s srt ->
    forall rhs,
      Spec.eval_coeval_pres.ce_ent_image (Sk' := K3) fg s = Some rhs ->
      Spec.base_transform.tf_apply G3d K3d Tr rhs = inl (ecl_cv_subst A s).
  Proof.
    intro H. induction H; intros rhs Hr; cbn in Hr;
      try discriminate Hr.
    - destruct (cv_B_eqs_fk_no_vars _ _ H).
    - destruct (cv_B_eqs_fk_no_vars _ _ H).
    - destruct (Spec.eval_coeval_pres.ce_ent_image fg arg) as [a|] eqn:Ea;
        [|discriminate Hr].
      injection Hr as <-. unfold ecl_cv_subst. simpl.
      rewrite (IHhas_sort a eq_refl). reflexivity.
    - injection Hr as <-. unfold ecl_cv_subst. simpl.
      exact (HA _ _ H).
  Qed.
End Img.

(* ---- co-eval tables ok gives the presentation ---- *)

Section CvOkPres.
  Variables TE IM OK OV NM RT OX : Type.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma cv_B_eqs_fk_ok_pres o d fuel order reduction require fast XJ XQ
      (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
      (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (JA : talg V Ty Sym Sk Att2 Obj)
      (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) out :
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast XJ XQ JS JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
    = Spec.eval_coeval_pres.ce_ok (Spec.eval_coeval.cv_out_pres out).
  Proof.
    unfold Spec.eval_coeval.coeval_tables.
    destruct (Spec.eval_coeval_check.coeval_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                XJ XQ JS JT JA Q) as [h t|t h|[P|e]] eqn:HCK;
      try (intro H; discriminate H).
    intro H.
    repeat (match type of H with context [match ?x with _ => _ end] =>
              destruct x eqn:?; try discriminate H end).
    injection H as <-. cbn [Spec.eval_coeval.cv_out_pres].
    unfold Spec.eval_coeval_check.coeval_checked in HCK.
    repeat (match type of HCK with context [if ?x then _ else _] =>
              destruct x; try discriminate HCK end).
    injection HCK as HP. exact HP.
  Qed.
End CvOkPres.

Arguments cv_B_eqs_fk_ok_pres {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
  RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec} o d fuel
  order reduction require fast XJ XQ JS JT JA Q out _.

Theorem ecl_cv_B_eqs_fk_proof : ecl_cv_B_eqs_fk.
Proof.
  unfold ecl_cv_B_eqs_fk.
  intros Htp Htrs Htw Hfi TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx.
  pose proof (Htp Htrs Htw Hfi TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx) as HTP. cbv zeta in HTP.
  unfold ecl_cv_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12
    & H13 & H14 & H15 & H16 & H17).
  pose proof (cv_B_eqs_fk_ok_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ H16) as HP2.
  pose proof (cv_B_eqs_fk_ok_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ H17) as HP1.
  pose proof (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2) as Hsch2.
  rewrite H1 in Hsch2.
  pose proof (Proofs.eval_coeval_sat_presents.eval_coeval_sat_presents_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec
    o d2 fuel order2 reduction require fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 o2
    H13 H16) as SP2.
  cbv zeta in SP2.
  destruct SP2 as (SN & SEN & _ & _ & SFK & _).
  destruct H3 as (_ & Hwf1s & Hwf1d & _ & Hchk & Hsk1 & Hnd1).
  destruct Hwf1d as (_ & _ & _ & _ & Hfkw & _).
  pose proof (Proofs.eval_query_check.eqc_ok_validated_proof V Ty En1 Sym Fk1
    Att1 En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
    En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec d_of1 qfuel fk_dv1 Q1 Hchk) as (_ & _ & Hfkv).
  pose (G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec).
  pose (K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec).
  pose (G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  pose (K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec).
  pose (Pc := Spec.eval_coeval.cv_out_pres oc).
  pose (P2 := Spec.eval_coeval.cv_out_pres o2).
  pose (P1 := Spec.eval_coeval.cv_out_pres o1).
  pose (T2 := Spec.eval_coeval.cv_out_tables o2).
  pose (TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2).
  pose (B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2).
  pose (EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2).
  pose (BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B)).
  intros e2 e2' k j2 es eq Hk Hj2 Hfk Hin.
  destruct (cv_B_eqs_fk_inv V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec K3D Obj_eq_dec T2 Q1 e2 j2 k
    e2' es eq Hfk Hin)
    as (TT & HT & [(v0 & en & u & rhs & j' & Hsrc & Hgimg & Hrhs & Hsfk & Heq)
                  | (v0 & ty & Hsk)]).
  2:{ destruct (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_fk_shape En2_eq_dec Fk2_eq_dec Q1 k TT HT)
        as (e1_ & e2_ & b1 & b2 & c & Hlk' & Hb2 & Hb1 & Hc & ETs).
      rewrite ETs in Hsk. cbn in Hsk. rewrite (Hsk1 _ _ Hb2) in Hsk.
      destruct Hsk. }
  destruct (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_fk_shape En2_eq_dec Fk2_eq_dec Q1 k TT HT)
    as (e1_ & e2_ & b1 & b2 & c & Hlk' & Hb2 & Hb1 & Hc & ETs).
  pose proof (Proofs.base_inst_model_sound_part1.assoc_key Fk2_eq_dec k
    (sch_fks (q_dst Q1))) as Hak.
  assert (Hk' : assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q1))
                = Some (e2, e2')) by (rewrite Hak; exact Hk).
  rewrite Hk' in Hlk'. injection Hlk' as E1 E2. subst e1_ e2_.
  (* typing of the substitution *)
  assert (Hty : exists u0, assoc_lookup V_eq_dec v0
                  (Spec.base_transform.tf_gens TT) = Some u0
      /\ has_sort obj_test (Spec.base_instance_check.ic_decls java_tys
                              (Spec.base_transform.tf_dst TT)) [] [] u0
                              (s_en en)).
  { refine (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_fkvalid java_tys obj_test V_eq_dec En2_eq_dec
      Fk2_eq_dec Q1 d_of1 qfuel false k TT e2 e2' Ty_eq_dec En1_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec _ Hk' HT v0 en Hsrc).
    apply Hfkv. apply (proj2 (Proofs.eval_query_check.has_key_iff_lookup
      Fk2_eq_dec k (q_fks Q1))). exists c. exact Hc. }
  destruct Hty as (u0 & Hu0 & Htyu).
  unfold Spec.base_transform.tf_gen_img in Hgimg.
  rewrite Hu0 in Hgimg. injection Hgimg as <-.
  assert (Hsrc' : In (v0, en) (qb_gens_of (qb_from b2))).
  { rewrite ETs in Hsrc. exact Hsrc. }
  assert (Hgu : assoc_lookup V_eq_dec v0 (qk_gens c) = Some u0).
  { rewrite ETs in Hu0. exact Hu0. }
  (* rows *)
  destruct ((proj1 (cv_B_eqs_fk_en_in En2_eq_dec T2 j2 e2)) Hj2) as [rep Hrow].
  assert (Hrepr : sat_repr T2 j2 = Some rep)
    by exact (cv_B_eqs_fk_repr T2 j2 e2 rep SN Hrow).
  assert (Hen2 : EN2 e2 rep) by exact (SEN _ _ _ Hrow).
  assert (Hen2' : EN2 e2' (t_fk k rep)).
  { refine (cv_B_eqs_fk_fk_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec G3D K3D Obj_eq_dec En2_eq_dec (Spec.eval_coeval.cv_out_pres o2)
      k rep e2 e2' _ Hen2).
    refine (eq_trans (f_equal (fun s0 => key_lookup Fk2_eq_dec k (sch_fks s0))
                        Hsch2) Hk). }
  destruct (SFK j2 e2 e2' rep k Hrow Hen2') as (yy & r' & Hy & Hrow' & Hprov).
  assert (Hyj : yy = j').
  { pose proof (eq_trans (eq_sym Hy) Hsfk) as E. injection E as E. exact E. }
  subst yy.
  assert (Hrepr' : sat_repr T2 j' = Some r')
    by exact (cv_B_eqs_fk_repr T2 j' e2' r' SN Hrow').
  (* the sort side conditions of cep_gens_of *)
  assert (Hke : In (k, (e2, e2')) (sch_fks (q_dst Q1)))
    by exact (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Hk).
  destruct (Hfkw _ _ _ Hke) as (Hs2' & Hs2).
  assert (Hs2P : In e2 (sch_ens (inst_sch (Spec.eval_coeval.cv_out_pres o2))))
    by (rewrite Hsch2; exact Hs2).
  assert (Hs2P' : In e2' (sch_ens (inst_sch (Spec.eval_coeval.cv_out_pres o2))))
    by (rewrite Hsch2; exact Hs2').
  assert (Hj'in : In j' (sat_en En2_eq_dec T2 e2')).
  { apply (proj2 (cv_B_eqs_fk_en_in En2_eq_dec T2 j' e2')). exists r'. exact Hrow'. }
  (* B at a generator *)
  assert (HBrep : forall x, B (x, j2, e2) = TR rep x).
  { intro x. unfold B, ecl_cv_B. cbv iota beta zeta. rewrite Hrepr. reflexivity. }
  assert (HBr' : B (v0, j', e2') = TR r' v0).
  { unfold B, ecl_cv_B. cbv iota beta zeta. rewrite Hrepr'. reflexivity. }
  (* the left side *)
  assert (HL : BH (t_gen ((v0, j', e2') : Spec.eval_coeval_pres.ce_gen V En2))
                = inl (TR r' v0)).
  { pose proof (Proofs.eval_coeval_chain_tf.ccc_tf_apply_gen G2D K2D P1 Pc B
       (v0, j', e2') en
       (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1 v0 j' e2' b2 en
          Hs2P' Hj'in Hb2 Hsrc')) as E.
    rewrite HBr' in E. exact E. }
  (* the right side *)
  assert (HR : BH rhs = inl (ecl_cv_subst (TR rep) u0)).
  { refine (cv_B_eqs_fk_img obj_test
       (Spec.base_instance_check.ic_decls java_tys (Spec.base_transform.tf_dst TT))
       G2D K2D (Spec.eval_coeval_chain.ccc_transform P1 Pc B) (fun x => (x, j2, e2)) (TR rep) _
       u0 (s_en en) Htyu rhs Hrhs).
    intros x en' Hm.
    apply (Proofs.base_term_type.maps_to_lookup V_eq_dec) in Hm.
    apply (Proofs.eval_query_check.assoc_in_of_lookup V_eq_dec) in Hm.
    assert (Hm' : In (x, en') (qb_gens_of (qb_from b1))).
    { rewrite ETs in Hm. exact Hm. }
    pose proof (Proofs.eval_coeval_chain_tf.ccc_tf_apply_gen G2D K2D P1 Pc B
       (x, j2, e2) en'
       (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1 x j2 e2 b1 en'
          Hs2P Hj2 Hb1 Hm')) as E.
    rewrite HBrep in E. exact E. }
  assert (HTRfk : TR (t_fk k rep) v0 = ecl_cv_subst (TR rep) u0).
  { unfold TR, ecl_cv_tr. simpl. unfold q_fk_of. rewrite Hc, Hgu. reflexivity. }
  assert (Hfrom : In (v0, inl en) (qb_from b2))
    by exact (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_gens_in _ _ _ Hsrc').
  assert (Hp : Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec En1_eq_dec Pc
    (TR (t_fk k rep) v0) (TR r' v0))
    by exact (HTP e2' (t_fk k rep) r' b2 v0 en Hen2' Hprov Hb2 Hfrom).
  subst eq. cbn [ieq_lhs ieq_rhs].
  exists (TR r' v0), (ecl_cv_subst (TR rep) u0).
  split; [exact HL|]. split; [exact HR|].
  rewrite HTRfk in Hp.
  unfold Spec.base_saturate_correct.pres_provable in *.
  apply Spec.base_decide_sound.pv_symm. exact Hp.
Qed.

Print Assumptions ecl_cv_B_eqs_fk_proof.
