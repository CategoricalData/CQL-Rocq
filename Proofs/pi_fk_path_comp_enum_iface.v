(* Piece pi-fk-path-comp: the steps from the wide sibling
   (Proofs/pi_fk_path_comp_wide.v) to pi_fk_path_comp, which differs
   only in its last conjunct: lit_provable (wide) becomes pu_eqI, that
   is pu_eq_with with the declared list po_declared o.

   Route for each (g, v) in want:
     lit_provable w v  --lit_bridge-->  pu_eq_with IP js w v, js accepted
     js included in po_declared o  (pfce_acc, pfce_complete, pfce_listed,
        pfce_free)
     pu_eq_with is monotone in js (declare_monotone_eq_with_proof)
     so  pu_eqI IP o w v.
   Steps (named Props), then the assembly pfce_main_of_steps (Qed). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.pi_fk_path_comp.
From CqlCoq Require Spec.pi_inst Spec.pi_universal Spec.sigma_pointwise
  Spec.base_saturate_correct Spec.base_collage Spec.base_instance
  Spec.base_term_type Spec.base_decide Spec.base_mapping Spec.base_schema
  Spec.base_sig Spec.base_typeside Spec.base_talg Spec.base_transform
  Spec.pi_fk_path_comp_wide Spec.declare_monotone.
From CqlCoq Require Proofs.pi_fk_path_comp_wide Proofs.lit_bridge
  Proofs.lit_bridge_b2 Proofs.declare_monotone Proofs.prov_eq_transform_cong
  Proofs.pi_types Proofs.pi_declared_accepted.
Set Warnings "-register-all,-notation-for-abbreviation".

(* S_free: an entry (g, v) of pfc_pre_want has g among the free nulls of
   the plan of the part P' (pfc_pre_want maps over pi_free (pp_plan P')). *)
Definition pfce_free : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (P P' : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                     Gen Sk Obj)
         (ks : list Fk2)
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
         (want : list (Spec.base_talg.talg_gen Empty_set Att2
                       * term V Ty Sym Fk1 Att1 Gen Sk Obj))
         g v,
    pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' ks alpha = Some want ->
    In (g, v) want ->
    In g (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj
            (Spec.pi_inst.pp_plan P')).

(* S_listed: in the setting, if some free null of a part of o is
   listed, then pi_of_tables ran pi_java_all and declared its answer. *)
Definition pfce_listed : Prop :=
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
         (fk_var : V)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (t' : En2) (P' : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2
                            Att2 Gen Sk Obj),
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY
      fuel size M IP o ->
    In P' (Spec.pi_inst.po_parts o) ->
    Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj
      (Spec.pi_inst.pp_plan P') <> [] ->
    Spec.pi_inst.pi_java_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      java_tys obj_test cls_enum Ty_eq_dec
      (Spec.pi_inst.pi_tys V Ty Sym En1 Fk1 Att1 Gen Sk Obj IP)
    = @Spec.pi_inst.pi_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls _
        (Spec.pi_inst.po_declared o).

(* S_complete: with the listing complete, a successful listing of tys
   contains every accepted value of every type of tys. *)
Definition pfce_complete : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (tys : list Ty) (js : list (Obj * Ty)),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_inst.pi_java_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      java_tys obj_test cls_enum Ty_eq_dec tys
    = @Spec.pi_inst.pi_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls _ js ->
    forall (o' : Obj) (ty : Ty) (c : Cls),
      In ty tys ->
      Spec.base_term_type.maps_to java_tys ty c ->
      obj_test c o' = Spec.base_term_type.obj_ok ->
      In (o', ty) js.

(* S_acc: a pair accepted at the sorts of I's collage has its type among
   pi_tys IP and a class for it that accepts the value. *)
Definition pfce_acc : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o' : Obj) (ty : Ty),
    Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
      (Spec.base_sig.sig_sorts
         (Spec.base_collage.col_sig (Spec.base_collage.inst_collage IP)))
      (o', ty) = true ->
    In ty (Spec.pi_inst.pi_tys V Ty Sym En1 Fk1 Att1 Gen Sk Obj IP)
    /\ exists c, Spec.base_term_type.maps_to java_tys ty c
                 /\ obj_test c o' = Spec.base_term_type.obj_ok.

(* ------------------------------------------------------------------ *)
(* Proofs of the short steps.                                          *)
(* ------------------------------------------------------------------ *)

Lemma pfce_omap_key {A B : Type} (f : A -> option B) (key : B -> A)
    (Hf : forall a b, f a = Some b -> key b = a) (l : list A) (bs : list B) :
  pfc_omap f l = Some bs -> forall b, In b bs -> In (key b) l.
Proof.
  revert bs. induction l as [|a l IH]; cbn; intros bs H b Hb.
  - injection H as <-. destruct Hb.
  - destruct (f a) as [b0|] eqn:E0; [|discriminate H].
    destruct (pfc_omap f l) as [bs0|] eqn:E1; [|discriminate H].
    injection H as <-. destruct Hb as [<-|Hb].
    + left. symmetry. exact (Hf _ _ E0).
    + right. exact (IH _ eq_refl b Hb).
Qed.

Lemma pfce_free_proof : pfce_free.
Proof.
  unfold pfce_free.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2_eq_dec Att2_eq_dec
    P P' ks alpha want g v H Hin.
  unfold pfc_pre_want in H.
  refine (pfce_omap_key _ fst ?[Hf] _ _ H (g, v) Hin).
  [Hf]: {
  intros a b E.
  destruct a as [e|[x' att]]; [destruct e|].
  cbn in E.
  destruct (pfc_path_row Fk2_eq_dec P P' ks x') as [x|]; [|discriminate E].
  destruct (Spec.base_transform.tf_sk_img _ _ _) as [w|]; [|discriminate E].
  injection E as <-. reflexivity. }
Qed.

Lemma pfce_mem_in {X : Type} (dec : forall x y : X, {x = y} + {x <> y})
    (x : X) (l : list X) :
  Spec.base_term_type.mem_dec dec x l = true -> In x l.
Proof.
  induction l as [|a l IH]; cbn; intro H; [discriminate H|].
  destruct (dec x a) as [E|N].
  - left. symmetry. exact E.
  - right. exact (IH H).
Qed.

Lemma pfce_maps_assoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  Spec.base_term_type.maps_to l k v ->
  Spec.base_term_type.assoc_lookup dec k l = Some v.
Proof.
  intros (l1 & l2 & E & Hn). subst l. induction l1 as [|[k1 v1] l1 IH]; cbn.
  - destruct (dec k k) as [_|N]; [reflexivity|exfalso; apply N; reflexivity].
  - destruct (dec k k1) as [->|N].
    + exfalso. apply (Hn v1). left. reflexivity.
    + apply IH. intros v0 Hv0. apply (Hn v0). right. exact Hv0.
Qed.

Lemma pfce_acc_proof : pfce_acc.
Proof.
  unfold pfce_acc.
  intros V Ty Sym En1 Fk1 Att1 Gen Sk Obj Cls java_tys obj_test Ty_eq_dec IP o' ty H.
  unfold Spec.pi_universal.pu_obj_accepted in H. cbn [fst snd] in H.
  apply Bool.andb_true_iff in H. destruct H as [Hm H].
  split.
  - exact (pfce_mem_in Ty_eq_dec _ _ Hm).
  - destruct (Spec.base_term_type.assoc_lookup Ty_eq_dec ty java_tys) as [c|] eqn:Ec;
      [|discriminate H].
    exists c. split.
    + exact (Proofs.prov_eq_transform_cong.assoc_maps_to Ty_eq_dec _ _ _ Ec).
    + destruct (obj_test c o') eqn:Eo; [reflexivity|discriminate H|discriminate H].
Qed.

Lemma pfce_bind_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
    (r : Spec.pi_inst.pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A)
    (f : A -> Spec.pi_inst.pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B)
    (b : B) :
  Spec.pi_inst.pi_bind r f
    = @Spec.pi_inst.pi_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B b ->
  exists a, r = @Spec.pi_inst.pi_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A a
            /\ f a = @Spec.pi_inst.pi_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B b.
Proof.
  destruct r as [a|w]; cbn; intro H.
  - exists a. split; [reflexivity|exact H].
  - discriminate H.
Qed.

(* Every value of os is among the values that pi_test_values keeps. *)
Lemma pfce_test_keeps {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (ty : Ty) (c : Cls) (os r : list Obj) :
  Spec.pi_inst.pi_test_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    obj_test ty c os
  = @Spec.pi_inst.pi_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls _ r ->
  forall x, In x os -> In x r.
Proof.
  revert r. induction os as [|o os IH]; cbn; intros r H x Hx; [destruct Hx|].
  destruct (obj_test c o) eqn:Eo; cbn in H; try discriminate H.
  apply pfce_bind_ok in H. destruct H as [rest [Hr H]].
  cbn in H. injection H as <-.
  destruct Hx as [<-|Hx]; [left; reflexivity|right; exact (IH _ Hr x Hx)].
Qed.

Lemma pfce_f2_in_l {A B : Type} (R : A -> B -> Prop) (xs : list A) (ys : list B)
    (x : A) :
  Forall2 R xs ys -> In x xs -> exists y, In y ys /\ R x y.
Proof.
  intro H. induction H as [|a b xs ys Hab H IH]; intro Hx; [destruct Hx|].
  destruct Hx as [<-|Hx].
  - exists b. split; [left; reflexivity|exact Hab].
  - destruct (IH Hx) as [y [Hy Hr]]. exists y. split; [right; exact Hy|exact Hr].
Qed.

Lemma pfce_complete_proof : pfce_complete.
Proof.
  unfold pfce_complete.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    cls_enum Ty_eq_dec tys js Henum Hja o' ty c Hty Hmt Hot.
  unfold Spec.pi_inst.pi_java_all in Hja.
  apply pfce_bind_ok in Hja. destruct Hja as [ls [Hls Hj]].
  cbn in Hj. injection Hj as <-.
  destruct (pfce_f2_in_l _ _ _ _ (Proofs.pi_types.pi_map_ok _ _ _ Hls) Hty)
    as [l [Hl Hf]].
  cbv beta in Hf. apply pfce_bind_ok in Hf. destruct Hf as [os [Hos E]].
  cbn in E. injection E as <-.
  assert (Hin : In o' os).
  { unfold Spec.pi_inst.pi_java_values in Hos.
    rewrite (Proofs.pi_declared_accepted.pda_key_assoc Ty_eq_dec ty java_tys),
      (pfce_maps_assoc Ty_eq_dec _ _ _ Hmt) in Hos.
    destruct (cls_enum c) as [os'|] eqn:Ec; [|discriminate Hos].
    exact (pfce_test_keeps obj_test ty c os' os Hos o'
             (Henum ty c os' o' Hmt Ec Hot)). }
  apply in_concat. exists (map (fun o0 => (o0, ty)) os). split; [exact Hl|].
  apply in_map_iff. exists o'. split; [reflexivity|exact Hin].
Qed.

Lemma pfce_lookup_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  Spec.base_saturate.key_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; intro H; [discriminate H|].
  destruct (dec k k') as [->|N].
  - injection H as <-. left. reflexivity.
  - right. exact (IH H).
Qed.

Lemma pfce_part_in {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (t : En2) (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) :
  Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
  In P (Spec.pi_inst.po_parts o).
Proof.
  intro H. unfold Spec.pi_universal.pu_part in H.
  apply pfce_lookup_in in H. apply in_map_iff in H.
  destruct H as [q [E Hq]]. injection E as _ <-. exact Hq.
Qed.

Lemma pfce_listed_proof : pfce_listed.
Proof.
  unfold pfce_listed.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o t' P' Hset HP' Hne.
  destruct Hset as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hpi).
  revert Hpi. unfold Spec.pi_inst.pi_inst.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI
    fuel IP) as [IT|w]; [|cbn; intro H; discriminate H].
  cbn zeta. intro H.
  unfold Spec.pi_inst.pi_of_tables in H.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (js & Hjs & H2). cbv beta zeta in H2.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
  injection H6 as Ho. subst o. cbn [Spec.pi_inst.po_parts Spec.pi_inst.po_declared] in HP' |- *.
  destruct (Proofs.pi_inst.pi_map_in _ _ _ Hparts P' HP') as (tp & Htp & Hpo).
  destruct (Proofs.pi_inst.pi_map_in _ _ _ Hpres tp Htp) as (t0 & _ & Hprep).
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hprep) as (pr & Hpr & Hpr2). cbv beta in Hpr2.
  injection Hpr2 as <-.
  destruct pr as [YT [DO pl]].
  unfold Spec.pi_inst.pi_part_of in Hpo. cbv beta zeta in Hpo. cbn [fst snd] in Hpo.
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hpo) as (ncs & _ & H7). cbv beta in H7.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H7) as (es & _ & H8). cbv beta in H8.
  injection H8 as <-.
  cbn [Spec.pi_inst.pp_plan] in Hne.
  match type of Hjs with
  | (if ?b then _ else _) = _ => destruct b eqn:Hany
  end.
  - exact Hjs.
  - exfalso. apply Bool.not_true_iff_false in Hany. apply Hany.
    unfold Spec.pi_inst.pi_any_free. apply existsb_exists.
    exists (t0, (YT, (DO, pl))). split; [exact Htp|].
    cbn [snd]. destruct (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj pl);
      [exfalso; apply Hne; reflexivity|reflexivity].
Qed.

(* ------------------------------------------------------------------ *)
(* Assembly.                                                           *)
(* ------------------------------------------------------------------ *)

Theorem pfce_main_of_steps :
  pfce_free -> pfce_listed -> pfce_complete -> pfce_acc ->
  Spec.pi_fk_path_comp.pi_fk_path_comp.
Proof.
  intros Hfree Hlist Hcomp Hacc.
  unfold Spec.pi_fk_path_comp.pi_fk_path_comp.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o t j alpha x u ks t' Henum Hset Hnd Hrow Hp Hend.
  destruct (Proofs.pi_fk_path_comp_wide.pi_fk_path_comp_wide_proof V Ty Sym
    En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel
    size M IP o t j alpha x u ks t' Hset Hnd Hrow Hp Hend)
    as (j' & beta & P & P' & a & want & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  exists j', beta, P, P', a, want.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 _))))))).
  intros g v Hin.
  destruct (H8 g v Hin) as (w & Hw & Hl).
  exists w. split; [exact Hw|].
  (* the lit_provable value is pu_eq_with at some accepted list js *)
  destruct (proj1 (Proofs.lit_bridge.lit_bridge_pu_eq_proof V Ty En1 Sym Fk1
    Att1 Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP w v)
    Hl) as (js & HF & Hjs).
  (* g is a free null of P', so the listing was declared *)
  assert (Hg := Hfree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2_eq_dec
    Att2_eq_dec P P' ks alpha want g v H7 Hin).
  assert (Hne : Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj
    (Spec.pi_inst.pp_plan P') <> []).
  { intro E. rewrite E in Hg. exact Hg. }
  pose proof (Hlist V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec fk_var dI dY fuel size M IP o t' P' Hset (pfce_part_in En2_eq_dec o t' P' H4) Hne) as Hjava.
  unfold Spec.pi_universal.pu_eqI.
  refine (Proofs.declare_monotone.declare_monotone_eq_with_proof V Ty En1 Sym
    Fk1 Att1 Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP js
    _ w v _ Hjs).
  intros [o' ty] Hjin.
  rewrite Forall_forall in HF.
  pose proof (proj1 (Proofs.lit_bridge_b2.lb_lit_ok_acc java_tys obj_test
    Ty_eq_dec IP (o', ty)) (HF _ Hjin)) as Hok.
  destruct (Hacc V Ty Sym En1 Fk1 Att1 Gen Sk Obj Cls java_tys obj_test
    Ty_eq_dec IP o' ty Hok) as (Hty & c & Hmt & Hot).
  exact (Hcomp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test cls_enum Ty_eq_dec _ _ Henum Hjava o' ty c Hty Hmt Hot).
Qed.

Theorem pfce_main : Spec.pi_fk_path_comp.pi_fk_path_comp.
Proof.
  exact (pfce_main_of_steps pfce_free_proof pfce_listed_proof
    pfce_complete_proof pfce_acc_proof).
Qed.

Print Assumptions pfce_main_of_steps.
Print Assumptions pfce_main.
