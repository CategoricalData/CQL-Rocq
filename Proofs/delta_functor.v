(* Proofs for piece delta-functor (statements in Spec/delta_functor.v).
   Both laws are proved: delta_functor_id_proof and delta_functor_comp_proof
. Helpers above each law; nothing admitted, no axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import PeanoNat.
From CqlCoq Require Import Spec.base_term Spec.base_instance Spec.base_transform
  Spec.base_transform_id_comp Spec.base_term_type Spec.delta_trans
  Spec.base_decide Spec.base_mapping Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.delta_inst Spec.delta_functor
  Proofs.base_saturate Proofs.base_saturate_correct Proofs.base_saturate_roundtrip
  Proofs.delta_inst_valid Proofs.base_talg Proofs.base_transform_id_comp.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Helper 1: a key lookup in the identity transform's generator list. *)
(* ------------------------------------------------------------------ *)

Lemma df_assoc_map_fst {K E X : Type}
    (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (F : K -> X) (l : list (K * E)) (p : K * E) :
  In p l ->
  assoc_lookup K_eq_dec (fst p) (map (fun q => (fst q, F (fst q))) l)
    = Some (F (fst p)).
Proof.
  induction l as [|q l IH]; intro H; cbn in *.
  - contradiction.
  - destruct H as [H|H].
    + subst q. destruct (K_eq_dec (fst p) (fst p)) as [_|N];
        [reflexivity | exfalso; apply N; reflexivity].
    + destruct (K_eq_dec (fst p) (fst q)) as [Heq|_].
      * rewrite Heq. reflexivity.
      * apply IH. exact H.
Qed.

(* ------------------------------------------------------------------ *)
(* Helper 2: the generators and foreign keys of a term, given a list L *)
(* of generators (the declared generators of an instance).            *)
(* ------------------------------------------------------------------ *)

Fixpoint df_gf_in {V Ty Sym Fk Att Gen Sk Obj : Type} (L : list Gen)
    (t : term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  match t with
  | t_gen g => In g L
  | t_fk _ a => df_gf_in L a
  | _ => False
  end.

(* ------------------------------------------------------------------ *)
(* Helper 3: Delta's translation of a representative is the identity   *)
(* on the identity transform, when the representative is built from   *)
(* declared generators and foreign keys (CQL: trans0 of identity).     *)
(* ------------------------------------------------------------------ *)

Lemma df_dt_trans0_id {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (I : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (t : term V Ty Sym Fk2 Att2 Gen Sk Obj) :
  df_gf_in (map fst (inst_gens I)) t ->
  dt_trans0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Gen Sk Obj
    Gen_eq_dec (tf_id I) t = dtr_ok t.
Proof.
  induction t as [v|f args|a arg IH|k arg IH|g|s|o ty]; intro H;
    cbn [df_gf_in] in H; try contradiction.
  - (* t_fk *)
    cbn [dt_trans0]. rewrite (IH H). reflexivity.
  - (* t_gen *)
    cbn [dt_trans0]. unfold tf_gen_img. cbn [tf_gens tf_id].
    apply in_map_iff in H. destruct H as [p [Hp Hin]].
    cbn in Hp. subst g.
    unfold tf_id. cbn [tf_gens].
    rewrite (df_assoc_map_fst Gen_eq_dec (fun g => t_gen g) (inst_gens I) p Hin).
    reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Generic list and lookup facts.                                      *)
(* ------------------------------------------------------------------ *)

Lemma df_first_keys_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (p : K * X) :
  In p (first_keys dec l) -> In p l.
Proof.
  induction l as [|[k v] l IH]; cbn; intro H; [exact H|].
  destruct H as [H|H]; [left; exact H|].
  apply filter_In in H. right. apply IH. apply H.
Qed.

Lemma df_assoc_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (dec k k') as [->|_]; intro H.
  - injection H as <-. left; reflexivity.
  - right. apply IH, H.
Qed.

Lemma df_term_ind {V Ty Sym Fk Att Gen Sk Obj : Type}
    (P : term V Ty Sym Fk Att Gen Sk Obj -> Prop) :
  (forall x, P (t_var x)) ->
  (forall f args, Forall P args -> P (t_sym f args)) ->
  (forall a arg, P arg -> P (t_att a arg)) ->
  (forall k arg, P arg -> P (t_fk k arg)) ->
  (forall g, P (t_gen g)) ->
  (forall s, P (t_sk s)) ->
  (forall o ty, P (t_obj o ty)) ->
  forall t, P t.
Proof. exact (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj P). Qed.

(* ------------------------------------------------------------------ *)
(* dt_map facts.                                                       *)
(* ------------------------------------------------------------------ *)

Section DtMap.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}.
Local Abbreviation DR := (delta_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).
Local Abbreviation DM := (dt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).

Lemma df_dt_map_ok {A B : Type} (f : A -> DR B) (g : A -> B) (l : list A) :
  (forall a, In a l -> f a = dtr_ok (g a)) -> DM f l = dtr_ok (map g l).
Proof.
  induction l as [|a l IH]; intro H; cbn; [reflexivity|].
  rewrite (H a (or_introl eq_refl)).
  rewrite IH; [reflexivity|]. intros a' Ha'. apply H. right. exact Ha'.
Qed.

Lemma df_dt_map_total {A B : Type} (f : A -> DR B) (l : list A) :
  (forall a, In a l -> exists b, f a = dtr_ok b) -> exists bs, DM f l = dtr_ok bs.
Proof.
  induction l as [|a l IH]; intro H; cbn; [eexists; reflexivity|].
  destruct (H a (or_introl eq_refl)) as [b Hb]. rewrite Hb.
  destruct IH as [bs Hbs]; [intros a' Ha'; apply H; right; exact Ha'|].
  rewrite Hbs. eexists; reflexivity.
Qed.

Lemma df_dt_map_in {A B : Type} (f : A -> DR B) (l : list A) (bs : list B) :
  DM f l = dtr_ok bs -> forall b, In b bs -> exists a, In a l /\ f a = dtr_ok b.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H b Hb; cbn in H.
  - injection H as <-. contradiction.
  - destruct (f a) as [b0|w] eqn:Hf; [|discriminate].
    destruct (DM f l) as [bs'|w] eqn:Hm; [|discriminate].
    injection H as <-. destruct Hb as [<-|Hb].
    + exists a. split; [left; reflexivity|exact Hf].
    + destruct (IH bs' eq_refl b Hb) as [a' [Ha' Hfa]].
      exists a'. split; [right; exact Ha'|exact Hfa].
Qed.

Lemma df_dt_map_lookup {K E Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (f : K * E -> DR (K * Y)) (l : list (K * E)) (bs : list (K * Y)) :
  DM f l = dtr_ok bs ->
  (forall p b, f p = dtr_ok b -> fst b = fst p) ->
  (forall p q, fst p = fst q -> f p = f q) ->
  forall p b, In p l -> f p = dtr_ok b -> assoc_lookup dec (fst p) bs = Some (snd b).
Proof.
  intros H Hk Hd. revert bs H. induction l as [|a l IH]; intros bs H p b Hp Hfp; cbn in H.
  - contradiction.
  - destruct (f a) as [b0|w] eqn:Hf; [|discriminate].
    destruct (DM f l) as [bs'|w] eqn:Hm; [|discriminate].
    injection H as <-. destruct b0 as [k0 y0]. cbn.
    pose proof (Hk a _ Hf) as Ek0. cbn in Ek0.
    destruct (dec (fst p) k0) as [Heq|N].
    + rewrite (Hd p a (eq_trans Heq Ek0)) in Hfp. rewrite Hf in Hfp.
      injection Hfp as <-. reflexivity.
    + destruct Hp as [<-|Hp].
      * exfalso. apply N. exact (eq_sym Ek0).
      * exact (IH bs' eq_refl p b Hp Hfp).
Qed.
End DtMap.

(* ------------------------------------------------------------------ *)
(* The presentation delta_inst builds.                                 *)
(* ------------------------------------------------------------------ *)

Lemma df_delta_inst_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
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
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
    (out : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) :
  delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
    = dl_ok out ->
  inst_gens (dlo_pres out) = dlo_rows out /\ inst_sks (dlo_pres out) = talg_sks A.
Proof.
  intro H. unfold delta_inst, dl_bind in H.
  destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M J) as [rows|w]; [|discriminate].
  destruct (dl_map _ rows) as [data|w]; [|discriminate].
  destruct (dl_map _ (talg_eqs A)) as [e1|w]; [|discriminate].
  destruct (dl_map _ (talg_sks A)) as [e2|w]; [|discriminate].
  injection H as <-. split; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Representatives are built from declared generators.                 *)
(* ------------------------------------------------------------------ *)

Lemma df_repr_decl {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (J : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (x : nat)
    (r : term V Ty Sym Fk Att Gen Sk Obj) :
  saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel I = run_ok J ->
  sat_repr J x = Some r -> df_gf_in (map fst (inst_gens I)) r.
Proof.
  intros HJ Hr.
  destruct (sat_x En_eq_dec Fk_eq_dec Gen_eq_dec (inst_sch I)
              (fun _ t => df_gf_in (map fst (inst_gens I)) t)
              (fun e1 e2 fk t h _ => h) d fuel (inst_collage I) J) as (_ & HT & _).
  - intros g0 e Hin. apply df_first_keys_in in Hin. cbn in Hin.
    apply in_map_iff. exists (g0, e). split; [reflexivity|exact Hin].
  - exact HJ.
  - unfold sat_repr in Hr.
    destruct (key_lookup Nat.eq_dec x (sat_rows J)) as [[e t]|] eqn:Ek; [|discriminate].
    injection Hr as <-. apply key_lookup_in in Ek. exact (HT _ _ _ Ek).
Qed.

(* The identity transform applied to a term of declared generators and
   foreign keys leaves it as it is. *)
Lemma df_tfa_id {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  df_gf_in (map fst (inst_gens I)) t ->
  tf_apply Gen_eq_dec Sk_eq_dec (tf_id I) t = inl t.
Proof.
  induction t as [v|f args|a arg IH|k arg IH|g|s|o ty]; intro H;
    cbn [df_gf_in] in H; try contradiction.
  - cbn [tf_apply]. rewrite (IH H). reflexivity.
  - cbn [tf_apply]. unfold tf_gen_img. cbn [tf_gens tf_id].
    apply in_map_iff in H. destruct H as [p [Hp Hin]]. cbn in Hp. subst g.
    rewrite (df_assoc_map_fst Gen_eq_dec (fun g => t_gen g) (inst_gens I) p Hin).
    reflexivity.
Qed.

(* The labelled nulls among a type algebra's generators come from the
   collage's labelled nulls. *)
Lemma df_talg_gens_inl {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) s ty :
  In (inl s, ty) (talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T) ->
  In (s, ty) (col_sks C).
Proof.
  unfold talg_gens. intro H. apply in_app_or in H. destruct H as [H|H].
  - apply in_map_iff in H. destruct H as [p [E Hp]]. injection E as E1 E2.
    apply df_first_keys_in in Hp. destruct p as [s' ty']. cbn in *. subst. exact Hp.
  - apply in_flat_map in H. destruct H as [en [_ H]].
    apply in_flat_map in H. destruct H as [x [_ H]].
    apply in_map_iff in H. destruct H as [p [E _]]. discriminate E.
Qed.

(* ------------------------------------------------------------------ *)
(* The identity law.                                                   *)
(* ------------------------------------------------------------------ *)

Section IdLaw.
Variables (V Ty Sym EnS FkS AttS EnT FkT AttT Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (EnS_eq_dec  : forall x y : EnS,  {x = y} + {x <> y})
         (FkS_eq_dec  : forall x y : FkS,  {x = y} + {x <> y})
         (AttS_eq_dec : forall x y : AttS, {x = y} + {x <> y})
         (EnT_eq_dec  : forall x y : EnT,  {x = y} + {x <> y})
         (FkT_eq_dec  : forall x y : FkT,  {x = y} + {x <> y})
         (AttT_eq_dec : forall x y : AttT, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (d : decider V Ty EnT Sym FkT AttT Gen Sk Obj
                (collage V Ty EnT Sym FkT AttT Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym EnS FkS AttS EnT FkT AttT Obj)
         (I : inst_pres V Ty EnT Sym FkT AttT Gen Sk Obj)
         (J : sat_tables V Ty EnT Sym FkT AttT Gen Sk Obj)
         (A : talg V Ty Sym Sk AttT Obj)
         (oI : delta_out V Ty Sym EnS FkS AttS Sk AttT Obj).
Variable HJ : saturate_inst EnT_eq_dec FkT_eq_dec Gen_eq_dec d fuel I = run_ok J.
Variable HA : talg_of V_eq_dec Ty_eq_dec EnT_eq_dec Sym_eq_dec
      FkT_eq_dec AttT_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (inst_sch I) (inst_collage I) J = ta_ok A.
Variable HD : delta_inst V Ty Sym EnS FkS AttS EnT FkT AttT Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec EnS_eq_dec FkS_eq_dec AttS_eq_dec
      EnT_eq_dec FkT_eq_dec AttT_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
      = dl_ok oI.

Lemma df_id_gens p :
  In p (inst_gens (dlo_pres oI)) ->
  delta_trans_gen V Ty Sym EnS FkS AttS EnT FkT AttT Gen Sk Gen Sk Obj
    FkT_eq_dec Gen_eq_dec Gen_eq_dec (tf_id I) J J p
  = dtr_ok (fst p, t_gen (fst p)).
Proof.
  intro Hp.
  destruct (df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)
    as [Hg _].
  rewrite Hg in Hp.
  destruct (delta_inst_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)
    as (rows & data & Hrows & _ & Hr & _).
  rewrite Hr in Hp. destruct p as [r en].
  apply Hrows in Hp. destruct Hp as [_ [en2 [x [_ [Hx ->]]]]].
  pose proof HJ as HS. unfold saturate_inst in HS.
  destruct (sat_en_repr EnT_eq_dec FkT_eq_dec Gen_eq_dec _ d fuel _ J HS x en2 Hx)
    as [r0 [Hr0 Hnf]].
  unfold delta_trans_gen. cbn [fst snd]. rewrite Hr0. cbn [dl_of_option dt_of_src dt_bind].
  rewrite (df_dt_trans0_id Gen_eq_dec I r0 (df_repr_decl _ _ _ d fuel I J x r0 HJ Hr0)).
  cbn [dt_bind]. rewrite Hnf. reflexivity.
Qed.

Lemma df_id_sks p :
  In p (inst_sks (dlo_pres oI)) ->
  delta_trans_sk V Ty Sym EnS FkS AttS EnT FkT AttT Gen Sk Gen Sk Obj
    FkT_eq_dec AttT_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec (tf_id I) J J A p
  = dtr_ok (fst p, t_sk (fst p)).
Proof.
  intro Hp.
  destruct (df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)
    as [_ Hs].
  rewrite Hs in Hp.
  assert (Hmem : talg_gen_mem AttT_eq_dec Sk_eq_dec (fst p) (talg_sks A) = true).
  { apply talg_gen_mem_iff. exists (snd p). destruct p; exact Hp. }
  rewrite (talg_of_sks_eq _ _ _ _ _ _ _ _ _ _ _ _ _ HA) in Hp.
  destruct p as [[s|[x a]] ty]; cbn [fst snd] in *.
  - apply df_talg_gens_inl in Hp. cbn in Hp.
    unfold delta_trans_sk. cbn [fst delta_reprT dt_of_src dt_bind tf_apply].
    unfold tf_sk_img, tf_id. cbn [tf_sks].
    rewrite (df_assoc_map_fst Sk_eq_dec (fun s => t_sk s) (inst_sks I) (s, ty) Hp).
    cbn [delta_intoY]. unfold talg_sk_value. cbn [fst]. rewrite Hmem.
    reflexivity.
  - destruct (talg_gens_row _ _ _ _ _ _ x a ty Hp) as [en Hx].
    pose proof HJ as HS. unfold saturate_inst in HS.
    destruct (sat_en_repr EnT_eq_dec FkT_eq_dec Gen_eq_dec _ d fuel _ J HS x en Hx)
      as [r0 [Hr0 Hnf]].
    unfold delta_trans_sk. cbn [fst delta_reprT]. rewrite Hr0.
    cbn [dl_of_option dl_bind dt_of_src dt_bind tf_apply].
    rewrite (df_tfa_id Gen_eq_dec Sk_eq_dec I r0 (df_repr_decl _ _ _ d fuel I J x r0 HJ Hr0)).
    cbn [delta_intoY]. rewrite Hnf. cbn [dl_of_option dl_bind].
    unfold talg_att_value. rewrite Hmem. reflexivity.
Qed.
End IdLaw.

Lemma delta_functor_id_proof : delta_functor_id.
Proof.
  unfold delta_functor_id.
  intros V Ty Sym EnS FkS AttS EnT FkT AttT Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    EnS_eq_dec FkS_eq_dec AttS_eq_dec EnT_eq_dec FkT_eq_dec AttT_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Row_eq_dec Y_eq_dec d fuel M I J A oI HJ HA HD.
  exists (mk_delta_trans_out oI oI (tf_id (dlo_pres oI))).
  refine (conj _ (conj eq_refl (conj eq_refl _))).
  - unfold delta_trans_sat. cbn [tf_src tf_dst tf_id].
    rewrite HJ, HA. unfold delta_trans. rewrite HD. cbn [dt_bind dt_of_src dt_of_dst].
    rewrite (df_dt_map_ok _ (fun p => (fst p, t_gen (fst p))) _
               (df_id_gens _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HJ HD)).
    cbn [dt_bind].
    rewrite (df_dt_map_ok _ (fun p => (fst p, t_sk (fst p))) _
               (df_id_sks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HJ HA HD)).
    reflexivity.
  - unfold tf_same. refine (conj eq_refl (conj eq_refl (conj _ _)));
      intros; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Inverting Delta on a transform.                                     *)
(* ------------------------------------------------------------------ *)

Section DTInv.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  {V_eq_dec    : forall x y : V,    {x = y} + {x <> y}}
  {Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}}
  {Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}}
  {En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}}
  {Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}}
  {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}
  {En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}}
  {Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}}
  {Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}}
  {Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}}
  {Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}}
  {Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}}
  {Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}}
  {Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}}.

Local Abbreviation DTS := (delta_trans_sat V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
  Gen2_eq_dec Sk2_eq_dec Obj_eq_dec).
Local Abbreviation DT := (delta_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
  Gen2_eq_dec Sk2_eq_dec Obj_eq_dec).
Local Abbreviation DTG := (delta_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec).
Local Abbreviation DTK := (delta_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
  Gen2_eq_dec Sk2_eq_dec).
Local Abbreviation T0 := (dt_trans0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj Gen1_eq_dec).
Local Abbreviation DM := (dt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj).

Lemma df_dts_inv {d1 fuel1 d2 fuel2 M h o} :
  DTS d1 fuel1 d2 fuel2 M h = dtr_ok o ->
  exists J1 A1 J2 A2,
    saturate_inst En2_eq_dec Fk2_eq_dec Gen1_eq_dec d1 fuel1 (tf_src h) = run_ok J1 /\
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Obj_eq_dec (inst_sch (tf_src h))
      (inst_collage (tf_src h)) J1 = ta_ok A1 /\
    saturate_inst En2_eq_dec Fk2_eq_dec Gen2_eq_dec d2 fuel2 (tf_dst h) = run_ok J2 /\
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec (inst_sch (tf_dst h))
      (inst_collage (tf_dst h)) J2 = ta_ok A2 /\
    DT M h J1 A1 J2 A2 = dtr_ok o.
Proof.
  unfold delta_trans_sat. intro H.
  destruct (saturate_inst _ _ _ d1 fuel1 (tf_src h)) as [J1|w] eqn:E1; [|discriminate].
  destruct (talg_of _ _ _ _ _ _ _ _ _ _ _ J1) as [A1|w] eqn:E2; [|discriminate].
  destruct (saturate_inst _ _ _ d2 fuel2 (tf_dst h)) as [J2|w] eqn:E3; [|discriminate].
  destruct (talg_of _ _ _ _ _ _ _ _ _ _ _ J2) as [A2|w] eqn:E4; [|discriminate].
  exists J1, A1, J2, A2. repeat split; assumption.
Qed.

Lemma df_dt_inv {M h J1 A1 J2 A2 o} :
  DT M h J1 A1 J2 A2 = dtr_ok o ->
  exists o1 o2 gs ss,
    delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M J1 A1
      = dl_ok o1 /\
    delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec M J2 A2
      = dl_ok o2 /\
    DM (DTG h J1 J2) (inst_gens (dlo_pres o1)) = dtr_ok gs /\
    DM (DTK h J1 J2 A2) (inst_sks (dlo_pres o1)) = dtr_ok ss /\
    o = mk_delta_trans_out o1 o2 (Build_transform (dlo_pres o1) (dlo_pres o2) gs ss).
Proof.
  unfold delta_trans. intro H.
  destruct (delta_inst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M J1 A1)
    as [o1|w] eqn:E1; [|discriminate]. cbn [dt_bind dt_of_src] in H.
  destruct (delta_inst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M J2 A2)
    as [o2|w] eqn:E2; [|discriminate]. cbn [dt_bind dt_of_dst] in H.
  destruct (DM (DTG h J1 J2) _) as [gs|w] eqn:E3; [|discriminate]. cbn [dt_bind] in H.
  destruct (DM (DTK h J1 J2 A2) _) as [ss|w] eqn:E4; [|discriminate]. cbn [dt_bind] in H.
  injection H as <-. exists o1, o2, gs, ss. repeat split; assumption.
Qed.

Lemma df_dt_map_some {A B : Type} (f : A -> delta_trans_run V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj B) (l : list A) (bs : list B) :
  DM f l = dtr_ok bs -> forall a, In a l -> exists b, f a = dtr_ok b.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H a' Ha'; cbn in H; [contradiction|].
  destruct (f a) as [b0|w] eqn:Hf; [|discriminate].
  destruct (DM f l) as [bs'|w] eqn:Hm; [|discriminate].
  destruct Ha' as [<-|Ha']; [exists b0; exact Hf|].
  exact (IH bs' eq_refl a' Ha').
Qed.

Lemma df_dtg_key h J1 J2 p b : DTG h J1 J2 p = dtr_ok b -> fst b = fst p.
Proof.
  unfold delta_trans_gen.
  destruct (sat_repr J1 (snd (fst p))) as [r0|]; cbn; [|discriminate].
  destruct (T0 h r0) as [bt|w]; cbn; [|discriminate].
  destruct (talg_nf Fk2_eq_dec Gen2_eq_dec J2 bt); [|discriminate].
  intro H. injection H as <-. reflexivity.
Qed.

Lemma df_dtg_fst h J1 J2 p q : fst p = fst q -> DTG h J1 J2 p = DTG h J1 J2 q.
Proof. destruct p, q; cbn; intros ->; reflexivity. Qed.

Lemma df_dtg_inv h J1 J2 p b :
  DTG h J1 J2 p = dtr_ok b ->
  exists r0 bt x', sat_repr J1 (snd (fst p)) = Some r0 /\ T0 h r0 = dtr_ok bt /\
    talg_nf Fk2_eq_dec Gen2_eq_dec J2 bt = Some x' /\
    b = (fst p, t_gen (fst (fst p), x')).
Proof.
  unfold delta_trans_gen.
  destruct (sat_repr J1 (snd (fst p))) as [r0|] eqn:E1; cbn; [|discriminate].
  destruct (T0 h r0) as [bt|w] eqn:E2; cbn; [|discriminate].
  destruct (talg_nf Fk2_eq_dec Gen2_eq_dec J2 bt) as [x'|] eqn:E3; [|discriminate].
  intro H. injection H as <-. exists r0, bt, x'. repeat split; assumption.
Qed.

Lemma df_dtk_key h J1 J2 A2 p b : DTK h J1 J2 A2 p = dtr_ok b -> fst b = fst p.
Proof.
  unfold delta_trans_sk.
  destruct (delta_reprT _ _ _ _ _ _ _ _ _ _ _ _ J1 _) as [a|w]; cbn; [|discriminate].
  destruct (tf_apply Gen1_eq_dec Sk1_eq_dec h a) as [bt|m]; [|discriminate].
  destruct (delta_intoY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A2 J2 bt) as [v|w]; cbn;
    [|discriminate].
  intro H. injection H as <-. reflexivity.
Qed.

Lemma df_dtk_fst h J1 J2 A2 p q : fst p = fst q -> DTK h J1 J2 A2 p = DTK h J1 J2 A2 q.
Proof. destruct p, q; cbn; intros ->; reflexivity. Qed.

Lemma df_dtk_inv h J1 J2 A2 p b :
  DTK h J1 J2 A2 p = dtr_ok b ->
  exists a bt v,
    delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj J1 (t_sk (fst p))
      = dl_ok a /\
    tf_apply Gen1_eq_dec Sk1_eq_dec h a = inl bt /\
    delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
      Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec A2 J2 bt = dl_ok v /\
    b = (fst p, dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk2 Obj v).
Proof.
  unfold delta_trans_sk.
  destruct (delta_reprT _ _ _ _ _ _ _ _ _ _ _ _ J1 _) as [a|w] eqn:E1; cbn; [|discriminate].
  destruct (tf_apply Gen1_eq_dec Sk1_eq_dec h a) as [bt|m] eqn:E2; [|discriminate].
  destruct (delta_intoY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A2 J2 bt) as [v|w] eqn:E3; cbn;
    [|discriminate].
  intro H. injection H as <-. exists a, bt, v. repeat split; assumption.
Qed.

(* trans0 agrees with tf_apply where it finishes. *)
Lemma df_t0_apply h r b : T0 h r = dtr_ok b -> tf_apply Gen1_eq_dec Sk1_eq_dec h r = inl b.
Proof.
  revert b. induction r as [v|f args|a arg IH|k arg IH|g|s|o ty]; intros b H;
    cbn [dt_trans0] in H; try discriminate.
  - destruct (T0 h arg) as [a'|w] eqn:E; cbn in H; [|discriminate].
    injection H as <-. cbn [tf_apply]. rewrite (IH a' eq_refl). reflexivity.
  - cbn [tf_apply]. destruct (tf_gen_img Gen1_eq_dec h g); [|discriminate].
    injection H as <-. reflexivity.
Qed.

Lemma df_apply_t0 {L : list Gen1} h r b :
  df_gf_in L r -> tf_apply Gen1_eq_dec Sk1_eq_dec h r = inl b -> T0 h r = dtr_ok b.
Proof.
  revert b. induction r as [v|f args|a arg IH|k arg IH|g|s|o ty]; intros b Hg H;
    cbn [df_gf_in] in Hg; try contradiction.
  - cbn [tf_apply] in H.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec h arg) as [a'|w] eqn:E; [|discriminate].
    injection H as <-. cbn [dt_trans0]. rewrite (IH a' Hg eq_refl). reflexivity.
  - cbn [tf_apply] in H. cbn [dt_trans0].
    destruct (tf_gen_img Gen1_eq_dec h g); [|discriminate].
    injection H as <-. reflexivity.
Qed.
End DTInv.

(* ------------------------------------------------------------------ *)
(* Named forms of the inner list functions on t_sym.                   *)
(* ------------------------------------------------------------------ *)

Lemma df_tfa_sk {V Ty En Sym Fk Att G1 S1 G2 S2 Obj : Type} G1d S1d
    (T : transform V Ty En Sym Fk Att G1 S1 G2 S2 Obj) s w :
  tf_apply G1d S1d T (t_sk s) = inl w -> tf_sk_img S1d T s = Some w.
Proof.
  cbn [tf_apply]. destruct (tf_sk_img S1d T s); intro H; [|discriminate].
  injection H as <-. reflexivity.
Qed.

Definition df_goA {V Ty En Sym Fk Att G1 S1 G2 S2 Obj : Type}
    (G1d : forall x y : G1, {x = y} + {x <> y})
    (S1d : forall x y : S1, {x = y} + {x <> y})
    (T : transform V Ty En Sym Fk Att G1 S1 G2 S2 Obj) :
    list (term V Ty Sym Fk Att G1 S1 Obj) ->
    list (term V Ty Sym Fk Att G2 S2 Obj) + tf_missing G1 S1 :=
  fix go xs :=
    match xs with
    | [] => inl []
    | x :: xs' =>
        match tf_apply G1d S1d T x with
        | inr e => inr e
        | inl y => match go xs' with inl ys => inl (y :: ys) | inr e => inr e end
        end
    end.

Lemma df_tfa_sym {V Ty En Sym Fk Att G1 S1 G2 S2 Obj : Type} G1d S1d
    (T : transform V Ty En Sym Fk Att G1 S1 G2 S2 Obj) f
    (args : list (term V Ty Sym Fk Att G1 S1 Obj)) :
  tf_apply G1d S1d T (t_sym f args) =
  match df_goA G1d S1d T args with inl ys => inl (t_sym f ys) | inr e => inr e end.
Proof. reflexivity. Qed.

Lemma df_goA_cons {V Ty En Sym Fk Att G1 S1 G2 S2 Obj : Type} G1d S1d
    (T : transform V Ty En Sym Fk Att G1 S1 G2 S2 Obj) x xs :
  df_goA G1d S1d T (x :: xs) =
  match tf_apply G1d S1d T x with
  | inr e => inr e
  | inl y => match df_goA G1d S1d T xs with inl ys => inl (y :: ys) | inr e => inr e end
  end.
Proof. reflexivity. Qed.

Definition df_goY (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (A : talg V Ty Sym Sk Att2 Obj)
    (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) :
    list (term V Ty Sym Fk2 Att2 Gen Sk Obj) ->
    delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      (list (talg_term V Ty Sym Sk Att2 Obj)) :=
  fix go ts :=
    match ts with
    | [] => dl_ok []
    | u :: us =>
        dl_bind (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                   Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec A J u) (fun u' =>
          dl_bind (go us) (fun us' => dl_ok (u' :: us')))
    end.

Lemma df_ity_sym V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec A J f args :
  delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec A J (t_sym f args) =
  dl_bind (df_goY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
             Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec A J args)
          (fun a => dl_ok (t_sym f a)).
Proof. reflexivity. Qed.

Lemma df_goY_cons V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec A J u us :
  df_goY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec A J (u :: us) =
  dl_bind (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
             Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec A J u) (fun u' =>
    dl_bind (df_goY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
               Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec A J us)
            (fun us' => dl_ok (u' :: us'))).
Proof. reflexivity. Qed.

Definition df_goC (V Ty Sym En1 Fk1 Att1 Att2 Sk2 Obj : Type) :
    list (talg_term V Ty Sym Sk2 Att2 Obj) ->
    list (term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk2 Att2) Obj) :=
  fix go ts :=
    match ts with
    | [] => []
    | u :: us => dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk2 Obj u :: go us
    end.

Lemma df_conv_sym V Ty Sym En1 Fk1 Att1 Att2 Sk2 Obj f args :
  dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk2 Obj (t_sym f args) =
  t_sym f (df_goC V Ty Sym En1 Fk1 Att1 Att2 Sk2 Obj args).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* The second transform of a composite, read through Delta.            *)
(* h: I1 -> I2 here plays u; J1, A1 (J2, A2) are the tables and type  *)
(* algebra of its source (target), o1, o2 the two Delta instances, gs  *)
(* and ss the images Delta_M h computes.                               *)
(* ------------------------------------------------------------------ *)

Section USide.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  {V_eq_dec    : forall x y : V,    {x = y} + {x <> y}}
  {Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}}
  {Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}}
  {En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}}
  {Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}}
  {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}
  {En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}}
  {Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}}
  {Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}}
  {Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}}
  {Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}}
  {Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}}
  {Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}}
  {Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}}
  {d : decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
         (collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)}
  {fuel : nat}
  {M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  {h : transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  {J1 : sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj}
  {A1 : talg V Ty Sym Sk1 Att2 Obj}
  {J2 : sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj}
  {A2 : talg V Ty Sym Sk2 Att2 Obj}
  {o1 : delta_out V Ty Sym En1 Fk1 Att1 Sk1 Att2 Obj}
  {o2 : delta_out V Ty Sym En1 Fk1 Att1 Sk2 Att2 Obj}
  {gs : list (delta_row En1 * term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk2 Att2) Obj)}
  {ss : list (talg_gen Sk1 Att2 * term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk2 Att2) Obj)}.

Local Abbreviation ITY1 := (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj
  Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec A1 J1).
Local Abbreviation ITY2 := (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
  Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec A2 J2).
Local Abbreviation CV1 := (dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk1 Obj).
Local Abbreviation CV2 := (dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk2 Obj).

Variables
  (HJ1 : saturate_inst En2_eq_dec Fk2_eq_dec Gen1_eq_dec d fuel (tf_src h) = run_ok J1)
  (HA1 : talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Obj_eq_dec (inst_sch (tf_src h))
      (inst_collage (tf_src h)) J1 = ta_ok A1)
  (HD1 : delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M J1 A1
      = dl_ok o1)
  (HG : dt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
      (delta_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
         Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec h J1 J2) (inst_gens (dlo_pres o1))
      = dtr_ok gs)
  (HK : dt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
      (delta_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
         Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
         h J1 J2 A2) (inst_sks (dlo_pres o1))
      = dtr_ok ss)
  (Hresp : df_respects_rows Fk2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec J1 J2 h).

Local Abbreviation OU := (Build_transform (dlo_pres o1) (dlo_pres o2) gs ss).

(* A row of J1 has a representative, which is read back to it. *)
Lemma df_u_repr x en :
  In x (sat_en En2_eq_dec J1 en) ->
  exists r, sat_repr J1 x = Some r /\ talg_nf Fk2_eq_dec Gen1_eq_dec J1 r = Some x.
Proof.
  intro Hx. pose proof HJ1 as HS. unfold saturate_inst in HS.
  exact (sat_en_repr En2_eq_dec Fk2_eq_dec Gen1_eq_dec _ d fuel _ J1 HS x en Hx).
Qed.

(* The image under Delta_M h of a generator (en, x). *)
Lemma df_u_gen en x w (Rd : forall a b : delta_row En1, {a = b} + {a <> b}) :
  assoc_lookup Rd (en, x) gs = Some w ->
  exists r b x', sat_repr J1 x = Some r /\
    talg_nf Fk2_eq_dec Gen1_eq_dec J1 r = Some x /\
    tf_apply Gen1_eq_dec Sk1_eq_dec h r = inl b /\
    talg_nf Fk2_eq_dec Gen2_eq_dec J2 b = Some x' /\
    w = t_gen (en, x').
Proof.
  intro Hl. apply df_assoc_in in Hl.
  destruct (df_dt_map_in _ _ _ HG _ Hl) as [q [Hq Hfq]].
  pose proof (df_dtg_key _ _ _ _ _ Hfq) as Ek. cbn [fst] in Ek.
  destruct (df_dtg_inv _ _ _ _ _ Hfq) as (r & b & x' & Hr & Ht & Hn & Eb).
  rewrite <- Ek in Hr, Eb. cbn [fst snd] in Hr, Eb.
  injection Eb as Ew.
  destruct (df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD1)
    as [Hgp _].
  rewrite Hgp in Hq.
  destruct (delta_inst_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD1)
    as (rows & data & Hrows & _ & Hrw & _).
  rewrite Hrw in Hq. destruct q as [rq enq]. cbn [fst] in Ek. subst rq.
  apply Hrows in Hq. destruct Hq as [_ [en2 [x0 [_ [Hx0 E0]]]]].
  injection E0 as _ <-.
  destruct (df_u_repr x en2 Hx0) as [r' [Hr' Hn']].
  rewrite Hr in Hr'. injection Hr' as <-.
  exists r, b, x'. repeat split; try assumption.
  exact (df_t0_apply _ _ _ Ht).
Qed.

(* The image under Delta_M h of a labelled null y. *)
Lemma df_u_sk y w (Yd : forall a b : talg_gen Sk1 Att2, {a = b} + {a <> b}) :
  assoc_lookup Yd y ss = Some w ->
  exists a b v,
    delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj J1 (t_sk y) = dl_ok a /\
    tf_apply Gen1_eq_dec Sk1_eq_dec h a = inl b /\ ITY2 b = dl_ok v /\ w = CV2 v.
Proof.
  intro Hl. apply df_assoc_in in Hl.
  destruct (df_dt_map_in _ _ _ HK _ Hl) as [q [Hq Hfq]].
  pose proof (df_dtk_key _ _ _ _ _ _ Hfq) as Ek. cbn [fst] in Ek.
  destruct (df_dtk_inv _ _ _ _ _ _ Hfq) as (a & b & v & Ha & Hb & Hv & Eb).
  rewrite <- Ek in Ha. injection Eb as Ew.
  exists a, b, v. repeat split; assumption.
Qed.

(* Reading a term of I1 in Delta_M(I1)'s algebra, then applying
   Delta_M h, is applying h, then reading in Delta_M(I2)'s algebra. *)
Lemma df_u_value (Rd : forall a b : delta_row En1, {a = b} + {a <> b})
    (Yd : forall a b : talg_gen Sk1 Att2, {a = b} + {a <> b}) :
  forall bt b' vt w,
    tf_apply Gen1_eq_dec Sk1_eq_dec h bt = inl b' ->
    ITY1 bt = dl_ok vt ->
    tf_apply Rd Yd OU (CV1 vt) = inl w ->
    exists v', ITY2 b' = dl_ok v' /\ CV2 v' = w.
Proof.
  intro bt. induction bt as [x|f args IH|att arg _|k arg _|g|s|o ty] using df_term_ind;
    intros b' vt w H1 H2 H3.
  - (* variable *)
    cbn [tf_apply] in H1. injection H1 as <-. cbn [delta_intoY] in H2.
    injection H2 as <-. cbn [dt_convert tf_apply] in H3. injection H3 as <-.
    exists (t_var x). split; reflexivity.
  - (* symbol *)
    rewrite df_tfa_sym in H1.
    destruct (df_goA Gen1_eq_dec Sk1_eq_dec h args) as [bs'|e] eqn:EA; [|discriminate].
    injection H1 as <-.
    rewrite df_ity_sym in H2.
    destruct (df_goY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec A1 J1 args) as [vts|e] eqn:EY;
      [|discriminate].
    cbn [dl_bind] in H2. injection H2 as <-.
    rewrite df_conv_sym, df_tfa_sym in H3.
    destruct (df_goA Rd Yd OU (df_goC V Ty Sym En1 Fk1 Att1 Att2 Sk1 Obj vts)) as [ws|e] eqn:EW;
      [|discriminate].
    injection H3 as <-.
    assert (L : forall args bs' vts ws,
      Forall (fun bt => forall b' vt w,
        tf_apply Gen1_eq_dec Sk1_eq_dec h bt = inl b' -> ITY1 bt = dl_ok vt ->
        tf_apply Rd Yd OU (CV1 vt) = inl w ->
        exists v', ITY2 b' = dl_ok v' /\ CV2 v' = w) args ->
      df_goA Gen1_eq_dec Sk1_eq_dec h args = inl bs' ->
      df_goY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec A1 J1 args = dl_ok vts ->
      df_goA Rd Yd OU (df_goC V Ty Sym En1 Fk1 Att1 Att2 Sk1 Obj vts) = inl ws ->
      exists vs', df_goY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec A2 J2 bs' = dl_ok vs' /\
                  df_goC V Ty Sym En1 Fk1 Att1 Att2 Sk2 Obj vs' = ws).
    { clear. intro args. induction args as [|a args IHa];
        intros bs' vts ws HF E1 E2 E3.
      - cbn in E1. injection E1 as <-. cbn in E2. injection E2 as <-.
        cbn in E3. injection E3 as <-. exists []. split; reflexivity.
      - inversion HF as [|a0 l0 Ha HF']; subst a0 l0.
        rewrite df_goA_cons in E1.
        destruct (tf_apply Gen1_eq_dec Sk1_eq_dec h a) as [a'|e] eqn:Ea; [|discriminate].
        destruct (df_goA Gen1_eq_dec Sk1_eq_dec h args) as [bs''|e] eqn:Eas;
          [|discriminate].
        injection E1 as <-.
        rewrite df_goY_cons in E2.
        destruct (ITY1 a) as [va|e] eqn:Eva; [|discriminate]. cbn [dl_bind] in E2.
        destruct (df_goY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec A1 J1 args) as [vts'|e] eqn:Evs;
          [|discriminate].
        cbn [dl_bind] in E2. injection E2 as <-.
        cbn [df_goC] in E3. fold (df_goC V Ty Sym En1 Fk1 Att1 Att2 Sk1 Obj) in E3.
        rewrite df_goA_cons in E3.
        destruct (tf_apply Rd Yd OU (CV1 va)) as [wa|e] eqn:Ewa; [|discriminate].
        destruct (df_goA Rd Yd OU (df_goC V Ty Sym En1 Fk1 Att1 Att2 Sk1 Obj vts')) as [ws'|e] eqn:Ews;
          [|discriminate].
        injection E3 as <-.
        destruct (Ha a' va wa eq_refl eq_refl Ewa) as [va' [Hva' Ecv]].
        destruct (IHa bs'' vts' ws' HF' eq_refl eq_refl Ews) as [vs'' [Hvs'' Ecs]].
        exists (va' :: vs''). rewrite df_goY_cons, Hva'. cbn [dl_bind].
        rewrite Hvs''. cbn [dl_bind]. split; [reflexivity|].
        cbn [df_goC]. fold (df_goC V Ty Sym En1 Fk1 Att1 Att2 Sk2 Obj).
        rewrite Ecv, Ecs. reflexivity. }
    destruct (L args bs' vts ws IH EA EY EW) as [vs' [Hvs' Ecs]].
    exists (t_sym f vs'). rewrite df_ity_sym, Hvs'. cbn [dl_bind].
    split; [reflexivity|]. rewrite df_conv_sym, Ecs. reflexivity.
  - (* attribute *)
    cbn [tf_apply] in H1.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec h arg) as [b0|e] eqn:Eb0; [|discriminate].
    injection H1 as <-.
    cbn [delta_intoY] in H2.
    destruct (talg_nf Fk2_eq_dec Gen1_eq_dec J1 arg) as [x2|] eqn:Enf; [|discriminate].
    cbn [dl_of_option dl_bind] in H2. unfold talg_att_value in H2.
    destruct (talg_gen_mem Att2_eq_dec Sk1_eq_dec (inr (x2, att)) (talg_sks A1)) eqn:Em;
      [|discriminate].
    cbn [dl_of_option] in H2. injection H2 as <-.
    cbn [dt_convert] in H3. apply df_tfa_sk in H3.
    unfold tf_sk_img in H3. cbn [tf_sks] in H3. rename H3 into El.
    destruct (df_u_sk _ _ Yd El) as (a & b & v & Ha & Hb & Hv & Ew).
    cbn [delta_reprT] in Ha.
    destruct (sat_repr J1 x2) as [r2|] eqn:Er2; [|discriminate].
    cbn [dl_of_option dl_bind] in Ha. injection Ha as <-.
    cbn [tf_apply] in Hb.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec h r2) as [r2'|e] eqn:Er2'; [|discriminate].
    injection Hb as <-.
    cbn [delta_intoY] in Hv.
    destruct (talg_nf Fk2_eq_dec Gen2_eq_dec J2 r2') as [x3|] eqn:En3; [|discriminate].
    cbn [dl_of_option dl_bind] in Hv.
    (* r2 is read back to x2 *)
    apply talg_gen_mem_iff in Em. destruct Em as [ty Em].
    rewrite (talg_of_sks_eq _ _ _ _ _ _ _ _ _ _ _ _ _ HA1) in Em.
    destruct (talg_gens_row _ _ _ _ _ _ _ _ _ Em) as [en Hx2].
    destruct (df_u_repr x2 en Hx2) as [r2'' [Er2'' Hn2]].
    rewrite Er2 in Er2''. injection Er2'' as <-.
    pose proof (Hresp arg r2 b0 r2' x2 Enf Hn2 Eb0 Er2') as Eq3.
    exists v. split; [|exact (eq_sym Ew)].
    cbn [delta_intoY]. rewrite Eq3, En3. cbn [dl_of_option dl_bind]. exact Hv.
  - (* foreign key *)
    cbn [delta_intoY] in H2. discriminate.
  - (* generator *)
    cbn [delta_intoY] in H2. discriminate.
  - (* labelled null *)
    cbn [delta_intoY] in H2. unfold talg_sk_value in H2.
    destruct (talg_gen_mem Att2_eq_dec Sk1_eq_dec (inl s) (talg_sks A1)); [|discriminate].
    cbn [dl_of_option] in H2. injection H2 as <-.
    cbn [dt_convert] in H3. apply df_tfa_sk in H3.
    unfold tf_sk_img in H3. cbn [tf_sks] in H3. rename H3 into El.
    destruct (df_u_sk _ _ Yd El) as (a & b & v & Ha & Hb & Hv & Ew).
    cbn [delta_reprT] in Ha. injection Ha as <-.
    rewrite H1 in Hb. injection Hb as <-.
    exists v. split; [exact Hv | exact (eq_sym Ew)].
  - (* external value *)
    cbn [tf_apply] in H1. injection H1 as <-. cbn [delta_intoY] in H2.
    injection H2 as <-. cbn [dt_convert tf_apply] in H3. injection H3 as <-.
    exists (t_obj o ty). split; reflexivity.
Qed.
End USide.

Lemma df_tfa_gen {V Ty En Sym Fk Att G1 S1 G2 S2 Obj : Type} G1d S1d
    (T : transform V Ty En Sym Fk Att G1 S1 G2 S2 Obj) g w :
  tf_apply G1d S1d T (t_gen g) = inl w -> tf_gen_img G1d T g = Some w.
Proof.
  cbn [tf_apply]. destruct (tf_gen_img G1d T g); intro H; [|discriminate].
  injection H as <-. reflexivity.
Qed.

(* The composite applied to a term of declared generators and foreign
   keys of t's source: first t, then u. *)
Lemma df_comp_apply {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    G1d S1d G2d S2d P2d
    (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj) :
  tf_comp G1d S1d G2d S2d P2d t u = inl c ->
  forall r bt, df_gf_in (map fst (inst_gens (tf_src t))) r ->
  tf_apply G1d S1d t r = inl bt ->
  exists b3, tf_apply G1d S1d c r = inl b3 /\ tf_apply G2d S2d u bt = inl b3.
Proof.
  intros Hc.
  destruct (tf_comp_images_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc)
    as (_ & _ & Hg & _).
  intro r. induction r as [v|f args|a arg IH|k arg IH|g|s|o ty]; intros bt Hgf H;
    cbn [df_gf_in] in Hgf; try contradiction.
  - cbn [tf_apply] in H.
    destruct (tf_apply G1d S1d t arg) as [a'|e] eqn:E; [|discriminate].
    injection H as <-. destruct (IH a' Hgf eq_refl) as [b3 [H1 H2]].
    exists (t_fk k b3). cbn [tf_apply]. rewrite H1, H2. split; reflexivity.
  - apply df_tfa_gen in H.
    apply in_map_iff in Hgf. destruct Hgf as [p [Ep Hp]].
    destruct (Hg g) as (v & w & Hv & Hw & Hcw).
    { exists (snd p). rewrite <- Ep. destruct p; exact Hp. }
    rewrite H in Hv. injection Hv as <-.
    exists w. cbn [tf_apply]. rewrite Hcw. split; [reflexivity|exact Hw].
Qed.

(* ------------------------------------------------------------------ *)
(* The composite law.                                                  *)
(* ------------------------------------------------------------------ *)

Lemma delta_functor_comp_proof : delta_functor_comp.
Proof.
  unfold delta_functor_comp.
  intros V Ty Sym EnS FkS AttS EnT FkT AttT Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec EnS_eq_dec FkS_eq_dec AttS_eq_dec EnT_eq_dec
    FkT_eq_dec AttT_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Gen3_eq_dec Sk3_eq_dec Obj_eq_dec P2_eq_dec Row_eq_dec Y1_eq_dec Y2_eq_dec
    PD2_eq_dec d1 n1 d2 n2 d3 n3 M t u c J2 J3 ot ou c'
    Hc HJ2 HJ3 Hresp Ht Hu Hc'.
  (* Invert the two Delta runs and identify the shared tables. *)
  destruct (df_dts_inv Ht) as (J1 & A1 & J2t & A2t & HJ1 & HA1 & HJ2t & HA2t & Htr).
  destruct (df_dts_inv Hu) as (J2u & A2 & J3u & A3 & HJ2u & HA2 & HJ3u & HA3 & Hur).
  rewrite HJ2 in HJ2u. injection HJ2u as <-.
  rewrite HJ3 in HJ3u. injection HJ3u as <-.
  pose proof (tf_comp_needs_match_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc)
    as Emid.
  rewrite Emid, HJ2 in HJ2t. injection HJ2t as <-.
  rewrite Emid, HA2 in HA2t. injection HA2t as <-.
  destruct (df_dt_inv Htr) as (o1 & o2 & gsT & ssT & HD1 & HD2 & HGT & HKT & ->).
  destruct (df_dt_inv Hur) as (o2' & o3 & gsU & ssU & HD2' & HD3 & HGU & HKU & ->).
  rewrite HD2 in HD2'. injection HD2' as <-.
  cbn [dto_trans dto_src dto_dst] in *.
  destruct (tf_comp_images_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc)
    as (Esc & Edc & Hcg & Hcs).
  destruct (tf_comp_images_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc')
    as (Esc' & Edc' & Hc'g & Hc's).
  cbn [tf_src tf_dst] in Esc', Edc', Hc'g, Hc's.
  (* The generators. *)
  assert (Gc : forall p, In p (inst_gens (dlo_pres o1)) ->
    exists b, delta_trans_gen V Ty Sym EnS FkS AttS EnT FkT AttT Gen1 Sk1 Gen3 Sk3 Obj
                FkT_eq_dec Gen1_eq_dec Gen3_eq_dec c J1 J3 p = dtr_ok b /\
              tf_gen_img Row_eq_dec c' (fst p) = Some (snd b)).
  { intros p Hp.
    destruct (df_dt_map_some _ _ _ HGT p Hp) as [bT HbT].
    destruct (df_dtg_inv _ _ _ _ _ HbT) as (r0 & bt & x2 & Hr0 & Ht0 & Hn2 & EbT).
    pose proof (df_dt_map_lookup Row_eq_dec _ _ _ HGT
                  (df_dtg_key _ _ _) (df_dtg_fst _ _ _) p bT Hp HbT) as HlT.
    destruct (Hc'g (fst p)) as (v & w & Hv & Hw & Hcw).
    { exists (snd p). destruct p; exact Hp. }
    unfold tf_gen_img in Hv. cbn [tf_gens] in Hv.
    assert (Ev : Some v = Some (snd bT)) by (rewrite <- Hv; exact HlT).
    injection Ev as ->. rewrite EbT in Hw. cbn [snd] in Hw.
    apply df_tfa_gen in Hw. unfold tf_gen_img in Hw. cbn [tf_gens] in Hw.
    destruct (df_u_gen HJ2 HD2 HGU _ _ _ _ Hw) as (r2 & b2 & x3 & Hr2 & Hn2' & Hb2 & Hn3 & ->).
    assert (Hgf : df_gf_in (map fst (inst_gens (tf_src t))) r0)
      by exact (df_repr_decl _ _ _ d1 n1 (tf_src t) J1 _ r0 HJ1 Hr0).
    destruct (df_comp_apply _ _ _ _ _ t u c Hc r0 bt Hgf (df_t0_apply _ _ _ Ht0))
      as (b3 & Hcb3 & Hub3).
    pose proof (Hresp bt r2 b3 b2 x2 Hn2 Hn2' Hub3 Hb2) as E3. rewrite Hn3 in E3.
    exists (fst p, t_gen (fst (fst p), x3)). split; [|exact Hcw].
    unfold delta_trans_gen. rewrite Hr0. cbn [dl_of_option dt_of_src dt_bind].
    rewrite (df_apply_t0 (L := map fst (inst_gens (tf_src t))) c r0 b3 Hgf Hcb3).
    cbn [dt_bind]. rewrite E3. reflexivity. }
  (* The labelled nulls. *)
  assert (Kc : forall p, In p (inst_sks (dlo_pres o1)) ->
    exists b, delta_trans_sk V Ty Sym EnS FkS AttS EnT FkT AttT Gen1 Sk1 Gen3 Sk3 Obj
                FkT_eq_dec AttT_eq_dec Gen1_eq_dec Sk1_eq_dec Gen3_eq_dec Sk3_eq_dec
                c J1 J3 A3 p = dtr_ok b /\
              tf_sk_img Y1_eq_dec c' (fst p) = Some (snd b)).
  { intros p Hp.
    destruct (df_dt_map_some _ _ _ HKT p Hp) as [bK HbK].
    destruct (df_dtk_inv _ _ _ _ _ _ HbK) as (a & bt & vt & Ha & Hbt & Hvt & EbK).
    pose proof (df_dt_map_lookup Y1_eq_dec _ _ _ HKT
                  (df_dtk_key _ _ _ _) (df_dtk_fst _ _ _ _) p bK Hp HbK) as HlK.
    destruct (Hc's (fst p)) as (v & w & Hv & Hw & Hcw).
    { exists (snd p). destruct p; exact Hp. }
    unfold tf_sk_img in Hv. cbn [tf_sks] in Hv.
    assert (Ev : Some v = Some (snd bK)) by (rewrite <- Hv; exact HlK).
    injection Ev as ->. rewrite EbK in Hw. cbn [snd] in Hw.
    (* first t then u, on J1's representative of the null *)
    assert (L1 : exists b', tf_apply Gen1_eq_dec Sk1_eq_dec c a = inl b' /\
                            tf_apply Gen2_eq_dec Sk2_eq_dec u bt = inl b').
    { destruct (df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD1)
        as [_ Hs].
      rewrite Hs, (talg_of_sks_eq _ _ _ _ _ _ _ _ _ _ _ _ _ HA1) in Hp.
      destruct p as [[s|[x att]] ty]; cbn [fst] in Ha.
      - apply df_talg_gens_inl in Hp. cbn in Hp.
        cbn [delta_reprT] in Ha. injection Ha as <-.
        apply df_tfa_sk in Hbt.
        destruct (Hcs s) as (v0 & w' & Hv0 & Hw' & Hcw').
        { exists ty. exact Hp. }
        rewrite Hbt in Hv0. injection Hv0 as <-.
        exists w'. cbn [tf_apply]. rewrite Hcw'. split; [reflexivity|exact Hw'].
      - cbn [delta_reprT] in Ha.
        destruct (sat_repr J1 x) as [r0|] eqn:Hr0; [|discriminate].
        cbn [dl_of_option dl_bind] in Ha. injection Ha as <-.
        cbn [tf_apply] in Hbt.
        destruct (tf_apply Gen1_eq_dec Sk1_eq_dec t r0) as [bt0|e] eqn:Ebt0;
          [|discriminate].
        injection Hbt as <-.
        destruct (df_comp_apply _ _ _ _ _ t u c Hc r0 bt0
                    (df_repr_decl _ _ _ d1 n1 (tf_src t) J1 _ r0 HJ1 Hr0) Ebt0)
          as (b3 & Hcb3 & Hub3).
        exists (t_att att b3). cbn [tf_apply]. rewrite Hcb3, Hub3.
        split; reflexivity. }
    destruct L1 as (b' & Hcb' & Hub').
    destruct (df_u_value HJ2 HA2 HKU Hresp Row_eq_dec Y2_eq_dec bt b' vt w Hub' Hvt Hw)
      as (v' & Hv' & Ecv).
    exists (fst p, dt_convert V Ty Sym EnS FkS AttS AttT Sk3 Obj v').
    split; [|cbn [snd]; rewrite Ecv; exact Hcw].
    unfold delta_trans_sk. rewrite Ha. cbn [dt_of_src dt_bind].
    rewrite Hcb'. rewrite Hv'. reflexivity. }
  destruct (df_dt_map_total _ _ (fun p Hp => match Gc p Hp with
                                  ex_intro _ b (conj Hb _) => ex_intro _ b Hb end))
    as [gsC HgsC].
  destruct (df_dt_map_total _ _ (fun p Hp => match Kc p Hp with
                                  ex_intro _ b (conj Hb _) => ex_intro _ b Hb end))
    as [ssC HssC].
  exists (mk_delta_trans_out o1 o3
            (Build_transform (dlo_pres o1) (dlo_pres o3) gsC ssC)).
  refine (conj _ (conj eq_refl (conj eq_refl _))).
  - unfold delta_trans_sat. rewrite Esc, Edc, HJ1, HA1, HJ3, HA3.
    unfold delta_trans. rewrite HD1, HD3. cbn [dt_bind dt_of_src dt_of_dst].
    rewrite HgsC. cbn [dt_bind]. rewrite HssC. reflexivity.
  - unfold tf_same. cbn [tf_src tf_dst].
    refine (conj (eq_sym Esc') (conj (eq_sym Edc') (conj _ _))).
    + intros g [e Hin].
      destruct (Gc (g, e) Hin) as (b & Hb & Hl).
      cbn [fst] in Hl. rewrite Hl.
      exact (df_dt_map_lookup Row_eq_dec _ _ _ HgsC
                 (df_dtg_key _ _ _) (df_dtg_fst _ _ _) (g, e) b Hin Hb).
    + intros s [ty Hin].
      destruct (Kc (s, ty) Hin) as (b & Hb & Hl).
      cbn [fst] in Hl. rewrite Hl.
      exact (df_dt_map_lookup Y1_eq_dec _ _ _ HssC
                 (df_dtk_key _ _ _ _) (df_dtk_fst _ _ _ _) (s, ty) b Hin Hb).
Qed.
