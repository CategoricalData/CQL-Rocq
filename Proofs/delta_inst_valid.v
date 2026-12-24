(* Proofs for piece delta-inst-valid. Statements: Spec/delta_inst_valid.v.
   Proved: delta_inst_rows_proof, delta_inst_fks_proof, delta_inst_atts_proof,
   delta_inst_fks_land_proof, delta_inst_total_proof, delta_inst_terms_proof,
   delta_inst_finishes_proof, delta_inst_sat_eqs_proof (all eight). *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_translate Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.delta_inst Spec.delta_inst_valid
  Proofs.base_saturate Proofs.base_saturate_correct Proofs.base_talg
  Proofs.base_term Proofs.base_saturate_roundtrip.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section DLHelpers.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
Local Abbreviation DR := (delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Lemma dl_map_forall2 {A B : Type} (f : A -> DR B) (l : list A) (bs : list B) :
  dl_map f l = dl_ok bs -> Forall2 (fun a b => f a = dl_ok b) l bs.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H; cbn in H.
  - injection H as <-. constructor.
  - destruct (f a) as [b|w] eqn:Hf; [|discriminate].
    destruct (dl_map f l) as [bs'|w] eqn:Hm; [|discriminate].
    injection H as <-. constructor; [exact Hf|apply IH; reflexivity].
Qed.

Lemma dl_map_total {A B : Type} (f : A -> DR B) (l : list A) :
  (forall a, In a l -> exists b, f a = dl_ok b) ->
  exists bs, dl_map f l = dl_ok bs.
Proof.
  induction l as [|a l IH]; intros H; cbn.
  - eexists; reflexivity.
  - destruct (H a (or_introl eq_refl)) as [b Hb]. rewrite Hb.
    destruct IH as [bs Hbs].
    + intros a' Ha'. apply H. right. exact Ha'.
    + rewrite Hbs. eexists; reflexivity.
Qed.
End DLHelpers.

Lemma delta_rows_aux V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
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
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) :
  forall ens lss,
  dl_map (fun en => dl_bind (delta_en V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                              En1_eq_dec En2_eq_dec M J en)
                (fun rs => dl_ok (map (fun r => (r, en)) rs))) ens = dl_ok lss ->
  forall r en, In (r, en) (concat lss) <->
    In en ens /\ exists en2 x,
      Spec.base_mapping.map_en_img En1_eq_dec M en = Some en2
      /\ In x (Spec.base_saturate.sat_en En2_eq_dec J en2) /\ r = (en, x).
Proof.
  induction ens as [|e ens IH]; intros lss H r en; cbn in H.
  - injection H as <-. cbn. split; [intros [] | intros [[] _]].
  - destruct (dl_bind _ _) as [b|w] eqn:Hb; [|discriminate].
    destruct (dl_map _ ens) as [lss'|w] eqn:Hm; [|discriminate].
    injection H as <-. cbn [concat]. rewrite in_app_iff.
    rewrite (IH lss' eq_refl r en). cbn [In].
    unfold delta_en, dl_bind in Hb.
    destruct (Spec.base_mapping.map_en_img En1_eq_dec M e) as [en2|] eqn:He;
      [|discriminate].
    injection Hb as <-.
    assert (Hb' : forall x, In x (map (fun r0 => (r0, e)) (map (fun x0 => (e, x0))
              (Spec.base_saturate.sat_en En2_eq_dec J en2))) <->
        exists y, In y (Spec.base_saturate.sat_en En2_eq_dec J en2) /\ x = ((e, y), e)).
    { intro x. rewrite in_map_iff. split.
      - intros [x0 [E Hx]]. rewrite in_map_iff in Hx. destruct Hx as [y [E2 Hy]].
        subst. exists y. split; [exact Hy|reflexivity].
      - intros [y [Hy ->]]. exists (e, y). split; [reflexivity|].
        rewrite in_map_iff. exists y. split; [reflexivity|exact Hy]. }
    rewrite Hb'. split.
    + intros [[y [Hy E]]|[Hi Hx]].
      * injection E as E1 E2. subst. split; [left; reflexivity|].
        exists en2, y. repeat split; [exact He|exact Hy].
      * split; [right; exact Hi|exact Hx].
    + intros [[<-|Hi] Hx].
      * destruct Hx as [en2' [y [He' [Hy E]]]].
        rewrite He in He'. injection He' as <-.
        left. exists y. split; [exact Hy|]. rewrite E. reflexivity.
      * right. split; assumption.
Qed.

Section Inv.
Context (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
    (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj).

Local Abbreviation DI := (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A).

Lemma delta_inst_inv (out : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) :
  DI = dl_ok out ->
  exists rows data,
    (forall r en, In (r, en) rows <->
      In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) /\
      exists en2 x,
        Spec.base_mapping.map_en_img En1_eq_dec M en = Some en2
        /\ In x (Spec.base_saturate.sat_en En2_eq_dec J en2) /\ r = (en, x))
    /\ Forall2 (fun p d =>
          delta_row_data V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
            V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
            M J A (fst p) (snd p) = dl_ok d) rows data
    /\ dlo_rows out = rows
    /\ dlo_fks out = combine (map fst rows) (map (fun d => fst (fst d)) data)
    /\ dlo_atts out = combine (map fst rows) (map (fun d => snd (fst d)) data).
Proof.
  intro H. unfold delta_inst, dl_bind in H.
  unfold delta_rows, dl_bind in H.
  destruct (dl_map _ (Spec.base_schema.sch_ens _)) as [ls|w] eqn:Hl; [|discriminate].
  cbn in H.
  destruct (dl_map _ (concat ls)) as [data|w] eqn:Hd; [|discriminate].
  cbn in H.
  destruct (dl_map _ (talg_eqs A)) as [e1|w] eqn:He; [|discriminate].
  cbn in H.
  destruct (dl_map _ (talg_sks A)) as [e2|w] eqn:Hs; [|discriminate].
  cbn in H. injection H as <-.
  exists (concat ls), data. cbn [dlo_rows dlo_fks dlo_atts].
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - intros r0 en0. eapply delta_rows_aux; eassumption.
  - apply dl_map_forall2. exact Hd.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
End Inv.

Lemma delta_inst_rows_proof : delta_inst_rows.
Proof.
  unfold delta_inst_rows.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out r en H.
  destruct (delta_inst_inv _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out H) as [rows [data [Hr [_ [E _]]]]].
  rewrite E. apply Hr.
Qed.

(* Generic list facts. *)
Lemma kl_combine {K P D X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (R : P -> D -> Prop) (kf : P -> K) (h : D -> X)
    (rows : list P) (data : list D) :
  Forall2 R rows data ->
  forall p, In p rows ->
  exists p' d', In p' rows /\ kf p' = kf p /\ R p' d' /\
    key_lookup dec (kf p) (combine (map kf rows) (map h data)) = Some (h d').
Proof.
  intro HF. induction HF as [|p0 d0 rows data H0 HF IH]; intros p Hp.
  - destruct Hp.
  - cbn [combine map key_lookup].
    destruct (dec (kf p) (kf p0)) as [E|N].
    + exists p0, d0. repeat split; [left; reflexivity|symmetry; exact E|exact H0].
    + destruct Hp as [<-|Hp]; [exfalso; apply N; reflexivity|].
      destruct (IH p Hp) as [p' [d' [H1 [H2 [H3 H4]]]]].
      exists p', d'. repeat split; [right; exact H1|exact H2|exact H3|exact H4].
Qed.

Section DLKey.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
Local Abbreviation DR := (delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Lemma dl_map_key {K Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (g : K -> DR Y) {Z : Type} (l : list (K * Z)) (res : list (K * Y)) :
  dl_map (fun p => dl_bind (g (fst p)) (fun y => dl_ok (fst p, y))) l = dl_ok res ->
  forall p, In p l -> exists y, g (fst p) = dl_ok y /\ key_lookup dec (fst p) res = Some y.
Proof.
  revert res. induction l as [|q l IH]; intros res H p Hp; [destruct Hp|].
  cbn in H. destruct (g (fst q)) as [yq|w] eqn:Hq; [|discriminate].
  cbn in H. destruct (dl_map _ l) as [res'|w] eqn:Hm; [|discriminate].
  injection H as <-. cbn [key_lookup].
  destruct (dec (fst p) (fst q)) as [E|N].
  - exists yq. rewrite E. split; [exact Hq|reflexivity].
  - destruct Hp as [<-|Hp]; [exfalso; apply N; reflexivity|].
    destruct (IH res' eq_refl p Hp) as [y [H1 H2]]. exists y. split; assumption.
Qed.

Lemma delta_path_tables (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (p : list Fk2) :
  forall x y, delta_path V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2_eq_dec J p x = dl_ok y ->
    tables_path Fk2_eq_dec J p x = Some y.
Proof.
  induction p as [|k p IH]; intros x y H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (Spec.base_saturate.sat_fk Fk2_eq_dec J k x) as [z|] eqn:E;
      [|discriminate].
    cbn. rewrite E. exact (IH _ _ H).
Qed.
End DLKey.

Section RowData.
Context (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj).

Lemma row_data_fks r en d :
  delta_row_data V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A r en = dl_ok d ->
  dl_map (fun p => dl_bind (delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                              Fk1_eq_dec Fk2_eq_dec M J (fst p) r)
                     (fun y => dl_ok (fst p, y)))
         (fks_from En1_eq_dec Fk1_eq_dec (Spec.base_mapping.map_src M) en)
    = dl_ok (fst (fst d)).
Proof.
  unfold delta_row_data, dl_bind. intro H.
  destruct (dl_map _ (fks_from _ _ _ _)) as [fks|w] eqn:Hf; [|discriminate].
  destruct (dl_map _ (atts_from _ _ _ _)) as [atts|w] eqn:Ha; [|discriminate].
  injection H as <-. reflexivity.
Qed.

Lemma delta_fk_spec fk r y :
  delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk1_eq_dec Fk2_eq_dec M J fk r
    = dl_ok y ->
  exists q p y0 e1,
    Spec.base_mapping.map_fk_img Fk1_eq_dec M fk = Some (q, p)
    /\ tables_path Fk2_eq_dec J p (snd r) = Some y0
    /\ key_lookup Fk1_eq_dec fk (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))
         = Some (e1, fst y)
    /\ snd y = y0.
Proof.
  unfold delta_fk. intro H.
  destruct (Spec.base_mapping.map_fk_img Fk1_eq_dec M fk) as [[q p]|] eqn:E1;
    [|discriminate].
  cbn in H.
  destruct (delta_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ p (snd r)) as [y0|w] eqn:E2;
    [|discriminate].
  cbn in H.
  destruct (key_lookup Fk1_eq_dec fk _) as [[e1 en']|] eqn:E3; [|discriminate].
  injection H as <-. exists q, p, y0, e1. cbn.
  repeat split; try assumption.
  exact (delta_path_tables Fk2_eq_dec J p _ _ E2).
Qed.
End RowData.

Lemma delta_inst_fks_proof : delta_inst_fks.
Proof.
  unfold delta_inst_fks.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out r en e2 fk H Hin Hfk.
  destruct (delta_inst_inv _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out H) as [rows [data [Hr [HF [Erows [Efks _]]]]]].
  rewrite Erows in Hin.
  pose proof (Hr r en) as Hr1. destruct (proj1 Hr1 Hin) as [_ [en2 [x [_ [_ Er]]]]].
  destruct (kl_combine (delta_row_eq_dec En1_eq_dec) _ fst
    (fun d => fst (fst d)) rows data HF (r, en) Hin)
    as [[r' en'] [d' [Hp' [E1 [Hd' Hl]]]]].
  cbn in E1. subst r'.
  destruct (proj1 (Hr _ _) Hp') as [_ [en3 [x3 [_ [_ Er']]]]].
  rewrite Er in Er'. injection Er' as E3 _. subst en'. cbn in Hd'. cbn in Hl.
  pose proof (row_data_fks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A _ _ _ Hd') as Hm.
  destruct (dl_map_key Fk1_eq_dec
    (fun k => delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Fk1_eq_dec Fk2_eq_dec M J k r) _ _ Hm (fk, e2) Hfk)
    as [y [Hy Hly]].
  cbn in Hy, Hly.
  destruct (delta_fk_spec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk1_eq_dec Fk2_eq_dec M J _ _ _ Hy)
    as [q [p [y0 [e1 [Hq [Hp [Hs Hy0]]]]]]].
  pose proof (fks_from_sch _ _ En1_eq_dec Fk1_eq_dec _ _ _ _ Hfk) as Hs2.
  rewrite Hs in Hs2. injection Hs2 as _ E4.
  destruct y as [ey yy]. cbn in E4, Hy0. subst.
  exists q, p, y0, (fst (fst d')).
  rewrite Efks. repeat split; [exact Hq|exact Hp|exact Hl|exact Hly].
Qed.


(* The round trip of saturation (sections RT, RT2) and fks_from_sch are in
   Proofs/base_saturate_roundtrip.v. *)

(* ------------------------------------------------------------------ *)
(* Attributes: delta_att's value is F(att) evaluated in J.            *)
(* ------------------------------------------------------------------ *)

Lemma dl_bind_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X Y : Type}
    (r : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X)
    (f : X -> delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Y) b :
  dl_bind r f = dl_ok b -> exists a, r = dl_ok a /\ f a = dl_ok b.
Proof. destruct r as [a|w]; cbn; intro H; [exists a; split; [reflexivity|exact H]|discriminate H]. Qed.

Lemma dl_of_option_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X : Type}
    (o : option X) w b :
  @dl_of_option V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X o w = dl_ok b -> o = Some b.
Proof. destruct o; cbn; intro H; [injection H as ->; reflexivity|discriminate H]. Qed.

Section Atts.
Context (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj).
Local Abbreviation DR X := (delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X).
Local Abbreviation STM := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
Local Abbreviation TTM := (talg_term V Ty Sym Sk Att2 Obj).
Local Abbreviation TM2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
Local Abbreviation ATX := (delta_att_x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2_eq_dec J).
Local Abbreviation ATY := (delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                             Fk2_eq_dec Att2_eq_dec Sk_eq_dec A J).
Local Abbreviation RPT := (delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj J).
Local Abbreviation ITY := (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                             Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec A J).
Local Abbreviation TEV := (tables_eval Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A).

Definition goA (x : nat) : list STM -> DR (list TTM) :=
  fix go ts := match ts with
    | [] => dl_ok []
    | u :: us => dl_bind (ATY u x) (fun u' => dl_bind (go us) (fun us' => dl_ok (u' :: us')))
    end.
Lemma ATY_sym f args x : ATY (t_sym f args) x = dl_bind (goA x args) (fun a => dl_ok (t_sym f a)).
Proof. reflexivity. Qed.
Lemma goA_cons x u us :
  goA x (u :: us) = dl_bind (ATY u x) (fun u' => dl_bind (goA x us) (fun us' => dl_ok (u' :: us'))).
Proof. reflexivity. Qed.

Definition goT (x : nat) : list STM -> option (list TTM) :=
  fix go ts := match ts with
    | [] => Some []
    | u :: us => match TEV u x with
                 | Some (inr v) => match go us with Some vs => Some (v :: vs) | None => None end
                 | _ => None end
    end.
Lemma TEV_sym f args x : TEV (t_sym f args) x =
  match goT x args with Some vs => Some (inr (t_sym f vs)) | None => None end.
Proof. reflexivity. Qed.
Lemma goT_cons x u us : goT x (u :: us) =
  match TEV u x with
  | Some (inr v) => match goT x us with Some vs => Some (v :: vs) | None => None end
  | _ => None end.
Proof. reflexivity. Qed.

Definition goR : list TTM -> DR (list TM2) :=
  fix go ts := match ts with
    | [] => dl_ok []
    | u :: us => dl_bind (RPT u) (fun u' => dl_bind (go us) (fun us' => dl_ok (u' :: us')))
    end.
Lemma RPT_sym f args : RPT (t_sym f args) = dl_bind (goR args) (fun a => dl_ok (t_sym f a)).
Proof. reflexivity. Qed.
Lemma goR_cons u us :
  goR (u :: us) = dl_bind (RPT u) (fun u' => dl_bind (goR us) (fun us' => dl_ok (u' :: us'))).
Proof. reflexivity. Qed.

Definition goY : list TM2 -> DR (list TTM) :=
  fix go ts := match ts with
    | [] => dl_ok []
    | u :: us => dl_bind (ITY u) (fun u' => dl_bind (go us) (fun us' => dl_ok (u' :: us')))
    end.
Lemma ITY_sym f args : ITY (t_sym f args) = dl_bind (goY args) (fun a => dl_ok (t_sym f a)).
Proof. reflexivity. Qed.
Lemma goY_cons u us :
  goY (u :: us) = dl_bind (ITY u) (fun u' => dl_bind (goY us) (fun us' => dl_ok (u' :: us'))).
Proof. reflexivity. Qed.

Definition RTv (w : TTM) : Prop := forall t, RPT w = dl_ok t -> ITY t = dl_ok w.

Lemma RTv_sym f ws : Forall RTv ws -> RTv (t_sym f ws).
Proof.
  intros HF t H. rewrite RPT_sym in H. destruct (dl_bind_ok _ _ _ H) as [ts [E H1]].
  cbn in H1. injection H1 as <-. rewrite ITY_sym.
  enough (E2 : goY ts = dl_ok ws) by (rewrite E2; reflexivity).
  clear H. revert ts E. induction HF as [|w ws Hw HF IH]; intros ts E.
  - cbn in E. injection E as <-. reflexivity.
  - rewrite goR_cons in E. destruct (dl_bind_ok _ _ _ E) as [u [Eu E1]].
    destruct (dl_bind_ok _ _ _ E1) as [us [Eus E2]]. cbn in E2. injection E2 as <-.
    rewrite goY_cons, (Hw u Eu). cbn. rewrite (IH us Eus). reflexivity.
Qed.

Lemma ATX_ok x : forall s y, ATX s x = dl_ok y -> TEV s x = Some (inl y).
Proof.
  intro s. induction s as [v|f args|a arg IH|k arg IH|g|s|o ty]; intros y H;
    try (cbn in H; discriminate H).
  - cbn in H. injection H as <-. reflexivity.
  - cbn [delta_att_x] in H. destruct (dl_bind_ok _ _ _ H) as [z [Ez H1]].
    apply dl_of_option_ok in H1. cbn. rewrite (IH z Ez). rewrite H1. reflexivity.
  - destruct g.
Qed.

Context (HRT : forall y a w, talg_att_value Att2_eq_dec Sk_eq_dec A y a = Some w ->
  exists r, sat_repr J y = Some r /\ talg_nf Fk2_eq_dec Gen_eq_dec J r = Some y).

Lemma ATY_ok x : forall s w, ATY s x = dl_ok w -> TEV s x = Some (inr w) /\ RTv w.
Proof.
  refine (term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros v w H. cbn in H. discriminate H.
  - intros f args HF w H. rewrite ATY_sym in H. destruct (dl_bind_ok _ _ _ H) as [ws [E H1]].
    cbn in H1. injection H1 as <-.
    assert (K : goT x args = Some ws /\ Forall RTv ws).
    { clear H. revert ws E. induction HF as [|u us Hu HF IH]; intros ws E.
      - cbn in E. injection E as <-. split; [reflexivity|constructor].
      - rewrite goA_cons in E. destruct (dl_bind_ok _ _ _ E) as [u' [Eu E1]].
        destruct (dl_bind_ok _ _ _ E1) as [us' [Eus E2]]. cbn in E2. injection E2 as <-.
        destruct (Hu u' Eu) as [T1 R1]. destruct (IH us' Eus) as [T2 R2].
        rewrite goT_cons, T1, T2. split; [reflexivity|constructor; assumption]. }
    destruct K as [K1 K2]. rewrite TEV_sym, K1. split; [reflexivity|].
    apply RTv_sym. exact K2.
  - intros a arg _ w H. cbn [delta_att_y] in H. destruct (dl_bind_ok _ _ _ H) as [y [Ey H1]].
    apply dl_of_option_ok in H1. cbn. rewrite (ATX_ok x arg y Ey), H1. split; [reflexivity|].
    destruct (HRT y a w H1) as [r [Hr Hn]].
    unfold talg_att_value in H1.
    destruct (talg_gen_mem Att2_eq_dec Sk_eq_dec (inr (y, a)) (talg_sks A)) eqn:Em;
      [|discriminate H1].
    injection H1 as <-. intros t Ht. cbn in Ht. rewrite Hr in Ht. cbn in Ht.
    injection Ht as <-. cbn. rewrite Hn. cbn.
    unfold talg_att_value. rewrite Em. reflexivity.
  - intros k arg _ w H. cbn in H. discriminate H.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty w H. cbn in H. injection H as <-. split; [reflexivity|].
    intros t Ht. cbn in Ht. injection Ht as <-. reflexivity.
Qed.
End Atts.

Lemma talg_of_sks_eq {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (sc : schema V Ty En Sym Fk Att Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj) :
  talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = ta_ok A ->
  talg_sks A = talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T.
Proof.
  unfold talg_of.
  destruct (talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec T (col_eqs C)); [|intro H; discriminate H].
  destruct (talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec T (sch_eqs sc)); [|intro H; discriminate H].
  intro H. injection H as <-. reflexivity.
Qed.

Lemma talg_gens_row {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (sc : schema V Ty En Sym Fk Att Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) y a ty :
  In (inr (y, a), ty) (talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T) ->
  exists en, In y (sat_en En_eq_dec T en).
Proof.
  unfold talg_gens. intro H. apply in_app_or in H. destruct H as [H|H].
  - apply in_map_iff in H. destruct H as [p [E _]]. discriminate E.
  - apply in_flat_map in H. destruct H as [en [_ H]].
    apply in_flat_map in H. destruct H as [x [Hx H]].
    apply in_map_iff in H. destruct H as [p [E _]]. injection E as E1 _ _.
    subst x. exists en. exact Hx.
Qed.

Lemma dl_map_key3 {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    {K P Y E : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (g : K -> delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Y)
    (h : Y -> delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj E)
    (l : list (K * P)) (res : list ((K * Y) * E)) :
  dl_map (fun p => dl_bind (g (fst p)) (fun v => dl_bind (h v) (fun e => dl_ok ((fst p, v), e))))
    l = dl_ok res ->
  forall p, In p l -> exists y, g (fst p) = dl_ok y /\ key_lookup dec (fst p) (map fst res) = Some y.
Proof.
  revert res. induction l as [|q l IH]; intros res H p Hp; [destruct Hp|].
  cbn in H. destruct (g (fst q)) as [yq|w] eqn:Hq; [|discriminate].
  cbn in H. destruct (h yq) as [eq|w]; [|discriminate].
  cbn in H. destruct (dl_map _ l) as [res'|w] eqn:Hm; [|discriminate].
  injection H as <-. cbn [map fst key_lookup].
  destruct (dec (fst p) (fst q)) as [Eq|N].
  - exists yq. rewrite Eq. split; [exact Hq|reflexivity].
  - destruct Hp as [<-|Hp]; [exfalso; apply N; reflexivity|].
    destruct (IH res' eq_refl p Hp) as [y [H1 H2]]. exists y. split; assumption.
Qed.

Lemma delta_inst_atts_proof : delta_inst_atts.
Proof.
  unfold delta_inst_atts.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M d fuel sc C J A out r en att ty HS HA H Hin Hatt.
  assert (HRT : forall y a w, talg_att_value Att2_eq_dec Sk_eq_dec A y a = Some w ->
    exists r, sat_repr J y = Some r /\ talg_nf Fk2_eq_dec Gen_eq_dec J r = Some y).
  { intros y a w Hv. unfold talg_att_value in Hv.
    destruct (talg_gen_mem Att2_eq_dec Sk_eq_dec (inr (y, a)) (talg_sks A)) eqn:Em;
      [|discriminate Hv].
    apply talg_gen_mem_iff in Em. destruct Em as [ty0 Em].
    rewrite (talg_of_sks_eq _ _ _ _ _ _ _ _ _ _ _ _ _ HA) in Em.
    destruct (talg_gens_row _ _ _ _ _ _ _ _ _ Em) as [en2 Hy].
    exact (sat_en_repr En2_eq_dec Fk2_eq_dec Gen_eq_dec sc d fuel C J HS y en2 Hy). }
  destruct (delta_inst_inv _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out H) as [rows [data [Hr [HF [Erows [_ Eatts]]]]]].
  rewrite Erows in Hin.
  destruct (proj1 (Hr r en) Hin) as [_ [en2 [x [_ [_ Er]]]]].
  destruct (kl_combine (delta_row_eq_dec En1_eq_dec) _ fst
    (fun d => snd (fst d)) rows data HF (r, en) Hin)
    as [[r' en'] [d' [Hp' [E1 [Hd' Hl]]]]].
  cbn in E1. subst r'.
  destruct (proj1 (Hr _ _) Hp') as [_ [en3 [x3 [_ [_ Er']]]]].
  rewrite Er in Er'. injection Er' as E3 _. subst en'. cbn in Hd'. cbn in Hl.
  unfold delta_row_data in Hd'.
  destruct (dl_bind_ok _ _ _ Hd') as [fks [_ Hd2]].
  destruct (dl_bind_ok _ _ _ Hd2) as [atts [Ha Hd3]].
  cbn in Hd3. injection Hd3 as <-. cbn in Hl.
  destruct (dl_map_key3 Att1_eq_dec
    (fun k => delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec M J A k r)
    _ _ _ Ha (att, ty) Hatt) as [v [Hv Hkv]].
  cbn in Hv, Hkv.
  unfold delta_att in Hv.
  destruct (dl_bind_ok _ _ _ Hv) as [img [Ei Hv2]]. apply dl_of_option_ok in Ei.
  destruct (dl_bind_ok _ _ _ Hv2) as [ret [Ey Hv3]].
  destruct (dl_bind_ok _ _ _ Hv3) as [t [Et Hv4]].
  destruct (ATY_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec J A HRT (snd r) _ _ Ey) as [Te RT].
  pose proof (RT t Et) as Hv5. rewrite Hv4 in Hv5. injection Hv5 as ->.
  exists img, ret, (map fst atts).
  rewrite Eatts. repeat split; [exact Ei|exact Te|exact Hl|exact Hkv].
Qed.

(* ------------------------------------------------------------------ *)
(* Foreign keys land, and every well-sorted term has a value.          *)
(* ------------------------------------------------------------------ *)

Section Land.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
Context (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).
Context (sc : schema V Ty En Sym Fk Att Obj).
Context (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj)).
Context (fuel : nat).
Context (C : collage V Ty En Sym Fk Att Gen Sk Obj).
Context (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj).
Context (HS : saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T).

Lemma sat_en_row x e :
  In x (sat_en En_eq_dec T e) -> exists t, In (x, (e, t)) (sat_rows T).
Proof.
  unfold sat_en. intro H. apply in_map_iff in H. destruct H as [[y r0] [E Hin]].
  cbn in E. subst y. exists r0. exact (rows_of_in En_eq_dec _ _ _ _ Hin).
Qed.

Lemma sat_fk_step x e k e1 :
  In x (sat_en En_eq_dec T e) ->
  key_lookup Fk_eq_dec k (sch_fks sc) = Some (e, e1) ->
  exists z, sat_fk Fk_eq_dec T k x = Some z /\ In z (sat_en En_eq_dec T e1).
Proof.
  intros Hx Hk. destruct (sat_en_row x e Hx) as [t Ht].
  destruct (saturate_inv En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C T HS)
    as (Z & q & st & _ & _ & ET & (_ & _ & FK) & _).
  subst T. cbn [sat_rows] in Ht.
  destruct FK as (_ & _ & FK3).
  destruct (FK3 x e t Ht (in_nil (a:=x))) as (m & Hm & Hmf).
  destruct (Hmf k e1 (fks_from_of_key En_eq_dec Fk_eq_dec sc _ _ _ Hk)) as (z & tz & Hz & Hzr).
  exists z. unfold sat_fk. cbn [sat_fks]. rewrite Hm, Hz. split; [reflexivity|].
  unfold sat_en. cbn [sat_rows]. apply in_map_iff. exists (z, tz). split; [reflexivity|].
  exact (rows_of_back En_eq_dec _ _ _ _ Hzr).
Qed.

Lemma tables_path_lands p : forall f f' x,
  In x (sat_en En_eq_dec T f) ->
  path_end En_eq_dec Fk_eq_dec sc f p = Some f' ->
  exists y, tables_path Fk_eq_dec T p x = Some y /\ In y (sat_en En_eq_dec T f').
Proof.
  induction p as [|k p IH]; intros f f' x Hx Hp; cbn in Hp |- *.
  - injection Hp as <-. exists x. split; [reflexivity|exact Hx].
  - destruct (key_lookup Fk_eq_dec k (sch_fks sc)) as [[e0 e1]|] eqn:Hk; [|discriminate Hp].
    destruct (En_eq_dec e0 f) as [<-|N]; [|discriminate Hp].
    destruct (sat_fk_step x e0 k e1 Hx Hk) as [z [Hz Hzin]].
    rewrite Hz. exact (IH e1 f' z Hzin Hp).
Qed.
End Land.

Lemma delta_inst_fks_land_proof : delta_inst_fks_land.
Proof.
  unfold delta_inst_fks_land.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M d fuel C J A out r en e2 fk HS HA H Hens HF Hin Hfk.
  destruct (delta_inst_fks_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out r en e2 fk H Hin Hfk) as (q & p & y & fl & Hq & Hp & Hfl & Hy).
  exists fl, (e2, y). split; [exact Hfl|]. split; [exact Hy|].
  pose proof (fks_from_sch _ _ En1_eq_dec Fk1_eq_dec _ _ _ _ Hfk) as Hk.
  apply key_first in Hk.
  destruct (HF _ _ _ Hk) as (f & f' & q' & p' & Hf & Hf' & Hq' & Hpe).
  rewrite Hq in Hq'. injection Hq' as <- <-.
  pose proof (delta_inst_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out) as HR.
  destruct (proj1 (HR r en H) Hin) as [_ [en2 [x [Hen2 [Hx Er]]]]].
  rewrite Hf in Hen2. injection Hen2 as <-.
  apply (proj2 (HR (e2, y) e2 H)). split; [exact (Hens _ _ _ Hk)|].
  exists f', y. split; [exact Hf'|]. split; [|reflexivity].
  subst r. cbn in Hp.
  destruct (tables_path_lands En2_eq_dec Fk2_eq_dec Gen_eq_dec _ d fuel C J HS p f f' x Hx Hpe)
    as [y' [Hy' Hin']].
  rewrite Hp in Hy'. injection Hy' as <-. exact Hin'.
Qed.

Section OutEval.
Context {V Ty Sym En1 Fk1 Att1 Sk Att2 Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
    (r : Spec.delta_inst.delta_row En1).
Local Abbreviation STM1 := (Spec.base_schema.sch_term V Ty Sym Fk1 Att1 Obj).
Local Abbreviation TTM := (talg_term V Ty Sym Sk Att2 Obj).
Local Abbreviation OE := (fun t => out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out t r).

Definition goO : list STM1 -> option (list TTM) :=
  fix go ts := match ts with
    | [] => Some []
    | u :: us => match OE u with
                 | Some (inr v) => match go us with Some vs => Some (v :: vs) | None => None end
                 | _ => None end
    end.
Lemma OE_sym f args : OE (t_sym f args) =
  match goO args with Some vs => Some (inr (t_sym f vs)) | None => None end.
Proof. reflexivity. Qed.
Lemma goO_cons u us : goO (u :: us) =
  match OE u with
  | Some (inr v) => match goO us with Some vs => Some (v :: vs) | None => None end
  | _ => None end.
Proof. reflexivity. Qed.

Lemma goO_total args :
  (forall u, In u args -> exists w, OE u = Some (inr w)) -> exists vs, goO args = Some vs.
Proof.
  induction args as [|u us IH]; intro H.
  - exists []. reflexivity.
  - destruct (H u (or_introl eq_refl)) as [w Hw].
    destruct IH as [vs Hvs]; [intros u' h; apply H; right; exact h|].
    exists (w :: vs). rewrite goO_cons. cbn beta. rewrite Hw, Hvs. reflexivity.
Qed.
End OutEval.

Lemma atts_from_of_key {V Ty En Sym Fk Att Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (sc : schema V Ty En Sym Fk Att Obj) e a ty :
  key_lookup Att_eq_dec a (sch_atts sc) = Some (e, ty) ->
  In (a, ty) (atts_from En_eq_dec Att_eq_dec sc e).
Proof.
  intro H. apply key_first in H. unfold atts_from. apply in_map_iff.
  exists (a, (e, ty)). split; [reflexivity|]. apply filter_In. split; [exact H|].
  cbn. destruct (En_eq_dec e e); [reflexivity|contradiction].
Qed.

Lemma delta_inst_total_proof : delta_inst_total.
Proof.
  unfold delta_inst_total.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M d fuel C J A out r en t s HS HA H Hens HF Hin.
  revert s.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun t => forall s, ent_sort En1_eq_dec Fk1_eq_dec Att1_eq_dec
        (Spec.base_mapping.map_src M) en t = Some s ->
      exists v, out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out t r = Some v
      /\ match s, v with
         | Some e, inl r' => In (r', e) (Spec.delta_inst.dlo_rows out)
         | None, inr _ => True
         | _, _ => False
         end) _ _ _ _ _ _ _ t).
  - intros x s Hs. cbn in Hs. injection Hs as <-. exists (inl r). split; [reflexivity|exact Hin].
  - intros f args HFa s Hs. cbn [ent_sort] in Hs.
    match type of Hs with
    | (if forallb ?fb args then _ else _) = _ =>
        destruct (forallb fb args) eqn:Hfa; [|discriminate Hs]
    end. injection Hs as <-.
    rewrite forallb_forall in Hfa.
    destruct (goO_total En1_eq_dec Fk1_eq_dec Att1_eq_dec out r args) as [vs Hvs].
    { intros u Hu. pose proof (Hfa u Hu) as Hs.
      destruct (ent_sort En1_eq_dec Fk1_eq_dec Att1_eq_dec _ en u) as [[e|]|] eqn:Eu;
        try discriminate Hs.
      rewrite Forall_forall in HFa. destruct (HFa u Hu None Eu) as [v [Hv Hm]].
      destruct v as [r'|w]; [contradiction|]. exists w. exact Hv. }
    exists (inr (t_sym f vs)). split; [|exact I].
    rewrite (OE_sym En1_eq_dec Fk1_eq_dec Att1_eq_dec out r f args). cbn beta.
    rewrite Hvs. reflexivity.
  - intros a arg IH s Hs. cbn [ent_sort] in Hs.
    destruct (ent_sort En1_eq_dec Fk1_eq_dec Att1_eq_dec _ en arg) as [[e|]|] eqn:Ea;
      try discriminate Hs.
    destruct (key_lookup Att1_eq_dec a _) as [[e0 ty]|] eqn:Ek; [|discriminate Hs].
    destruct (En1_eq_dec e0 e) as [<-|N]; [|discriminate Hs]. injection Hs as <-.
    destruct (IH _ eq_refl) as [v [Hv Hm]]. destruct v as [r'|w]; [|contradiction].
    destruct (delta_inst_atts_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M d fuel _ C J A out r' e0 a ty HS HA H Hm
      (atts_from_of_key _ _ _ _ _ _ Ek)) as (img & w & al & _ & _ & Hal & Hw).
    exists (inr w). split; [|exact I].
    cbn. rewrite Hv, Hal, Hw. reflexivity.
  - intros k arg IH s Hs. cbn [ent_sort] in Hs.
    destruct (ent_sort En1_eq_dec Fk1_eq_dec Att1_eq_dec _ en arg) as [[e|]|] eqn:Ea;
      try discriminate Hs.
    destruct (key_lookup Fk1_eq_dec k _) as [[e0 e1]|] eqn:Ek; [|discriminate Hs].
    destruct (En1_eq_dec e0 e) as [<-|N]; [|discriminate Hs]. injection Hs as <-.
    destruct (IH _ eq_refl) as [v [Hv Hm]]. destruct v as [r'|w]; [|contradiction].
    destruct (delta_inst_fks_land_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M d fuel C J A out r' e0 e1 k HS HA H Hens HF Hm
      (fks_from_of_key En1_eq_dec Fk1_eq_dec _ _ _ _ Ek)) as (fl & r'' & Hfl & Hk & Hr'').
    exists (inl r''). split; [|exact Hr''].
    cbn. rewrite Hv, Hfl, Hk. reflexivity.
  - intros g. destruct g.
  - intros s0. destruct s0.
  - intros o ty s Hs. cbn in Hs. injection Hs as <-. exists (inr (t_obj o ty)).
    split; [reflexivity|exact I].
Qed.

(* ------------------------------------------------------------------ *)
(* All terms: out_eval agrees with tables_eval of the translation.     *)
(* ------------------------------------------------------------------ *)

Lemma key_lookup_In {K Z : Type} (dec : forall x y : K, {x = y} + {x <> y})
    k (l : list (K * Z)) z :
  key_lookup dec k l = Some z -> In (k, z) l.
Proof.
  induction l as [|[k0 z0] l IH]; cbn; intro H; [discriminate H|].
  destruct (dec k k0) as [->|N]; [injection H as <-; left; reflexivity|].
  right. exact (IH H).
Qed.

Lemma kl_combine_inv {K P D X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (R : P -> D -> Prop) (kf : P -> K) (h : D -> X)
    (rows : list P) (data : list D) :
  Forall2 R rows data -> forall k z,
  key_lookup dec k (combine (map kf rows) (map h data)) = Some z ->
  exists p d, In p rows /\ kf p = k /\ R p d /\ h d = z.
Proof.
  intro HF. induction HF as [|p0 d0 rows data H0 HF IH]; intros k z Hk.
  - discriminate Hk.
  - cbn [combine map key_lookup] in Hk.
    destruct (dec k (kf p0)) as [E|N].
    + injection Hk as <-. exists p0, d0.
      repeat split; [left; reflexivity|symmetry; exact E|exact H0].
    + destruct (IH k z Hk) as [p [d [H1 [H2 [H3 H4]]]]].
      exists p, d. repeat split; [right; exact H1|exact H2|exact H3|exact H4].
Qed.

Lemma dl_map_fst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type} {P Y K : Type}
    (f : P -> delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Y)
    (kp : P -> K) (ky : Y -> K)
    (Hf : forall p y, f p = dl_ok y -> ky y = kp p) :
  forall l res, dl_map f l = dl_ok res -> map ky res = map kp l.
Proof.
  induction l as [|q l IH]; intros res H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (f q) as [yq|w] eqn:Hq; cbn in H; [|discriminate].
    destruct (dl_map f l) as [res'|w] eqn:Hm; cbn in H; [|discriminate].
    injection H as <-. cbn. rewrite (Hf _ _ Hq), (IH _ eq_refl). reflexivity.
Qed.

Section OutRows.
Context (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
    (out : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj).
Context (H : delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A = dl_ok out).

Lemma out_fks_row r' fl k z :
  key_lookup (delta_row_eq_dec En1_eq_dec) r' (dlo_fks out) = Some fl ->
  key_lookup Fk1_eq_dec k fl = Some z ->
  exists en' e2, In (r', en') (dlo_rows out)
    /\ In (k, e2) (fks_from En1_eq_dec Fk1_eq_dec (Spec.base_mapping.map_src M) en').
Proof.
  intros H1 H2.
  destruct (delta_inst_inv _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out H) as [rows [data [Hr [HF [Erows [Efks _]]]]]].
  rewrite Efks in H1.
  destruct (kl_combine_inv _ _ fst (fun d => fst (fst d)) rows data HF r' fl H1)
    as [[r0 en'] [dd [Hp [E1 [Hd E2]]]]].
  cbn in E1, Hd, E2. subst r0.
  pose proof (row_data_fks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A _ _ _ Hd) as Hm.
  rewrite E2 in Hm.
  assert (Ek : map fst fl = map fst (fks_from En1_eq_dec Fk1_eq_dec
                                       (Spec.base_mapping.map_src M) en')).
  { refine (dl_map_fst _ fst fst _ _ _ Hm). intros p y Hy.
    destruct (dl_bind_ok _ _ _ Hy) as [a [_ Ha]]. injection Ha as <-. reflexivity. }
  apply key_lookup_In in H2.
  assert (Hk : In k (map fst fl)).
  { apply in_map_iff. exists (k, z). split; [reflexivity|exact H2]. }
  rewrite Ek in Hk. apply in_map_iff in Hk. destruct Hk as [[k0 e2] [Ek0 Hin]].
  cbn in Ek0. subst k0.
  exists en', e2. split; [rewrite Erows; exact Hp|exact Hin].
Qed.

Lemma out_atts_row r' al a z :
  key_lookup (delta_row_eq_dec En1_eq_dec) r' (dlo_atts out) = Some al ->
  key_lookup Att1_eq_dec a al = Some z ->
  exists en' ty, In (r', en') (dlo_rows out)
    /\ In (a, ty) (atts_from En1_eq_dec Att1_eq_dec (Spec.base_mapping.map_src M) en').
Proof.
  intros H1 H2.
  destruct (delta_inst_inv _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out H) as [rows [data [Hr [HF [Erows [_ Eatts]]]]]].
  rewrite Eatts in H1.
  destruct (kl_combine_inv _ _ fst (fun d => snd (fst d)) rows data HF r' al H1)
    as [[r0 en'] [dd [Hp [E1 [Hd E2]]]]].
  cbn in E1, Hd, E2. subst r0.
  unfold delta_row_data in Hd.
  destruct (dl_bind_ok _ _ _ Hd) as [fks [_ Hd2]].
  destruct (dl_bind_ok _ _ _ Hd2) as [atts [Ha Hd3]].
  cbn in Hd3. injection Hd3 as <-. cbn in E2. subst al.
  assert (Ek : map (fun y => fst (fst y)) atts
               = map fst (atts_from En1_eq_dec Att1_eq_dec (Spec.base_mapping.map_src M) en')).
  { refine (dl_map_fst _ fst (fun y => fst (fst y)) _ _ _ Ha). intros p y Hy.
    destruct (dl_bind_ok _ _ _ Hy) as [v [_ Hy2]].
    destruct (dl_bind_ok _ _ _ Hy2) as [e [_ Hy3]]. injection Hy3 as <-. reflexivity. }
  apply key_lookup_In in H2.
  assert (Hk : In a (map (fun y => fst (fst y)) atts)).
  { apply in_map_iff in H2. destruct H2 as [y [Ey Hy]]. apply in_map_iff.
    exists y. split; [rewrite Ey; reflexivity|exact Hy]. }
  rewrite Ek in Hk. apply in_map_iff in Hk. destruct Hk as [[a0 ty] [Ea0 Hin]].
  cbn in Ea0. subst a0.
  exists en', ty. split; [rewrite Erows; exact Hp|exact Hin].
Qed.
End OutRows.

Section TEval.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att Obj).
Local Abbreviation STM := (Spec.base_schema.sch_term V Ty Sym Fk Att Obj).
Local Abbreviation TTM := (talg_term V Ty Sym Sk Att Obj).
Local Abbreviation TE := (tables_eval Fk_eq_dec Att_eq_dec Sk_eq_dec J A).

Definition goE (x : nat) : list STM -> option (list TTM) :=
  fix go ts := match ts with
    | [] => Some []
    | u :: us => match TE u x with
                 | Some (inr v) => match go us with Some vs => Some (v :: vs) | None => None end
                 | _ => None end
    end.
Lemma TE_sym f args x : TE (t_sym f args) x =
  match goE x args with Some vs => Some (inr (t_sym f vs)) | None => None end.
Proof. reflexivity. Qed.
Lemma goE_cons x u us : goE x (u :: us) =
  match TE u x with
  | Some (inr v) => match goE x us with Some vs => Some (v :: vs) | None => None end
  | _ => None end.
Proof. reflexivity. Qed.

Lemma tables_eval_path (p : list Fk) : forall (t : STM) x y z,
  TE t x = Some (inl y) -> tables_path Fk_eq_dec J p y = Some z ->
  TE (apply_path p t) x = Some (inl z).
Proof.
  induction p as [|k p IH]; intros t x y z Ht Hp; cbn [tables_path] in Hp.
  - injection Hp as <-. exact Ht.
  - destruct (Spec.base_saturate.sat_fk Fk_eq_dec J k y) as [w|] eqn:Ew;
      [|discriminate Hp].
    change (apply_path (k :: p) t) with (apply_path p (t_fk k t)).
    apply (IH _ x w z); [|exact Hp].
    cbn [tables_eval]. rewrite Ht. cbv iota beta. rewrite Ew. reflexivity.
Qed.

Lemma tables_eval_subst (v : V) (u : STM) x y :
  TE u x = Some (inl y) ->
  forall s : STM, only_var V_eq_dec v s = true ->
  TE (term_subst1 V_eq_dec v u (sch_term_lift s)) x = TE s y.
Proof.
  intros Hu s. revert s.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun s => only_var V_eq_dec v s = true ->
       TE (term_subst1 V_eq_dec v u (sch_term_lift s)) x = TE s y) _ _ _ _ _ _ _).
  - intros w Hw. cbn [only_var] in Hw.
    destruct (V_eq_dec w v) as [->|N]; [|discriminate Hw].
    cbn [sch_term_lift term_subst1].
    destruct (V_eq_dec v v) as [_|N]; [exact Hu|contradiction].
  - intros f args HF Hs. cbn [only_var] in Hs. rewrite forallb_forall in Hs.
    cbn [sch_term_lift term_subst1].
    assert (G : goE x (map (term_subst1 V_eq_dec v u) (map sch_term_lift args))
                = goE y args).
    { revert Hs. induction HF as [|a0 args Ha0 HF IH]; intro Hs; [reflexivity|].
      cbn [map]. rewrite !goE_cons.
      rewrite (Ha0 (Hs a0 (or_introl eq_refl))).
      rewrite IH by (intros w Hw; apply Hs; right; exact Hw). reflexivity. }
    rewrite !TE_sym, G. reflexivity.
  - intros a arg IH Hs. cbn [only_var] in Hs.
    cbn [sch_term_lift term_subst1 tables_eval]. rewrite (IH Hs). reflexivity.
  - intros k arg IH Hs. cbn [only_var] in Hs.
    cbn [sch_term_lift term_subst1 tables_eval]. rewrite (IH Hs). reflexivity.
  - intros g. destruct g.
  - intros s0. destruct s0.
  - intros o ty _. reflexivity.
Qed.
End TEval.

Section TransArgs.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
Local Abbreviation TR := (map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                            V_eq_dec Fk1_eq_dec Att1_eq_dec M).
Definition goTr : list (Spec.base_schema.sch_term V Ty Sym Fk1 Att1 Obj) ->
    sum (list (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj)) (trans_error Fk1 Att1) :=
  fix trans_args l := match l with
    | [] => inl []
    | x :: l' => match TR x with
                 | tr_err e => inr e
                 | tr_ok r => match trans_args l' with
                              | inr e => inr e
                              | inl rs => inl (r :: rs) end end end.
Lemma TR_sym f args : TR (t_sym f args) =
  match goTr args with inr e => tr_err e | inl rs => tr_ok (t_sym f rs) end.
Proof. reflexivity. Qed.
Lemma goTr_cons x l : goTr (x :: l) =
  match TR x with
  | tr_err e => inr e
  | tr_ok r => match goTr l with inr e => inr e | inl rs => inl (r :: rs) end end.
Proof. reflexivity. Qed.
End TransArgs.

Lemma delta_inst_terms_proof : delta_inst_terms.
Proof.
  unfold delta_inst_terms.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M d fuel sc C J A out r en t v HS HA H Honly Hin.
  revert v.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun t => forall v, out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out t r = Some v ->
      exists t2,
        Spec.base_mapping_eqs.trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok t2
        /\ tables_eval Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A t2 (snd r)
           = Some (val_strip v)) _ _ _ _ _ _ _ t).
  - intros w v Hv. cbn in Hv. injection Hv as <-. exists (t_var w).
    split; reflexivity.
  - intros f args HF v Hv.
    rewrite (OE_sym En1_eq_dec Fk1_eq_dec Att1_eq_dec out r f args) in Hv.
    destruct (goO En1_eq_dec Fk1_eq_dec Att1_eq_dec out r args) as [vs|] eqn:Hg;
      [|discriminate Hv].
    injection Hv as <-.
    assert (G : exists rs, goTr V_eq_dec Fk1_eq_dec Att1_eq_dec M args = inl rs
      /\ goE Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A (snd r) rs = Some vs).
    { clear -HF Hg. revert vs Hg. induction HF as [|a0 args Ha0 HF IH]; intros vs Hg.
      - cbn in Hg. injection Hg as <-. exists []. split; reflexivity.
      - pose proof (eq_trans (eq_sym (goO_cons En1_eq_dec Fk1_eq_dec Att1_eq_dec out r a0 args)) Hg)
          as Hg2. clear Hg. rename Hg2 into Hg. cbn beta in Hg.
        destruct (out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out a0 r) as [[r0|w0]|] eqn:Ea;
          try discriminate Hg.
        destruct (goO En1_eq_dec Fk1_eq_dec Att1_eq_dec out r args) as [ws|] eqn:Eg;
          [|discriminate Hg].
        injection Hg as <-.
        destruct (Ha0 _ eq_refl) as [t0 [Et0 Ht0]]. destruct (IH _ eq_refl) as [rs [Ers Hrs]].
        exists (t0 :: rs). split.
        + refine (eq_trans (goTr_cons V_eq_dec Fk1_eq_dec Att1_eq_dec M a0 args) _).
          unfold Spec.base_mapping_eqs.trans_sch in Et0.
          rewrite Et0, Ers. reflexivity.
        + refine (eq_trans (goE_cons Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A (snd r) t0 rs) _).
          rewrite Ht0. cbn [val_strip]. rewrite Hrs. reflexivity. }
    destruct G as [rs [Ers Hrs]].
    exists (t_sym f rs). split.
    + unfold Spec.base_mapping_eqs.trans_sch. rewrite TR_sym, Ers. reflexivity.
    + rewrite TE_sym, Hrs. reflexivity.
  - intros a arg IH v Hv. cbn [out_eval] in Hv.
    destruct (out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out arg r) as [[r'|w]|] eqn:Ea;
      try discriminate Hv.
    destruct (key_lookup (delta_row_eq_dec En1_eq_dec) r' (dlo_atts out)) as [al|] eqn:Eal;
      [|discriminate Hv].
    destruct (key_lookup Att1_eq_dec a al) as [w|] eqn:Ew; [|discriminate Hv].
    cbn in Hv. injection Hv as <-.
    destruct (IH _ eq_refl) as [t2 [Et2 Ht2]]. cbn [val_strip] in Ht2.
    destruct (out_atts_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A out H r' al a w Eal Ew) as [en' [ty [Hr' Hat]]].
    destruct (delta_inst_atts_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M d fuel sc C J A out r' en' a ty HS HA H Hr' Hat)
      as (img & w' & al' & Ei & Ev & Eal' & Ew').
    rewrite Eal in Eal'. injection Eal' as <-. rewrite Ew in Ew'. injection Ew' as <-.
    exists (term_subst1 V_eq_dec (Spec.base_mapping.ai_var img) t2
              (sch_term_lift (Spec.base_mapping.ai_term img))).
    split.
    + unfold Spec.base_mapping_eqs.trans_sch in *. cbn [map_trans_term].
      rewrite Et2, Ei. reflexivity.
    + rewrite (tables_eval_subst V_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A
        _ t2 (snd r) (snd r') Ht2 _ (Honly a img Ei)).
      exact Ev.
  - intros k arg IH v Hv. cbn [out_eval] in Hv.
    destruct (out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out arg r) as [[r'|w]|] eqn:Ea;
      try discriminate Hv.
    destruct (key_lookup (delta_row_eq_dec En1_eq_dec) r' (dlo_fks out)) as [fl|] eqn:Efl;
      [|discriminate Hv].
    destruct (key_lookup Fk1_eq_dec k fl) as [z|] eqn:Ez; [|discriminate Hv].
    cbn in Hv. injection Hv as <-.
    destruct (IH _ eq_refl) as [t2 [Et2 Ht2]]. cbn [val_strip] in Ht2.
    destruct (out_fks_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A out H r' fl k z Efl Ez) as [en' [e2 [Hr' Hk]]].
    destruct (delta_inst_fks_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A out r' en' e2 k H Hr' Hk) as (q & p & y & fl' & Eq & Ep & Efl' & Ez').
    rewrite Efl in Efl'. injection Efl' as <-. rewrite Ez in Ez'. injection Ez' as ->.
    exists (apply_path p t2). split.
    + unfold Spec.base_mapping_eqs.trans_sch in *. cbn [map_trans_term].
      rewrite Et2, Eq. reflexivity.
    + exact (tables_eval_path Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A p t2 (snd r) (snd r') y
        Ht2 Ep).
  - intros g. destruct g.
  - intros s0. destruct s0.
  - intros o ty v Hv. cbn in Hv. injection Hv as <-. exists (t_obj o ty).
    split; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Finishing: no variables in the type algebra's equations.            *)
(* ------------------------------------------------------------------ *)

Fixpoint nvt {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t} : bool :=
  match t with
  | t_var _ => false
  | t_sym _ args => forallb nvt args
  | t_att _ arg => nvt arg
  | t_fk _ arg => nvt arg
  | t_gen _ | t_sk _ | t_obj _ _ => true
  end.

Lemma vars_in_nil_nvt {V Ty Sym Fk Att Gen Sk Obj X : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) (t : term V Ty Sym Fk Att Gen Sk Obj) :
  term_vars_in V_eq_dec ([] : list (V * X)) t = true -> nvt t = true.
Proof.
  revert t.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun t => term_vars_in V_eq_dec ([] : list (V * X)) t = true -> nvt t = true)
    _ _ _ _ _ _ _).
  - intros x H. discriminate H.
  - intros f args HF H. cbn [term_vars_in] in H. cbn [nvt].
    rewrite forallb_forall in H |- *. rewrite Forall_forall in HF.
    intros u Hu. exact (HF u Hu (H u Hu)).
  - intros a arg IH H. exact (IH H).
  - intros k arg IH H. exact (IH H).
  - intros g _. reflexivity.
  - intros s _. reflexivity.
  - intros o ty _. reflexivity.
Qed.

Lemma subst_nvt {V Ty Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) (v : V)
    (q : term V Ty Sym Fk Att Gen Sk Obj) (Hq : nvt q = true)
    (s : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) :
  only_var V_eq_dec v s = true ->
  nvt (Spec.base_talg.subst1 V_eq_dec v q (col_sch_lift s)) = true.
Proof.
  revert s.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun s => only_var V_eq_dec v s = true ->
       nvt (Spec.base_talg.subst1 V_eq_dec v q (col_sch_lift s)) = true)
    _ _ _ _ _ _ _).
  - intros w H. cbn [only_var] in H.
    destruct (V_eq_dec w v) as [->|N]; [|discriminate H].
    cbn [col_sch_lift Spec.base_talg.subst1].
    destruct (V_eq_dec v v) as [_|N]; [exact Hq|contradiction].
  - intros f args HF H. cbn [only_var] in H.
    cbn [col_sch_lift Spec.base_talg.subst1 nvt].
    rewrite forallb_forall in H |- *. rewrite Forall_forall in HF.
    intros u Hu. apply in_map_iff in Hu. destruct Hu as [u1 [<- Hu1]].
    apply in_map_iff in Hu1. destruct Hu1 as [u2 [<- Hu2]].
    exact (HF u2 Hu2 (H u2 Hu2)).
  - intros a arg IH H. exact (IH H).
  - intros k arg IH H. exact (IH H).
  - intros g. destruct g.
  - intros s0. destruct s0.
  - intros o ty _. reflexivity.
Qed.

Lemma gf_nvt {V Ty Sym Fk Att Gen Sk Obj : Type} (t : term V Ty Sym Fk Att Gen Sk Obj) :
  gf t -> nvt t = true.
Proof.
  induction t as [x|f args|a arg IH|k arg IH|g|s|o ty]; cbn; intro H;
    try contradiction; try reflexivity.
  exact (IH H).
Qed.

Section TransX.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj).
Local Abbreviation TM := (term V Ty Sym Fk Att Gen Sk Obj).
Local Abbreviation TTM := (talg_term V Ty Sym Sk Att Obj).
Local Abbreviation TX := (trans_x Fk_eq_dec Gen_eq_dec T).
Definition goX : list TM -> ta_run V Ty En Sym Fk Att Gen Sk Obj (list TTM) :=
  fix go ts := match ts with
    | [] => ta_ok []
    | u :: us => match TX u with
                 | ta_stop w => ta_stop w
                 | ta_ok u' => match go us with
                               | ta_stop w => ta_stop w
                               | ta_ok us' => ta_ok (u' :: us') end end end.
Lemma TX_sym f args : TX (t_sym f args) =
  match goX args with ta_stop w => ta_stop w | ta_ok args' => ta_ok (t_sym f args') end.
Proof. reflexivity. Qed.
Lemma goX_cons u us : goX (u :: us) =
  match TX u with
  | ta_stop w => ta_stop w
  | ta_ok u' => match goX us with ta_stop w => ta_stop w | ta_ok us' => ta_ok (u' :: us') end end.
Proof. reflexivity. Qed.

Lemma trans_x_nvt (t : TM) : forall w, TX t = ta_ok w -> nvt t = true -> nvt w = true.
Proof.
  revert t.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun t => forall w, TX t = ta_ok w -> nvt t = true -> nvt w = true)
    _ _ _ _ _ _ _).
  - intros x w _ H. discriminate H.
  - intros f args HF w Hw Hn.
    pose proof (eq_trans (eq_sym (TX_sym f args)) Hw) as Hw2. clear Hw.
    cbn [nvt] in Hn. rewrite forallb_forall in Hn.
    assert (G : forall ws, goX args = ta_ok ws -> forallb nvt ws = true).
    { clear Hw2. induction HF as [|a0 args Ha0 HF IH]; intros ws Hg.
      - cbn in Hg. injection Hg as <-. reflexivity.
      - pose proof (eq_trans (eq_sym (goX_cons a0 args)) Hg) as Hg2. clear Hg.
        destruct (TX a0) as [u'|w0] eqn:Ea; [|discriminate Hg2].
        destruct (goX args) as [us'|w0] eqn:Eg; [|discriminate Hg2].
        injection Hg2 as <-. cbn [forallb].
        rewrite (Ha0 _ eq_refl (Hn a0 (or_introl eq_refl))).
        apply IH; [intros u Hu; apply Hn; right; exact Hu|reflexivity]. }
    destruct (goX args) as [ws|w0] eqn:Eg; [|discriminate Hw2].
    injection Hw2 as <-. cbn [nvt]. exact (G ws eq_refl).
  - intros a arg _ w Hw _. cbn [trans_x] in Hw.
    destruct (talg_nf Fk_eq_dec Gen_eq_dec T arg) as [x|]; [|discriminate Hw].
    injection Hw as <-. reflexivity.
  - intros k arg _ w Hw _. discriminate Hw.
  - intros g w Hw _. discriminate Hw.
  - intros s w Hw _. cbn in Hw. injection Hw as <-. reflexivity.
  - intros o ty w Hw _. cbn in Hw. injection Hw as <-. reflexivity.
Qed.
End TransX.

Section TalgNV.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).
Context (sc : schema V Ty En Sym Fk Att Obj).
Context (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj)).
Context (fuel : nat).
Context (C : collage V Ty En Sym Fk Att Gen Sk Obj).
Context (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj).
Context (HS : saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T).

Definition NV (es : list (talg_term V Ty Sym Sk Att Obj * talg_term V Ty Sym Sk Att Obj)) : Prop :=
  forall l r, In (l, r) es -> nvt l = true /\ nvt r = true.

Lemma NV_app es1 es2 : NV es1 -> NV es2 -> NV (es1 ++ es2).
Proof.
  intros H1 H2 l r Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin];
    [exact (H1 l r Hin)|exact (H2 l r Hin)].
Qed.

Lemma trans_eq_NV l r k :
  trans_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec T l r = ta_ok k -> nvt l = true -> nvt r = true -> NV k.
Proof.
  unfold trans_eq. intros H Hl Hr.
  destruct (trans_x Fk_eq_dec Gen_eq_dec T l) as [l'|w] eqn:El; [|discriminate H].
  destruct (trans_x Fk_eq_dec Gen_eq_dec T r) as [r'|w] eqn:Er; [|discriminate H].
  pose proof (trans_x_nvt Fk_eq_dec Gen_eq_dec T l l' El Hl) as Hl'.
  pose proof (trans_x_nvt Fk_eq_dec Gen_eq_dec T r r' Er Hr) as Hr'.
  destruct (talg_term_eqb _ _ _ _ _ _ l' r'); injection H as <-;
    intros a b Hin; [contradiction|].
  destruct Hin as [E|[]]. injection E as <- <-. split; assumption.
Qed.

Lemma col_eqs_NV es :
  (forall ce, In ce es ->
     term_vars_in V_eq_dec (ceq_ctx ce) (ceq_lhs ce) = true
     /\ term_vars_in V_eq_dec (ceq_ctx ce) (ceq_rhs ce) = true) ->
  forall k, talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec T es = ta_ok k -> NV k.
Proof.
  induction es as [|e es IH]; intros HE k Hk; cbn [talg_col_eqs] in Hk.
  - injection Hk as <-. intros l r [].
  - assert (HE' : forall ce, In ce es ->
       term_vars_in V_eq_dec (ceq_ctx ce) (ceq_lhs ce) = true
       /\ term_vars_in V_eq_dec (ceq_ctx ce) (ceq_rhs ce) = true)
      by (intros ce Hce; apply HE; right; exact Hce).
    destruct (HE e (or_introl eq_refl)) as [El Er].
    destruct (ceq_ctx e) as [|c cs] eqn:Ectx; [|exact (IH HE' k Hk)].
    destruct (has_type_type _) as [[|]|]; [|exact (IH HE' k Hk)|discriminate Hk].
    destruct (trans_eq _ _ _ _ _ _ _ _ T _ _) as [k1|w] eqn:Et; [|discriminate Hk].
    destruct (talg_col_eqs _ _ _ _ _ _ _ _ T es) as [k2|w] eqn:Er2; [|discriminate Hk].
    injection Hk as <-. apply NV_app.
    + exact (trans_eq_NV _ _ k1 Et (vars_in_nil_nvt V_eq_dec _ El)
                                    (vars_in_nil_nvt V_eq_dec _ Er)).
    + exact (IH HE' k2 eq_refl).
Qed.
Lemma sat_repr_gf x q : sat_repr T x = Some q -> gf q.
Proof.
  destruct (saturate_inv En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C T HS)
    as (Z & qf & st & _ & _ & ET & (_ & HG & _) & _).
  unfold sat_repr. destruct (key_lookup Nat.eq_dec x (sat_rows T)) as [[e t]|] eqn:Ek;
    [|discriminate]. intro H. injection H as <-.
  apply (key_lookup_in _ _ _ _ _ _) in Ek. subst T. exact (HG x e t Ek).
Qed.

Lemma sch_eq_NV e :
  only_var V_eq_dec (sch_eq_var e) (sch_eq_lhs e) = true ->
  only_var V_eq_dec (sch_eq_var e) (sch_eq_rhs e) = true ->
  forall k, talg_sch_eq V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec T e = ta_ok k -> NV k.
Proof.
  intros Hl Hr. unfold talg_sch_eq.
  generalize (sat_en En_eq_dec T (sch_eq_en e)) as xs.
  induction xs as [|x xs IH]; intros k Hk; cbn in Hk.
  - injection Hk as <-. intros l r [].
  - destruct (sat_repr T x) as [q|] eqn:Eq; [|discriminate Hk].
    destruct (trans_eq _ _ _ _ _ _ _ _ T _ _) as [k1|w] eqn:Et; [|discriminate Hk].
    match type of Hk with
    | match ?g with _ => _ end = _ => destruct g as [k2|w] eqn:Eg; [|discriminate Hk]
    end.
    injection Hk as <-. apply NV_app.
    + pose proof (gf_nvt q (sat_repr_gf x q Eq)) as Hq.
      exact (trans_eq_NV _ _ k1 Et (subst_nvt V_eq_dec _ q Hq _ Hl) (subst_nvt V_eq_dec _ q Hq _ Hr)).
    + exact (IH k2 eq_refl).
Qed.

Lemma sch_eqs_NV es :
  (forall e, In e es ->
     only_var V_eq_dec (sch_eq_var e) (sch_eq_lhs e) = true
     /\ only_var V_eq_dec (sch_eq_var e) (sch_eq_rhs e) = true) ->
  forall k, talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec T es = ta_ok k -> NV k.
Proof.
  induction es as [|e es IH]; intros HE k Hk; cbn [talg_sch_eqs] in Hk.
  - injection Hk as <-. intros l r [].
  - assert (HE' : forall e, In e es ->
       only_var V_eq_dec (sch_eq_var e) (sch_eq_lhs e) = true
       /\ only_var V_eq_dec (sch_eq_var e) (sch_eq_rhs e) = true)
      by (intros ce Hce; apply HE; right; exact Hce).
    destruct (sch_side_is_entity (sch_eq_lhs e)); [exact (IH HE' k Hk)|].
    destruct (talg_sch_eq _ _ _ _ _ _ _ _ _ T e) as [k1|w] eqn:E1; [|discriminate Hk].
    destruct (talg_sch_eqs _ _ _ _ _ _ _ _ _ T es) as [k2|w] eqn:E2; [|discriminate Hk].
    injection Hk as <-. destruct (HE e (or_introl eq_refl)) as [Hl Hr]. apply NV_app.
    + exact (sch_eq_NV e Hl Hr k1 E1).
    + exact (IH HE' k2 eq_refl).
Qed.

Lemma talg_of_NV A :
  talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec sc C T = ta_ok A ->
  (forall ce, In ce (col_eqs C) ->
     term_vars_in V_eq_dec (ceq_ctx ce) (ceq_lhs ce) = true
     /\ term_vars_in V_eq_dec (ceq_ctx ce) (ceq_rhs ce) = true) ->
  (forall e, In e (sch_eqs sc) ->
     only_var V_eq_dec (sch_eq_var e) (sch_eq_lhs e) = true
     /\ only_var V_eq_dec (sch_eq_var e) (sch_eq_rhs e) = true) ->
  NV (talg_eqs A).
Proof.
  unfold talg_of. intros HA E1 E2.
  destruct (talg_col_eqs _ _ _ _ _ _ _ _ T _) as [k1|w] eqn:K1; [|discriminate HA].
  destruct (talg_sch_eqs _ _ _ _ _ _ _ _ _ T _) as [k2|w] eqn:K2; [|discriminate HA].
  injection HA as <-. cbn [talg_eqs]. apply NV_app.
  - exact (col_eqs_NV _ E1 k1 K1).
  - exact (sch_eqs_NV _ E2 k2 K2).
Qed.
End TalgNV.

Section Emb.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
Local Abbreviation DR X := (delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X).
Local Abbreviation TTM := (talg_term V Ty Sym Sk Att2 Obj).
Local Abbreviation TM1 := (term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj).
Local Abbreviation EMB := (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Definition goEm : list TTM -> DR (list TM1) :=
  fix go ts := match ts with
    | [] => dl_ok []
    | u :: us => dl_bind (EMB u) (fun u' => dl_bind (go us) (fun us' => dl_ok (u' :: us')))
    end.
Lemma EMB_sym f args : EMB (t_sym f args) = dl_bind (goEm args) (fun a => dl_ok (t_sym f a)).
Proof. reflexivity. Qed.
Lemma goEm_cons u us :
  goEm (u :: us) = dl_bind (EMB u) (fun u' => dl_bind (goEm us) (fun us' => dl_ok (u' :: us'))).
Proof. reflexivity. Qed.

Lemma embed_ok (w : TTM) : nvt w = true -> exists e, EMB w = dl_ok e.
Proof.
  revert w.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun w => nvt w = true -> exists e, EMB w = dl_ok e) _ _ _ _ _ _ _).
  - intros v H. discriminate H.
  - intros f args HF H. cbn [nvt] in H. rewrite forallb_forall in H.
    assert (K : exists es, goEm args = dl_ok es).
    { induction HF as [|u us Hu HF IH].
      - exists []. reflexivity.
      - destruct (Hu (H u (or_introl eq_refl))) as [e He].
        destruct IH as [es Hes]; [intros u0 Hu0; apply H; right; exact Hu0|].
        exists (e :: es). refine (eq_trans (goEm_cons u us) _).
        rewrite He. cbn. rewrite Hes. reflexivity. }
    destruct K as [es Hes]. exists (t_sym f es).
    refine (eq_trans (EMB_sym f args) _). rewrite Hes. reflexivity.
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s _. exists (t_sk s). reflexivity.
  - intros o ty _. exists (t_obj o ty). reflexivity.
Qed.
End Emb.

Lemma tables_delta_path {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (p : list Fk2) :
  forall x y, tables_path Fk2_eq_dec J p x = Some y ->
    delta_path V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2_eq_dec J p x = dl_ok y.
Proof.
  induction p as [|k p IH]; intros x y H; cbn in H |- *.
  - injection H as <-. reflexivity.
  - destruct (Spec.base_saturate.sat_fk Fk2_eq_dec J k x) as [z|]; [|discriminate].
    exact (IH _ _ H).
Qed.

Lemma fks_from_inv {V Ty En Sym Fk Att Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (sc : schema V Ty En Sym Fk Att Obj) e k e' :
  In (k, e') (fks_from En_eq_dec Fk_eq_dec sc e) ->
  In (k, (e, e')) (first_keys Fk_eq_dec (sch_fks sc)).
Proof.
  unfold fks_from. intro H. apply in_map_iff in H. destruct H as [[k0 [e0 e1]] [E H]].
  cbn in E. injection E as -> ->. apply filter_In in H. destruct H as [H Hf].
  cbn in Hf. destruct (En_eq_dec e0 e) as [->|N]; [exact H|discriminate Hf].
Qed.

Lemma atts_from_inv {V Ty En Sym Fk Att Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (sc : schema V Ty En Sym Fk Att Obj) e a ty :
  In (a, ty) (atts_from En_eq_dec Att_eq_dec sc e) ->
  In (a, (e, ty)) (first_keys Att_eq_dec (sch_atts sc)).
Proof.
  unfold atts_from. intro H. apply in_map_iff in H. destruct H as [[a0 [e0 t0]] [E H]].
  cbn in E. injection E as -> ->. apply filter_In in H. destruct H as [H Hf].
  cbn in Hf. destruct (En_eq_dec e0 e) as [->|N]; [exact H|discriminate Hf].
Qed.

Section Fin.
Context (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
  (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}).
Context (sc : schema V Ty En2 Sym Fk2 Att2 Obj).
Context (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)).
Context (fuel : nat).
Context (C : collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
Context (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
Context (A : talg V Ty Sym Sk Att2 Obj).
Context (HS : saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel sc C = run_ok J).
Context (HA : talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C J = ta_ok A).
Context (W2 : forall k e e',
  In (k, (e, e')) (first_keys Fk2_eq_dec (sch_fks sc)) -> In e' (sch_ens sc)).

Local Abbreviation DR X := (delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X).
Local Abbreviation STM := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
Local Abbreviation TTM := (talg_term V Ty Sym Sk Att2 Obj).
Local Abbreviation ATX := (delta_att_x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2_eq_dec J).
Local Abbreviation ATY := (delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                             Fk2_eq_dec Att2_eq_dec Sk_eq_dec A J).
Local Abbreviation RPT := (delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj J).
Local Abbreviation ES := (ent_sort En2_eq_dec Fk2_eq_dec Att2_eq_dec sc).

Lemma ATX_tot (s : STM) : forall f e x,
  In f (sch_ens sc) -> In x (sat_en En2_eq_dec J f) ->
  ES f s = Some (Some e) ->
  exists y, ATX s x = dl_ok y /\ In y (sat_en En2_eq_dec J e) /\ In e (sch_ens sc).
Proof.
  induction s as [v|g args|a arg IH|k arg IH|g|s0|o ty]; intros f e x Hf Hx Hs;
    cbn [ent_sort] in Hs.
  - injection Hs as <-. exists x. split; [reflexivity|split; assumption].
  - match type of Hs with
    | (if ?b then _ else _) = _ => destruct b; discriminate Hs
    end.
  - destruct (ent_sort _ _ _ sc f arg) as [[e1|]|]; try discriminate Hs.
    destruct (key_lookup _ a _) as [[e0 ty]|]; [|discriminate Hs].
    destruct (En2_eq_dec e0 e1); discriminate Hs.
  - destruct (ent_sort _ _ _ sc f arg) as [[e1|]|] eqn:Ea; try discriminate Hs.
    destruct (key_lookup Fk2_eq_dec k (sch_fks sc)) as [[e0 e2]|] eqn:Ek; [|discriminate Hs].
    destruct (En2_eq_dec e0 e1) as [<-|N]; [|discriminate Hs]. injection Hs as <-.
    destruct (IH f e0 x Hf Hx Ea) as [y [Hy [Hyin He0]]].
    destruct (sat_fk_step En2_eq_dec Fk2_eq_dec Gen_eq_dec sc d fuel C J HS y e0 k e2 Hyin Ek)
      as [z [Hz Hzin]].
    exists z. split; [|split; [exact Hzin|]].
    + cbn [delta_att_x]. rewrite Hy. cbn. rewrite Hz. reflexivity.
    + apply (W2 k e0 e2). apply key_first. exact Ek.
  - destruct g.
  - destruct s0.
  - discriminate Hs.
Qed.
Local Abbreviation GA := (goA V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                            Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A).
Local Abbreviation GR := (goR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj J).

Definition RPok (w : TTM) : Prop := exists t, RPT w = dl_ok t.

Lemma RPok_sym g ws : Forall RPok ws -> RPok (t_sym g ws).
Proof.
  intro HF.
  assert (K : exists ts, GR ws = dl_ok ts).
  { induction HF as [|w ws [t Ht] HF [ts Hts]].
    - exists []. reflexivity.
    - exists (t :: ts). refine (eq_trans (goR_cons _ _ _ _ _ _ _ _ _ _ _ _ J w ws) _).
      rewrite Ht. cbn. rewrite Hts. reflexivity. }
  destruct K as [ts Hts]. exists (t_sym g ts).
  refine (eq_trans (RPT_sym _ _ _ _ _ _ _ _ _ _ _ _ J g ws) _).
  rewrite Hts. reflexivity.
Qed.

Lemma ATY_tot (s : STM) : forall f x,
  In f (sch_ens sc) -> In x (sat_en En2_eq_dec J f) ->
  ES f s = Some None ->
  exists w, ATY s x = dl_ok w /\ nvt w = true /\ RPok w.
Proof.
  revert s.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun s => forall f x, In f (sch_ens sc) -> In x (sat_en En2_eq_dec J f) ->
       ES f s = Some None -> exists w, ATY s x = dl_ok w /\ nvt w = true /\ RPok w)
    _ _ _ _ _ _ _).
  - intros v f x _ _ Hs. discriminate Hs.
  - intros g args HF f x Hf Hx Hs. cbn [ent_sort] in Hs.
    match type of Hs with
    | (if forallb ?fb args then _ else _) = _ =>
        destruct (forallb fb args) eqn:Hfa; [|discriminate Hs]
    end.
    rewrite forallb_forall in Hfa.
    assert (K : exists ws, GA x args = dl_ok ws /\ forallb nvt ws = true /\ Forall RPok ws).
    { clear Hs. induction HF as [|u us Hu HF IH].
      - exists []. split; [reflexivity|split; [reflexivity|constructor]].
      - pose proof (Hfa u (or_introl eq_refl)) as Hsu.
        destruct (ent_sort _ _ _ sc f u) as [[e|]|] eqn:Eu; try discriminate Hsu.
        destruct (Hu f x Hf Hx Eu) as [w [Hw [Hnw Hrw]]].
        destruct IH as [ws [Hws [Hnws Hrws]]].
        { intros u0 Hu0. apply Hfa. right. exact Hu0. }
        exists (w :: ws). split; [|split].
        + refine (eq_trans (goA_cons _ _ _ _ _ _ _ _ _ _ _ _
            Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A x u us) _).
          rewrite Hw. cbn. rewrite Hws. reflexivity.
        + cbn [forallb]. rewrite Hnw, Hnws. reflexivity.
        + constructor; assumption. }
    destruct K as [ws [Hws [Hnws Hrws]]].
    exists (t_sym g ws). split; [|split].
    + refine (eq_trans (ATY_sym _ _ _ _ _ _ _ _ _ _ _ _
        Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A g args x) _).
      rewrite Hws. reflexivity.
    + exact Hnws.
    + exact (RPok_sym g ws Hrws).
  - intros a arg _ f x Hf Hx Hs. cbn [ent_sort] in Hs.
    destruct (ent_sort _ _ _ sc f arg) as [[e|]|] eqn:Ea; try discriminate Hs.
    destruct (key_lookup Att2_eq_dec a (sch_atts sc)) as [[e0 ty]|] eqn:Ek; [|discriminate Hs].
    destruct (En2_eq_dec e0 e) as [<-|N]; [|discriminate Hs].
    destruct (ATX_tot arg f e0 x Hf Hx Ea) as [y [Hy [Hyin He0]]].
    pose proof (talg_of_att_gens_proof V Ty En2 Sym Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec sc C J A e0 y a ty HA He0 Hyin (key_first _ _ _ _ _ _ Ek)) as Hg.
    assert (Hm : talg_gen_mem Att2_eq_dec Sk_eq_dec (inr (y, a)) (talg_sks A) = true)
      by (apply talg_gen_mem_iff; exists ty; exact Hg).
    exists (t_sk (inr (y, a))). split; [|split].
    + cbn [delta_att_y]. rewrite Hy. cbn. unfold talg_att_value. rewrite Hm. reflexivity.
    + reflexivity.
    + destruct (sat_en_repr En2_eq_dec Fk2_eq_dec Gen_eq_dec sc d fuel C J HS y e0 Hyin)
        as [r [Hr _]].
      exists (t_att a r). cbn. rewrite Hr. reflexivity.
  - intros k arg _ f x _ _ Hs. cbn [ent_sort] in Hs.
    destruct (ent_sort _ _ _ sc f arg) as [[e|]|]; try discriminate Hs.
    destruct (key_lookup _ k _) as [[e0 e1]|]; [|discriminate Hs].
    destruct (En2_eq_dec e0 e); discriminate Hs.
  - intros g. destruct g.
  - intros s0. destruct s0.
  - intros o ty f x _ _ _. exists (t_obj o ty). split; [reflexivity|split; [reflexivity|]].
    exists (t_obj o ty). reflexivity.
Qed.
Lemma HRT_fin : forall y a w, talg_att_value Att2_eq_dec Sk_eq_dec A y a = Some w ->
    exists r, sat_repr J y = Some r /\ talg_nf Fk2_eq_dec Gen_eq_dec J r = Some y.
Proof.
  intros y a w Hv. unfold talg_att_value in Hv.
  destruct (talg_gen_mem Att2_eq_dec Sk_eq_dec (inr (y, a)) (talg_sks A)) eqn:Em;
    [|discriminate Hv].
  apply talg_gen_mem_iff in Em. destruct Em as [ty0 Em].
  rewrite (talg_of_sks_eq _ _ _ _ _ _ _ _ _ _ _ _ _ HA) in Em.
  destruct (talg_gens_row _ _ _ _ _ _ _ _ _ Em) as [en2 Hy].
  exact (sat_en_repr En2_eq_dec Fk2_eq_dec Gen_eq_dec sc d fuel C J HS y en2 Hy).
Qed.

Context (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
Context (Hsc : Spec.base_mapping.map_dst M = sc).

Lemma finishes_core :
    (forall en,
       In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
       exists en2,
         Spec.base_mapping.map_en_img En1_eq_dec M en = Some en2
         /\ In en2 (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M))) ->
    (forall k e e',
       In (k, (e, e')) (Spec.base_saturate.first_keys Fk1_eq_dec
                          (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
       exists f f' q p,
         Spec.base_mapping.map_en_img En1_eq_dec M e = Some f
         /\ Spec.base_mapping.map_en_img En1_eq_dec M e' = Some f'
         /\ Spec.base_mapping.map_fk_img Fk1_eq_dec M k = Some (q, p)
         /\ path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) f p
            = Some f') ->
    (forall a e ty,
       In (a, (e, ty)) (Spec.base_saturate.first_keys Att1_eq_dec
                          (Spec.base_schema.sch_atts (Spec.base_mapping.map_src M))) ->
       exists f img,
         Spec.base_mapping.map_en_img En1_eq_dec M e = Some f
         /\ Spec.base_mapping.map_att_img Att1_eq_dec M a = Some img
         /\ ent_sort En2_eq_dec Fk2_eq_dec Att2_eq_dec
              (Spec.base_mapping.map_dst M) f (Spec.base_mapping.ai_term img)
            = Some None) ->
    NV (talg_eqs A) ->
    exists out,
      Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        M J A
      = Spec.delta_inst.dl_ok out.
Proof.
  rewrite Hsc. intros W1 HF A1 HNV.
  unfold delta_inst, delta_rows.
  match goal with |- context [dl_map ?f (sch_ens (map_src M))] =>
    destruct (dl_map_total f (sch_ens (map_src M))) as [lss Hlss] end.
  { intros en Hen. destruct (W1 en Hen) as [en2 [He _]]. cbn beta.
    unfold delta_en. rewrite He. cbn. eexists; reflexivity. }
  rewrite Hlss. cbn [dl_bind].
  pose proof (delta_rows_aux V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J _ lss Hlss) as Hrows.
  match goal with |- context [dl_map ?f (concat lss)] =>
    destruct (dl_map_total f (concat lss)) as [data Hdata] end.
  { intros [r en] Hp. cbn [fst snd].
    destruct (proj1 (Hrows r en) Hp) as [Hen [en2 [x [He [Hx ->]]]]].
    destruct (W1 en Hen) as [en2' [He' Hen2]]. rewrite He in He'.
    injection He' as <-.
    unfold delta_row_data.
    match goal with |- context [dl_map ?g (fks_from En1_eq_dec Fk1_eq_dec (map_src M) en)] =>
      destruct (dl_map_total g (fks_from En1_eq_dec Fk1_eq_dec (map_src M) en)) as [fks Hfks] end.
    { intros [k e'] Hk. cbn [fst].
      pose proof (fks_from_inv En1_eq_dec Fk1_eq_dec _ en k e' Hk) as Hk1.
      destruct (HF k en e' Hk1) as (f & f' & q & p & Hf & Hf' & Hq & Hpe).
      rewrite He in Hf. injection Hf as <-.
      destruct (tables_path_lands En2_eq_dec Fk2_eq_dec Gen_eq_dec sc d fuel C J HS
                  p en2 f' x Hx Hpe) as [y [Hy _]].
      unfold delta_fk. rewrite Hq. cbn [snd].
      rewrite (tables_delta_path Fk2_eq_dec J p x y Hy). cbn.
      rewrite (first_keys_key _ _ _ _ _ _ Hk1). eexists; reflexivity. }
    rewrite Hfks. cbn [dl_bind].
    match goal with |- context [dl_map ?g (atts_from En1_eq_dec Att1_eq_dec (map_src M) en)] =>
      destruct (dl_map_total g (atts_from En1_eq_dec Att1_eq_dec (map_src M) en)) as [atts Hatts] end.
    { intros [a ty] Ha. cbn [fst].
      pose proof (atts_from_inv En1_eq_dec Att1_eq_dec _ en a ty Ha) as Ha1.
      destruct (A1 a en ty Ha1) as (f & img & Hf & Himg & Hes).
      rewrite He in Hf. injection Hf as <-.
      destruct (ATY_tot (ai_term img) en2 x Hen2 Hx Hes) as [w [Hw [Hnw [t Ht]]]].
      destruct (ATY_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec J A HRT_fin x _ _ Hw) as [_ RT].
      pose proof (RT t Ht) as Hit.
      destruct (embed_ok (V:=V) (Ty:=Ty) (Sym:=Sym) (En1:=En1) (Fk1:=Fk1) (Att1:=Att1)
        (En2:=En2) (Fk2:=Fk2) (Gen:=Gen) w Hnw) as [e He2].
      unfold delta_att. rewrite Himg. cbn [dl_of_option dl_bind snd].
      rewrite Hw. cbn [dl_bind]. rewrite Ht. cbn [dl_bind]. rewrite Hit. cbn [dl_bind].
      rewrite He2. cbn [dl_bind]. eexists; reflexivity. }
    rewrite Hatts. cbn [dl_bind]. eexists; reflexivity. }
  rewrite Hdata. cbn [dl_bind].
  match goal with |- context [dl_map ?f (talg_eqs A)] =>
    destruct (dl_map_total f (talg_eqs A)) as [teqs Hteqs] end.
  { intros [l r] Hlr. cbn [fst snd]. destruct (HNV l r Hlr) as [Hl Hr].
    destruct (embed_ok (V:=V) (Ty:=Ty) (Sym:=Sym) (En1:=En1) (Fk1:=Fk1) (Att1:=Att1)
        (En2:=En2) (Fk2:=Fk2) (Gen:=Gen) l Hl) as [a Ha].
    destruct (embed_ok (V:=V) (Ty:=Ty) (Sym:=Sym) (En1:=En1) (Fk1:=Fk1) (Att1:=Att1)
        (En2:=En2) (Fk2:=Fk2) (Gen:=Gen) r Hr) as [b Hb].
    rewrite Ha. cbn [dl_bind]. rewrite Hb. cbn [dl_bind]. eexists; reflexivity. }
  rewrite Hteqs. cbn [dl_bind].
  match goal with |- context [dl_map ?f (talg_sks A)] =>
    destruct (dl_map_total f (talg_sks A)) as [skeqs Hsk] end.
  { intros [g ty] _. cbn. eexists; reflexivity. }
  rewrite Hsk. cbn [dl_bind]. eexists; reflexivity.
Qed.
End Fin.

Lemma delta_inst_finishes_proof : delta_inst_finishes.
Proof.
  unfold delta_inst_finishes.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M d fuel C J A HS HA W1 W2 HF A1 E1 E2.
  apply (finishes_core V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (Spec.base_mapping.map_dst M) d fuel C J A HS HA W2 M eq_refl W1 HF A1).
  exact (talg_of_NV V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec (Spec.base_mapping.map_dst M) d fuel C J HS A HA E1 E2).
Qed.

(* ------------------------------------------------------------------ *)
(* Equations of S hold in the result (delta_inst_sat_eqs).             *)
(* ------------------------------------------------------------------ *)

Lemma kl_nodup {K Z : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * Z)) k z :
  NoDup (map fst l) -> In (k, z) l -> key_lookup dec k l = Some z.
Proof.
  induction l as [|[k0 z0] l IH]; cbn; intros Hn Hin; [destruct Hin|].
  inversion Hn as [|? ? Hni Hn']; subst.
  destruct (dec k k0) as [->|N].
  - destruct Hin as [E|Hin]; [injection E as <-; reflexivity|].
    exfalso. apply Hni. apply in_map_iff. exists (k0, z). split; [reflexivity|exact Hin].
  - destruct Hin as [E|Hin]; [injection E as E1 E2; exfalso; exact (N (eq_sym E1))|].
    exact (IH Hn' Hin).
Qed.

(* The entity tag of a value of the result is the entity ent_sort gives. *)
Section OutSort.
Context (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
    (out : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj).
Context (H : delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A = dl_ok out).

Lemma row_fst r en : In (r, en) (dlo_rows out) -> fst r = en.
Proof.
  intro Hr. destruct (proj1 (delta_inst_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A out r en H) Hr)
    as [_ [en2 [x [_ [_ ->]]]]].
  reflexivity.
Qed.

Lemma out_sort r en (Hr : In (r, en) (dlo_rows out))
    (t : Spec.base_schema.sch_term V Ty Sym Fk1 Att1 Obj) :
  forall v, out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out t r = Some v ->
  ent_sort En1_eq_dec Fk1_eq_dec Att1_eq_dec (Spec.base_mapping.map_src M) en t =
  match v with inl r' => Some (Some (fst r')) | inr _ => Some None end.
Proof.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun t => forall v, out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out t r = Some v ->
      ent_sort En1_eq_dec Fk1_eq_dec Att1_eq_dec (Spec.base_mapping.map_src M) en t =
      match v with inl r' => Some (Some (fst r')) | inr _ => Some None end)
    _ _ _ _ _ _ _ t).
  - intros w v Hv. cbn in Hv. injection Hv as <-. cbn. rewrite (row_fst _ _ Hr). reflexivity.
  - intros f args HF v Hv.
    rewrite (OE_sym En1_eq_dec Fk1_eq_dec Att1_eq_dec out r f args) in Hv.
    destruct (goO En1_eq_dec Fk1_eq_dec Att1_eq_dec out r args) as [vs|] eqn:Hg;
      [|discriminate Hv].
    injection Hv as <-. cbn [ent_sort].
    match goal with |- (if forallb ?p args then _ else _) = _ =>
      assert (Hb : forallb p args = true); [|rewrite Hb; reflexivity] end.
    clear -HF Hg. revert vs Hg. induction HF as [|a0 args Ha0 HF IH]; intros vs Hg;
      [reflexivity|].
    pose proof (eq_trans (eq_sym (goO_cons En1_eq_dec Fk1_eq_dec Att1_eq_dec out r a0 args)) Hg)
      as Hg2. cbn beta in Hg2.
    destruct (out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out a0 r) as [[r0|w0]|] eqn:Ea;
      try discriminate Hg2.
    destruct (goO En1_eq_dec Fk1_eq_dec Att1_eq_dec out r args) as [ws|] eqn:Eg;
      [|discriminate Hg2].
    cbn [forallb]. rewrite (Ha0 _ eq_refl). exact (IH _ eq_refl).
  - intros a arg IH v Hv. cbn [out_eval] in Hv.
    destruct (out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out arg r) as [[r'|w]|] eqn:Ea;
      try discriminate Hv.
    destruct (key_lookup (delta_row_eq_dec En1_eq_dec) r' (dlo_atts out)) as [al|] eqn:Eal;
      [|discriminate Hv].
    destruct (key_lookup Att1_eq_dec a al) as [w|] eqn:Ew; [|discriminate Hv].
    cbn in Hv. injection Hv as <-.
    destruct (out_atts_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A out H r' al a w Eal Ew) as [en' [ty [Hr' Hat]]].
    pose proof (first_keys_key _ _ Att1_eq_dec _ _ _
      (atts_from_inv En1_eq_dec Att1_eq_dec _ en' a ty Hat)) as Ek.
    pose proof (IH _ eq_refl) as IH'. cbn in IH'.
    cbn [ent_sort]. rewrite IH', (row_fst _ _ Hr'), Ek.
    destruct (En1_eq_dec en' en') as [_|N]; [reflexivity|exfalso; exact (N eq_refl)].
  - intros k arg IH v Hv. cbn [out_eval] in Hv.
    destruct (out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out arg r) as [[r'|w]|] eqn:Ea;
      try discriminate Hv.
    destruct (key_lookup (delta_row_eq_dec En1_eq_dec) r' (dlo_fks out)) as [fl|] eqn:Efl;
      [|discriminate Hv].
    destruct (key_lookup Fk1_eq_dec k fl) as [z|] eqn:Ez; [|discriminate Hv].
    cbn in Hv. injection Hv as <-.
    destruct (out_fks_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A out H r' fl k z Efl Ez) as [en' [e2 [Hr' Hk]]].
    destruct (delta_inst_fks_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A out r' en' e2 k H Hr' Hk) as (q & p & y & fl' & Eq & Ep & Efl' & Ez').
    rewrite Efl in Efl'. injection Efl' as <-. rewrite Ez in Ez'. injection Ez' as ->.
    pose proof (first_keys_key _ _ Fk1_eq_dec _ _ _
      (fks_from_inv En1_eq_dec Fk1_eq_dec _ en' k e2 Hk)) as Ek.
    pose proof (IH _ eq_refl) as IH'. cbn in IH'.
    cbn [ent_sort]. rewrite IH', (row_fst _ _ Hr'), Ek.
    destruct (En1_eq_dec en' en') as [_|N]; [reflexivity|exfalso; exact (N eq_refl)].
  - intros g. destruct g.
  - intros s0. destruct s0.
  - intros o ty v Hv. cbn in Hv. injection Hv as <-. reflexivity.
Qed.
End OutSort.

From CqlCoq Require Import Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_instance
  Spec.base_mapping_eqs.
From CqlCoq Require Proofs.delta_inst_provable Proofs.base_decide_sound.

(* Sorts in a knowledge-base symbol table. *)
Section SortHelp.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y}).
Local Abbreviation TM := (term V Ty Sym Fk Att Gen Sk Obj).
Local Abbreviation KS := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
Local Abbreviation AOK := (Proofs.delta_inst_provable.aok V Ty En Sym Fk Att Gen Sk Obj
                             Vd Tyd Symd Fkd Attd Gend Skd Objd End).
Local Abbreviation KSYM := (Proofs.delta_inst_provable.ksort_sym V Ty En Sym Fk Att Gen Sk Obj
                             Vd Tyd Symd Fkd Attd Gend Skd Objd End).

Lemma ks_fk_cong syms c k (u u' : TM) :
  KS syms c u = KS syms c u' -> KS syms c (t_fk k u) = KS syms c (t_fk k u').
Proof. intro E. cbn [kb_sort]. rewrite E. reflexivity. Qed.

Lemma ks_att_cong syms c a (u u' : TM) :
  KS syms c u = KS syms c u' -> KS syms c (t_att a u) = KS syms c (t_att a u').
Proof. intro E. cbn [kb_sort]. rewrite E. reflexivity. Qed.

Lemma ks_fk_inv syms c k (u : TM) s :
  KS syms c (t_fk k u) = Some s ->
  (exists s0, KS syms c u = Some s0) /\
  exists ss, sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd
               (h_fk Ty Sym Fk Att Gen Sk Obj k) syms = Some (ss, s).
Proof.
  cbn [kb_sort]. intro H.
  destruct (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd
               (h_fk Ty Sym Fk Att Gen Sk Obj k) syms) as [[ss r]|] eqn:Hl; [|discriminate H].
  destruct ss as [|s1 [|]]; try discriminate H.
  destruct (KS syms c u) as [s0|]; [|discriminate H].
  destruct (srt_eqb Tyd End s1 s0); [|discriminate H]. injection H as <-.
  split; [exists s0; reflexivity|exists [s1]; reflexivity].
Qed.

Lemma ks_att_arg syms c a (u : TM) s :
  KS syms c (t_att a u) = Some s -> exists s0, KS syms c u = Some s0.
Proof.
  cbn [kb_sort]. intro H.
  destruct (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd
               (h_att Ty Sym Fk Att Gen Sk Obj a) syms) as [[ss r]|] eqn:Hl; [|discriminate H].
  destruct ss as [|s1 [|]]; try discriminate H.
  destruct (KS syms c u) as [s0|]; [|discriminate H].
  exists s0. reflexivity.
Qed.

Lemma aok_cong syms c (ts us : list TM) :
  Forall2 (fun a b => KS syms c a = KS syms c b) ts us ->
  forall ss, AOK syms c ts ss = AOK syms c us ss.
Proof.
  intro HF. induction HF as [|a b ts us Hab HF IH]; intros [|s0 ss];
    cbn [Proofs.delta_inst_provable.aok]; try reflexivity.
  rewrite Hab, IH. reflexivity.
Qed.

Lemma ks_sym_cong syms c f (ts us : list TM) :
  Forall2 (fun a b => KS syms c a = KS syms c b) ts us ->
  KS syms c (t_sym f ts) = KS syms c (t_sym f us).
Proof.
  intro HF. rewrite (KSYM syms c f ts), (KSYM syms c f us).
  destruct (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd
               (h_sym Ty Sym Fk Att Gen Sk Obj f) syms) as [[ss r]|]; [|reflexivity].
  rewrite (aok_cong _ _ _ _ HF ss). reflexivity.
Qed.

Lemma ks_sym_args syms c f (args : list TM) s :
  KS syms c (t_sym f args) = Some s ->
  forall a, In a args -> exists s', KS syms c a = Some s'.
Proof.
  rewrite (KSYM syms c f args).
  destruct (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd
               (h_sym Ty Sym Fk Att Gen Sk Obj f) syms) as [[ss r]|]; [|discriminate].
  destruct (AOK syms c args ss) eqn:Ha; [|discriminate]. intros _.
  revert ss Ha. induction args as [|u us IH]; intros [|s0 ss] Ha a Hin.
  - destruct Hin.
  - destruct Hin.
  - cbn [Proofs.delta_inst_provable.aok] in Ha. discriminate Ha.
  - cbn [Proofs.delta_inst_provable.aok] in Ha.
    destruct (KS syms c u) as [s'|] eqn:Eu; [|discriminate Ha].
    destruct Hin as [<-|Hin]; [exists s'; exact Eu|].
    apply andb_prop in Ha. exact (IH _ (proj2 Ha) a Hin).
Qed.

Lemma col_fk_res (C : collage V Ty En Sym Fk Att Gen Sk Obj) k ss r :
  sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd
    (h_fk Ty Sym Fk Att Gen Sk Obj k) (kb_syms (col_to_kb C)) = Some (ss, r) ->
  exists e, r = inr e.
Proof.
  intro Hl. destruct (Proofs.delta_inst_provable.lk_some_in _ _ _ Hl) as [h' [Hin Hh]].
  unfold col_to_kb, kb_syms_of in Hin. cbn [kb_syms] in Hin.
  unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
    kb_gen_entries, kb_sk_entries in Hin.
  repeat rewrite in_app_iff in Hin.
  destruct Hin as [H1|[H1|[H1|[H1|[H1|H1]]]]]; apply in_map_iff in H1;
    destruct H1 as [p [Ep _]]; injection Ep as Eh Ess Er; subst h';
    try (cbn in Hh; discriminate Hh).
  exists (snd (snd p)). exact (eq_sym Er).
Qed.
End SortHelp.

(* A term over T evaluated in the tables at row x0 agrees, provably in I,
   with the term itself with every variable read as x0's representative. *)
Section EVal.
Context (En1 Fk1 Att1 : Type) {V Ty Sym En Fk Att Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y}).
Context (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj).
Context (J : sat_tables V Ty En Sym Fk Att Gen Sk Obj).
Context (A : talg V Ty Sym Sk Att Obj).
Context (HP : sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End I J).
Context (x0 : nat) (f0 : En) (rep0 : term V Ty Sym Fk Att Gen Sk Obj).
Context (Hx0 : In (x0, (f0, rep0)) (sat_rows J)).

Local Abbreviation TH := (col_theory (inst_collage I)).
Local Abbreviation PP := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End TH []).
Local Abbreviation SO := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End TH []).
Local Abbreviation SL t := (tm_subst (fun _ : V => rep0) (col_sch_lift (Gen := Gen) (Sk := Sk) t)).
Local Abbreviation TE := (tables_eval Fkd Attd Skd J A).
Local Abbreviation RPT := (delta_reprT V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj J).

Lemma WS_ev t u : PP t u -> exists s, SO t = Some s /\ SO u = Some s.
Proof.
  intro Hp. exact (proj2 (Proofs.base_decide_sound.provable_well_sorted_proof
    _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd End _ _ _ _ Hp)).
Qed.

Lemma decl0 : ctx_declared TH [].
Proof. intros ? ? []. Qed.

Lemma SL_sym f (args : list (Spec.base_schema.sch_term V Ty Sym Fk Att Obj)) :
  SL (t_sym f args) = t_sym f (map (fun a => SL a) args).
Proof.
  cbn [col_sch_lift].
  rewrite (Proofs.delta_inst_provable.tm_subst_sym_gen V Ty Sym Fk Att Gen Sk Obj), map_map.
  reflexivity.
Qed.

Lemma att_value_inv y a u :
  talg_att_value Attd Skd A y a = Some u -> u = t_sk (inr (y, a)).
Proof.
  unfold talg_att_value.
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b end;
    intro H; [injection H as <-; reflexivity|discriminate H].
Qed.

Definition EVP (t : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) : Prop :=
  forall s v, SO (SL t) = Some s -> TE t x0 = Some v ->
  match v with
  | inl y => exists e' ry, In (y, (e', ry)) (sat_rows J) /\ PP (SL t) ry
  | inr u => exists tu, RPT u = dl_ok tu /\ PP tu (SL t)
  end.

Lemma EV (t : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) : EVP t.
Proof.
  pose proof HP as HP'. destruct HP' as (HP1 & HP2 & HP3 & HP4 & HP5 & HP6).
  refine (term_induction_proof _ _ _ _ _ _ _ _ EVP _ _ _ _ _ _ _ t); unfold EVP.
  - intros w s v Hs Hv. cbn in Hv. injection Hv as <-. cbv beta iota.
    exists f0, rep0. split; [exact Hx0|]. cbn [col_sch_lift tm_subst].
    eapply pv_refl; [exact decl0|exact (HP2 _ _ _ Hx0)].
  - intros f args HF s v Hs Hv.
    rewrite TE_sym in Hv.
    destruct (goE Fkd Attd Skd J A x0 args) as [vs|] eqn:Hg; [|discriminate Hv].
    injection Hv as <-. cbv beta iota.
    rewrite SL_sym in Hs |- *.
    assert (Ha : forall a, In a args -> exists s', SO (SL a) = Some s').
    { intros a Hin. eapply ks_sym_args; [exact Hs|].
      apply (in_map (fun a => SL a)). exact Hin. }
    assert (G : exists tus,
      goR V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj J vs = dl_ok tus
      /\ provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End TH [] tus
           (map (fun a => SL a) args)
      /\ Forall2 (fun a b => SO a = SO b) tus (map (fun a => SL a) args)).
    { clear Hs. revert vs Hg Ha. induction HF as [|a0 args Ha0 HF IH]; intros vs Hg Ha.
      - cbn in Hg. injection Hg as <-. exists []. split; [reflexivity|].
        split; [apply pa_nil|constructor].
      - pose proof (eq_trans (eq_sym (goE_cons Fkd Attd Skd J A x0 a0 args)) Hg) as Hg2.
        clear Hg. rename Hg2 into Hg. cbn beta in Hg.
        destruct (TE a0 x0) as [[y|w]|] eqn:Ea; try discriminate Hg.
        destruct (goE Fkd Attd Skd J A x0 args) as [ws|] eqn:Eg; [|discriminate Hg].
        injection Hg as <-.
        destruct (Ha a0 (or_introl eq_refl)) as [s0 Hs0].
        destruct (Ha0 s0 (inr w) Hs0 eq_refl) as [tw [Etw Ptw]].
        destruct (IH ws eq_refl (fun a Hin => Ha a (or_intror Hin))) as [tus [Etus [Ptus Ftus]]].
        exists (tw :: tus). split; [|split].
        + rewrite goR_cons, Etw. cbn [dl_bind]. rewrite Etus. reflexivity.
        + cbn [map]. apply pa_cons; assumption.
        + cbn [map]. constructor; [|exact Ftus].
          destruct (WS_ev _ _ Ptw) as [s1 [E1 E2]]. exact (eq_trans E1 (eq_sym E2)). }
    destruct G as [tus [Etus [Ptus Ftus]]].
    exists (t_sym f tus). split.
    + rewrite RPT_sym, Etus. reflexivity.
    + eapply pv_sym; [exact decl0|exact Ptus| |exact Hs].
      rewrite <- Hs. apply ks_sym_cong. exact Ftus.
  - intros a arg IH s v Hs Hv. cbn [tables_eval] in Hv.
    destruct (TE arg x0) as [[y|w]|] eqn:Ea; try discriminate Hv.
    destruct (talg_att_value Attd Skd A y a) as [u|] eqn:Eu; [|discriminate Hv].
    cbn in Hv. injection Hv as <-. cbv beta iota.
    rewrite (att_value_inv _ _ _ Eu).
    cbn [col_sch_lift tm_subst] in Hs |- *.
    destruct (ks_att_arg Vd Tyd Symd Fkd Attd Gend Skd Objd End _ _ _ _ _ Hs) as [s0 Hs0].
    destruct (IH s0 (inl y) Hs0 eq_refl) as [e' [ry [Hrow Hpp]]].
    assert (Hr : sat_repr J y = Some ry).
    { unfold sat_repr. rewrite (kl_nodup Nat.eq_dec _ _ _ HP1 Hrow). reflexivity. }
    exists (t_att a ry). split.
    + cbn [delta_reprT]. rewrite Hr. reflexivity.
    + eapply pv_att; [apply pv_symm; exact Hpp| |exact Hs].
      rewrite <- Hs. apply ks_att_cong.
      destruct (WS_ev _ _ Hpp) as [s1 [E1 E2]]. exact (eq_trans E2 (eq_sym E1)).
  - intros k arg IH s v Hs Hv. cbn [tables_eval] in Hv.
    destruct (TE arg x0) as [[y|w]|] eqn:Ea; try discriminate Hv.
    destruct (sat_fk Fkd J k y) as [y'|] eqn:Ey; [|discriminate Hv].
    cbn in Hv. injection Hv as <-. cbv beta iota.
    cbn [col_sch_lift tm_subst] in Hs |- *.
    destruct (ks_fk_inv Vd Tyd Symd Fkd Attd Gend Skd Objd End _ _ _ _ _ Hs)
      as [[s0 Hs0] [ss Hl]].
    destruct (col_fk_res Tyd Symd Fkd Attd Gend Skd Objd (inst_collage I) _ _ _ Hl)
      as [e2 ->].
    destruct (IH s0 (inl y) Hs0 eq_refl) as [e' [ry [Hrow Hpp]]].
    assert (Hst : SO (t_fk k ry) = Some (inr e2)).
    { rewrite <- Hs. apply ks_fk_cong.
      destruct (WS_ev _ _ Hpp) as [s1 [E1 E2]]. exact (eq_trans E2 (eq_sym E1)). }
    destruct (HP5 y e' e2 ry k Hrow Hst) as [y2 [r2 [Ey2 [Hrow2 Hpp2]]]].
    rewrite Ey in Ey2. injection Ey2 as Ey3. subst y2.
    exists e2, r2. split; [exact Hrow2|].
    eapply pv_trans; [|exact Hpp2].
    eapply pv_fk; [exact Hpp|exact Hs|exact Hst].
  - intros g. destruct g.
  - intros s0. destruct s0.
  - intros o ty s v Hs Hv. cbn in Hv. injection Hv as <-. cbv beta iota.
    exists (t_obj o ty). split; [reflexivity|].
    cbn [col_sch_lift tm_subst] in Hs |- *. eapply pv_refl; [exact decl0|exact Hs].
Qed.
End EVal.

Lemma delta_inst_sat_eqs_proof : delta_inst_sat_eqs.
Proof.
  unfold delta_inst_sat_eqs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M d fuel I Z q J A out e r vl vr
    Hsch HZ Hq HQ HS HA H Honly Hresp Hin Hes Hr Hvl Hvr.
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof
    V Ty En2 Sym Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    En2_eq_dec d fuel I Z q J HZ Hq HQ HS) as HP.
  pose proof HP as HP'. destruct HP' as (HP1 & HP2 & HP3 & HP4 & HP5 & HP6).
  (* tags *)
  pose proof (out_sort V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out H r _ Hr _ vl Hvl) as Ol.
  pose proof (out_sort V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out H r _ Hr _ vr Hvr) as Or.
  rewrite Ol, Or in Hes. clear Ol Or.
  (* the row *)
  destruct (proj1 (delta_inst_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A out r
    (Spec.base_schema.sch_eq_en e) H) Hr) as [_ [f [x0 [Ef [Hx0 ->]]]]].
  destruct (Hresp e Hin) as [en2 [l2 [r2 [Een2 [El2 [Er2 Hpr]]]]]].
  rewrite Ef in Een2. injection Een2 as Een2. subst en2.
  assert (HS' : saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel (inst_sch I) (inst_collage I)
                = run_ok J) by exact HS.
  assert (Hrow0 : exists rep0, In (x0, (f, rep0)) (sat_rows J))
    by (eapply sat_en_row; eassumption).
  destruct Hrow0 as [rep0 Hrow0].
  (* the two sides, evaluated in the tables *)
  destruct (delta_inst_terms_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M d fuel (inst_sch I) (inst_collage I) J A out _ _ _ vl HS' HA H Honly Hr Hvl)
    as [tl2 [Etl Htl]].
  rewrite El2 in Etl. injection Etl as Etl. subst tl2.
  destruct (delta_inst_terms_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M d fuel (inst_sch I) (inst_collage I) J A out _ _ _ vr HS' HA H Honly Hr Hvr)
    as [tr2 [Etr Htr]].
  rewrite Er2 in Etr. injection Etr as Etr. subst tr2.
  cbn [snd] in Htl, Htr.
  (* the translated equation, read at the row's representative *)
  assert (Hmor : ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (col_theory (inst_collage I)) [] (eq_ctx2 e f) (fun _ : V => rep0)).
  { intros x s Hx. cbn in Hx.
    destruct (V_eq_dec x (Spec.base_schema.sch_eq_var e)) as [_|N]; [|discriminate Hx].
    injection Hx as <-. exact (HP2 _ _ _ Hrow0). }
  pose proof (Proofs.delta_inst_provable.delta_inst_provable_proof
    V Ty En2 Sym Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    En2_eq_dec (Spec.base_mapping.map_dst M) I (eq_ctx2 e f) l2 r2 (fun _ : V => rep0)
    Hsch Hpr Hmor) as Hb.
  unfold pres_provable in Hb |- *. unfold pres_provable in HP4.
  destruct (proj2 (Proofs.base_decide_sound.provable_well_sorted_proof
    _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En2_eq_dec _ _ _ _ Hb)) as [s [Hsl Hsr]].
  pose proof (EV En1 Fk1 Att1 V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec I J A HP x0 f rep0 Hrow0 l2 s _ Hsl Htl) as Vl.
  pose proof (EV En1 Fk1 Att1 V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec I J A HP x0 f rep0 Hrow0 r2 s _ Hsr Htr) as Vr.
  destruct vl as [rl|ul], vr as [rr|ur]; cbn [val_strip] in Vl, Vr;
    cbv beta iota in Hes |- *; try discriminate Hes.
  - injection Hes as Ef'.
    destruct Vl as [e1 [ryl [Hrl Pl]]]. destruct Vr as [e1' [ryr [Hrr Pr]]].
    assert (Hx : snd rl = snd rr).
    { apply (HP4 _ _ _ _ _ _ Hrl Hrr).
      eapply pv_trans; [apply pv_symm; exact Pl|]. eapply pv_trans; [exact Hb|exact Pr]. }
    destruct rl as [a1 b1], rr as [a2 b2]. cbn in Ef', Hx. subst. reflexivity.
  - destruct Vl as [tl [Etl Pl]]. destruct Vr as [tr [Etr Pr]].
    exists tl, tr. split; [exact Etl|split; [exact Etr|]].
    eapply pv_trans; [exact Pl|]. eapply pv_trans; [exact Hb|apply pv_symm; exact Pr].
Qed.
