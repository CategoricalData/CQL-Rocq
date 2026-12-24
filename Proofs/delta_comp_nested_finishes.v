(* Proofs for piece delta-comp-nested-finishes. Statement: Spec/delta_comp_nested_finishes.v.
   Proved; no assumptions, closed under the global context. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_map_comp Spec.base_mapping_check
  Spec.delta_inst Spec.delta_inst_valid Spec.delta_id_comp
  Spec.delta_comp_nested_finishes
  Proofs.base_saturate Proofs.base_saturate_correct Proofs.base_talg
  Proofs.base_term Proofs.base_saturate_roundtrip
  Proofs.delta_inst_valid Proofs.delta_id_comp.
From CqlCoq Require Proofs.base_term_type Spec.base_transform_shape Spec.base_schema_check.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Lookups.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma dcn_kl_maps_to {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  maps_to l k v -> key_lookup dec k l = Some v.
Proof.
  intro H. rewrite <- dic_assoc_key. exact (Proofs.base_term_type.maps_to_lookup dec l k v H).
Qed.

Lemma dcn_maps_to_in {K X : Type} (l : list (K * X)) k v :
  maps_to l k v -> In (k, v) l.
Proof.
  intros (l1 & l2 & -> & _). apply in_or_app. right. left. reflexivity.
Qed.

Lemma dcn_maps_to_nil {K X : Type} (k : K) (v : X) : ~ maps_to [] k v.
Proof. intros (l1 & l2 & E & _). destruct l1; discriminate E. Qed.

Lemma dcn_maps_to_one {K X : Type} (a k : K) (b v : X) :
  maps_to [(a, b)] k v -> k = a /\ v = b.
Proof.
  intros (l1 & l2 & E & _). destruct l1 as [|p l1].
  - injection E as -> -> _. split; reflexivity.
  - injection E as _ E. destruct l1; discriminate E.
Qed.

Lemma dcn_assoc_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  assoc_lookup dec k l = Some v -> In (k, v) l.
Proof. rewrite dic_assoc_key. apply key_lookup_In. Qed.

Lemma dcn_has_key_assoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k :
  has_key l k -> exists v, assoc_lookup dec k l = Some v.
Proof.
  intros [v Hv]. rewrite dic_assoc_key. apply dic_key_in.
  apply in_map_iff. exists (k, v). split; [reflexivity|exact Hv].
Qed.

(* ------------------------------------------------------------------ *)
(* Sorts of schema terms.                                              *)
(* ------------------------------------------------------------------ *)

Section Sorts.
Context {V Ty En Sym Fk Att Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y}).
Local Abbreviation STM := (sch_term V Ty Sym Fk Att Obj).
Local Abbreviation ES := (ent_sort En_eq_dec Fk_eq_dec Att_eq_dec).
Local Abbreviation PE := (path_end En_eq_dec Fk_eq_dec).

Lemma dcn_path_end_dic (S : schema V Ty En Sym Fk Att Obj) p : forall e,
  PE S e p = dic_path_end En_eq_dec Fk_eq_dec (sch_fks S) e p.
Proof.
  induction p as [|k p IH]; intro e; cbn; [reflexivity|].
  destruct (key_lookup Fk_eq_dec k (sch_fks S)) as [[e0 e1]|]; [|reflexivity].
  destruct (En_eq_dec e0 e); [apply IH|reflexivity].
Qed.

Lemma dcn_dic_path_end_ext (l1 l2 : list (Fk * (En * En))) :
  (forall k, key_lookup Fk_eq_dec k l1 = key_lookup Fk_eq_dec k l2) ->
  forall p e, dic_path_end En_eq_dec Fk_eq_dec l1 e p
              = dic_path_end En_eq_dec Fk_eq_dec l2 e p.
Proof.
  intros H p. induction p as [|k p IH]; intro e; cbn; [reflexivity|].
  rewrite H. destruct (key_lookup Fk_eq_dec k l2) as [[e0 e1]|]; [|reflexivity].
  destruct (En_eq_dec e0 e); [apply IH|reflexivity].
Qed.

Lemma dcn_ent_sort_ext (S1 S2 : schema V Ty En Sym Fk Att Obj) :
  (forall k, key_lookup Fk_eq_dec k (sch_fks S1) = key_lookup Fk_eq_dec k (sch_fks S2)) ->
  (forall a, key_lookup Att_eq_dec a (sch_atts S1) = key_lookup Att_eq_dec a (sch_atts S2)) ->
  forall f (t : STM), ES S1 f t = ES S2 f t.
Proof.
  intros HK HA f t. revert t.
  refine (term_induction_proof _ _ _ _ _ _ _ _ (fun t => ES S1 f t = ES S2 f t)
    _ _ _ _ _ _ _).
  - intros x. reflexivity.
  - intros g args HF. cbn [ent_sort].
    assert (E : forallb (fun u => match ES S1 f u with Some None => true | _ => false end) args
              = forallb (fun u => match ES S2 f u with Some None => true | _ => false end) args).
    { induction HF as [|u us Hu HF IH]; cbn [forallb]; [reflexivity|].
      rewrite Hu, IH. reflexivity. }
    rewrite E. reflexivity.
  - intros a arg IH. cbn [ent_sort]. rewrite IH, HA. reflexivity.
  - intros k arg IH. cbn [ent_sort]. rewrite IH, HK. reflexivity.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty. reflexivity.
Qed.

Lemma dcn_es_path_none (S : schema V Ty En Sym Fk Att Obj) f p : forall (t : STM),
  (forall e, ES S f t <> Some (Some e)) ->
  forall e, ES S f (fk_path_term p t) <> Some (Some e).
Proof.
  induction p as [|k p IH]; intros t H; cbn [fk_path_term]; [exact H|].
  apply IH. intros e E. cbn [ent_sort] in E.
  destruct (ES S f t) as [[e1|]|] eqn:Et; try discriminate E.
  exact (H e1 eq_refl).
Qed.

Lemma dcn_es_path (S : schema V Ty En Sym Fk Att Obj) f p : forall (t : STM) e e',
  ES S f t = Some (Some e) ->
  ES S f (fk_path_term p t) = Some (Some e') ->
  PE S e p = Some e'.
Proof.
  induction p as [|k p IH]; intros t e e' Ht Hp; cbn [fk_path_term path_end] in Hp |- *.
  - rewrite Ht in Hp. injection Hp as ->. reflexivity.
  - destruct (key_lookup Fk_eq_dec k (sch_fks S)) as [[e0 e1]|] eqn:Ek.
    + destruct (En_eq_dec e0 e) as [<-|N].
      * apply (IH (t_fk k t) e1 e'); [|exact Hp].
        cbn [ent_sort]. rewrite Ht, Ek. destruct (En_eq_dec e0 e0) as [_|N]; [reflexivity|].
        exfalso. apply N. reflexivity.
      * exfalso. refine (dcn_es_path_none S f p (t_fk k t) _ e' Hp).
        intros e2 E. cbn [ent_sort] in E. rewrite Ht, Ek in E.
        destruct (En_eq_dec e0 e); [contradiction|discriminate E].
    + exfalso. refine (dcn_es_path_none S f p (t_fk k t) _ e' Hp).
      intros e2 E. cbn [ent_sort] in E. rewrite Ht, Ek in E. discriminate E.
Qed.

Definition dcn_srt_ent (s : sort Ty En) : option En :=
  match s with s_en e => Some e | s_ty _ => None end.

Context {Cls : Type} (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict).

Lemma dcn_hs_ent_sort (S : schema V Ty En Sym Fk Att Obj) (v : V) (f : En) (t : STM) :
  forall s, has_sort obj_test (Spec.base_schema_check.sch_decls java_tys S) [] [(v, f)] t s ->
  ES S f t = Some (dcn_srt_ent s).
Proof.
  revert t.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun t => forall s, has_sort obj_test (Spec.base_schema_check.sch_decls java_tys S)
       [] [(v, f)] t s -> ES S f t = Some (dcn_srt_ent s)) _ _ _ _ _ _ _).
  - intros x s H. inversion H; subst.
    + exfalso. eapply dcn_maps_to_nil. eassumption.
    + match goal with Hm : maps_to [(v, f)] x _ |- _ =>
        destruct (dcn_maps_to_one _ _ _ _ Hm) as [_ ->] end.
      reflexivity.
  - intros g args HF s H. inversion H; subst. cbn [ent_sort dcn_srt_ent].
    match goal with H2 : Forall2 _ ?a _ |- _ =>
      assert (K : forall u, In u a -> exists d,
        has_sort obj_test (Spec.base_schema_check.sch_decls java_tys S) [] [(v, f)] u (s_ty d));
      [clear -H2; induction H2 as [|u d us ds Hu _ IH]; [intros u []|];
       intros u0 [<-|Hu0]; [exists d; exact Hu|exact (IH u0 Hu0)]|] end.
    rewrite Forall_forall in HF.
    match goal with |- (if forallb ?P ?a then _ else _) = _ =>
      assert (E : forallb P a = true) end.
    { apply forallb_forall. intros u Hu. destruct (K u Hu) as [d Hd].
      rewrite (HF u Hu (s_ty d) Hd). reflexivity. }
    rewrite E. reflexivity.
  - intros a arg IH s H. inversion H; subst. cbn [ent_sort dcn_srt_ent].
    match goal with Ha : has_sort _ _ _ _ arg _ |- _ => rewrite (IH _ Ha) end.
    match goal with Hm : maps_to _ a _ |- _ =>
      cbn in Hm; rewrite (dcn_kl_maps_to Att_eq_dec _ _ _ Hm) end.
    cbn [dcn_srt_ent]. match goal with |- (if En_eq_dec ?x ?x then _ else _) = _ =>
      destruct (En_eq_dec x x) as [_|N]; [reflexivity|exfalso; apply N; reflexivity] end.
  - intros k arg IH s H. inversion H; subst. cbn [ent_sort dcn_srt_ent].
    match goal with Ha : has_sort _ _ _ _ arg _ |- _ => rewrite (IH _ Ha) end.
    match goal with Hm : maps_to _ k _ |- _ =>
      cbn in Hm; rewrite (dcn_kl_maps_to Fk_eq_dec _ _ _ Hm) end.
    cbn [dcn_srt_ent]. match goal with |- (if En_eq_dec ?x ?x then _ else _) = _ =>
      destruct (En_eq_dec x x) as [_|N]; [reflexivity|exfalso; apply N; reflexivity] end.
  - intros g. destruct g.
  - intros s0. destruct s0.
  - intros o ty s H. inversion H; subst. reflexivity.
Qed.
End Sorts.

(* ------------------------------------------------------------------ *)
(* delta_inst finishes over abstract tables (no saturation run).       *)
(* A copy of finishes_core (Proofs.delta_inst_valid) whose facts about *)
(* the tables are hypotheses.                                          *)
(* ------------------------------------------------------------------ *)

Section Fin2.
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
Context (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
Context (A : talg V Ty Sym Sk Att2 Obj).
Context (HFK : forall x e k e1,
  In x (sat_en En2_eq_dec J e) ->
  key_lookup Fk2_eq_dec k (sch_fks sc) = Some (e, e1) ->
  exists z, sat_fk Fk2_eq_dec J k x = Some z /\ In z (sat_en En2_eq_dec J e1)).
Context (HGEN : forall y e a ty,
  In y (sat_en En2_eq_dec J e) ->
  key_lookup Att2_eq_dec a (sch_atts sc) = Some (e, ty) ->
  talg_gen_mem Att2_eq_dec Sk_eq_dec (inr (y, a)) (talg_sks A) = true).
Context (HREP : forall y e, In y (sat_en En2_eq_dec J e) -> exists r, sat_repr J y = Some r).
Context (HRT : forall y a w, talg_att_value Att2_eq_dec Sk_eq_dec A y a = Some w ->
  exists r, sat_repr J y = Some r /\ talg_nf Fk2_eq_dec Gen_eq_dec J r = Some y).

Local Abbreviation STM := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
Local Abbreviation TTM := (talg_term V Ty Sym Sk Att2 Obj).
Local Abbreviation ATX := (delta_att_x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2_eq_dec J).
Local Abbreviation ATY := (delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                             Fk2_eq_dec Att2_eq_dec Sk_eq_dec A J).
Local Abbreviation RPT := (delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj J).
Local Abbreviation ES := (ent_sort En2_eq_dec Fk2_eq_dec Att2_eq_dec sc).
Local Abbreviation GA := (goA V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                            Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A).
Local Abbreviation GR := (goR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj J).

Lemma f2_lands p : forall f f' x,
  In x (sat_en En2_eq_dec J f) ->
  path_end En2_eq_dec Fk2_eq_dec sc f p = Some f' ->
  exists y, tables_path Fk2_eq_dec J p x = Some y /\ In y (sat_en En2_eq_dec J f').
Proof.
  induction p as [|k p IH]; intros f f' x Hx Hp; cbn in Hp |- *.
  - injection Hp as <-. exists x. split; [reflexivity|exact Hx].
  - destruct (key_lookup Fk2_eq_dec k (sch_fks sc)) as [[e0 e1]|] eqn:Hk; [|discriminate Hp].
    destruct (En2_eq_dec e0 f) as [<-|N]; [|discriminate Hp].
    destruct (HFK x e0 k e1 Hx Hk) as [z [Hz Hzin]].
    rewrite Hz. exact (IH e1 f' z Hzin Hp).
Qed.

Lemma f2_ATX (s : STM) : forall f e x,
  In x (sat_en En2_eq_dec J f) ->
  ES f s = Some (Some e) ->
  exists y, ATX s x = dl_ok y /\ In y (sat_en En2_eq_dec J e).
Proof.
  induction s as [v|g args|a arg IH|k arg IH|g|s0|o ty]; intros f e x Hx Hs;
    cbn [ent_sort] in Hs.
  - injection Hs as <-. exists x. split; [reflexivity|assumption].
  - match type of Hs with
    | (if ?b then _ else _) = _ => destruct b; discriminate Hs
    end.
  - destruct (ent_sort _ _ _ sc f arg) as [[e1|]|]; try discriminate Hs.
    destruct (key_lookup _ a _) as [[e0 ty]|]; [|discriminate Hs].
    destruct (En2_eq_dec e0 e1); discriminate Hs.
  - destruct (ent_sort _ _ _ sc f arg) as [[e1|]|] eqn:Ea; try discriminate Hs.
    destruct (key_lookup Fk2_eq_dec k (sch_fks sc)) as [[e0 e2]|] eqn:Ek; [|discriminate Hs].
    destruct (En2_eq_dec e0 e1) as [<-|N]; [|discriminate Hs]. injection Hs as <-.
    destruct (IH f e0 x Hx Ea) as [y [Hy Hyin]].
    destruct (HFK y e0 k e2 Hyin Ek) as [z [Hz Hzin]].
    exists z. split; [|exact Hzin].
    cbn [delta_att_x]. rewrite Hy. cbn. rewrite Hz. reflexivity.
  - destruct g.
  - destruct s0.
  - discriminate Hs.
Qed.

Lemma f2_ATY (s : STM) : forall f x,
  In x (sat_en En2_eq_dec J f) ->
  ES f s = Some None ->
  exists w, ATY s x = dl_ok w /\ nvt w = true /\ RPok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj J w.
Proof.
  revert s.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun s => forall f x, In x (sat_en En2_eq_dec J f) ->
       ES f s = Some None -> exists w, ATY s x = dl_ok w /\ nvt w = true
         /\ RPok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj J w)
    _ _ _ _ _ _ _).
  - intros v f x _ Hs. discriminate Hs.
  - intros g args HF f x Hx Hs. cbn [ent_sort] in Hs.
    match type of Hs with
    | (if forallb ?fb args then _ else _) = _ =>
        destruct (forallb fb args) eqn:Hfa; [|discriminate Hs]
    end.
    rewrite forallb_forall in Hfa.
    assert (K : exists ws, GA x args = dl_ok ws /\ forallb nvt ws = true
        /\ Forall (RPok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj J) ws).
    { clear Hs. induction HF as [|u us Hu HF IH].
      - exists []. split; [reflexivity|split; [reflexivity|constructor]].
      - pose proof (Hfa u (or_introl eq_refl)) as Hsu.
        destruct (ent_sort _ _ _ sc f u) as [[e|]|] eqn:Eu; try discriminate Hsu.
        destruct (Hu f x Hx Eu) as [w [Hw [Hnw Hrw]]].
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
    + exact (RPok_sym V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj J g ws Hrws).
  - intros a arg _ f x Hx Hs. cbn [ent_sort] in Hs.
    destruct (ent_sort _ _ _ sc f arg) as [[e|]|] eqn:Ea; try discriminate Hs.
    destruct (key_lookup Att2_eq_dec a (sch_atts sc)) as [[e0 ty]|] eqn:Ek; [|discriminate Hs].
    destruct (En2_eq_dec e0 e) as [<-|N]; [|discriminate Hs].
    destruct (f2_ATX arg f e0 x Hx Ea) as [y [Hy Hyin]].
    pose proof (HGEN y e0 a ty Hyin Ek) as Hm.
    exists (t_sk (inr (y, a))). split; [|split].
    + cbn [delta_att_y]. rewrite Hy. cbn. unfold talg_att_value. rewrite Hm. reflexivity.
    + reflexivity.
    + destruct (HREP y e0 Hyin) as [r Hr].
      exists (t_att a r). cbn. rewrite Hr. reflexivity.
  - intros k arg _ f x _ Hs. cbn [ent_sort] in Hs.
    destruct (ent_sort _ _ _ sc f arg) as [[e|]|]; try discriminate Hs.
    destruct (key_lookup _ k _) as [[e0 e1]|]; [|discriminate Hs].
    destruct (En2_eq_dec e0 e); discriminate Hs.
  - intros g. destruct g.
  - intros s0. destruct s0.
  - intros o ty f x _ _. exists (t_obj o ty). split; [reflexivity|split; [reflexivity|]].
    exists (t_obj o ty). reflexivity.
Qed.

Context (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).

Lemma f2_finishes :
    (forall en,
       In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
       exists en2, Spec.base_mapping.map_en_img En1_eq_dec M en = Some en2) ->
    (forall k e e',
       In (k, (e, e')) (Spec.base_saturate.first_keys Fk1_eq_dec
                          (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
       exists f f' q p,
         Spec.base_mapping.map_en_img En1_eq_dec M e = Some f
         /\ Spec.base_mapping.map_en_img En1_eq_dec M e' = Some f'
         /\ Spec.base_mapping.map_fk_img Fk1_eq_dec M k = Some (q, p)
         /\ path_end En2_eq_dec Fk2_eq_dec sc f p = Some f') ->
    (forall a e ty,
       In (a, (e, ty)) (Spec.base_saturate.first_keys Att1_eq_dec
                          (Spec.base_schema.sch_atts (Spec.base_mapping.map_src M))) ->
       exists f img,
         Spec.base_mapping.map_en_img En1_eq_dec M e = Some f
         /\ Spec.base_mapping.map_att_img Att1_eq_dec M a = Some img
         /\ ES f (Spec.base_mapping.ai_term img) = Some None) ->
    NV (talg_eqs A) ->
    exists out,
      Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        M J A
      = Spec.delta_inst.dl_ok out.
Proof.
  intros W1 HF A1 HNV.
  unfold delta_inst, delta_rows.
  match goal with |- context [dl_map ?f (sch_ens (map_src M))] =>
    destruct (dl_map_total f (sch_ens (map_src M))) as [lss Hlss] end.
  { intros en Hen. destruct (W1 en Hen) as [en2 He]. cbn beta.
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
    unfold delta_row_data.
    match goal with |- context [dl_map ?g (fks_from En1_eq_dec Fk1_eq_dec (map_src M) en)] =>
      destruct (dl_map_total g (fks_from En1_eq_dec Fk1_eq_dec (map_src M) en)) as [fks Hfks] end.
    { intros [k e'] Hk. cbn [fst].
      pose proof (fks_from_inv En1_eq_dec Fk1_eq_dec _ en k e' Hk) as Hk1.
      destruct (HF k en e' Hk1) as (f & f' & q & p & Hf & Hf' & Hq & Hpe).
      rewrite He in Hf. injection Hf as <-.
      destruct (f2_lands p en2 f' x Hx Hpe) as [y [Hy _]].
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
      destruct (f2_ATY (ai_term img) en2 x Hx Hes) as [w [Hw [Hnw [t Ht]]]].
      destruct (ATY_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec J A HRT x _ _ Hw) as [_ RT].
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
End Fin2.

(* ------------------------------------------------------------------ *)
(* Values with no variables.                                           *)
(* ------------------------------------------------------------------ *)

Lemma dcn_embed_nvt {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (w : talg_term V Ty Sym Sk Att2 Obj) : forall e,
  delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj w = dl_ok e -> nvt w = true.
Proof.
  revert w.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun w => forall e, delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj w = dl_ok e
       -> nvt w = true) _ _ _ _ _ _ _).
  - intros v e H. discriminate H.
  - intros f args HF e H. rewrite EMB_sym in H.
    destruct (dl_bind_ok _ _ _ H) as [es [Hes _]]. clear H.
    cbn [nvt]. revert es Hes. induction HF as [|u us Hu HF IH]; intros es Hes; [reflexivity|].
    destruct (dl_bind_ok _ _ _ (eq_trans (eq_sym (goEm_cons u us)) Hes)) as [u' [Eu E1]].
    destruct (dl_bind_ok _ _ _ E1) as [us' [Eus _]].
    cbn [forallb]. rewrite (Hu u' Eu), (IH us' Eus). reflexivity.
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s _ _. reflexivity.
  - intros o ty _ _. reflexivity.
Qed.

Lemma dcn_nvt_lift {V Ty Sym Att Sk AttY Obj : Type}
    (t : talg_term V Ty Sym Sk AttY Obj) :
  nvt (@dic_lift V Ty Sym Att Sk AttY Obj t) = nvt t.
Proof.
  revert t.
  refine (term_induction_proof _ _ _ _ _ _ _ _
    (fun t => nvt (@dic_lift V Ty Sym Att Sk AttY Obj t) = nvt t) _ _ _ _ _ _ _).
  - intros v. reflexivity.
  - intros f args HF. cbn [dic_lift nvt].
    induction HF as [|u us Hu HF IH]; [reflexivity|].
    cbn [forallb]. rewrite Hu, IH. reflexivity.
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s. reflexivity.
  - intros o ty. reflexivity.
Qed.

Lemma dcn_forall2_in_l {X Y : Type} (R : X -> Y -> Prop) l1 l2 :
  Forall2 R l1 l2 -> forall x, In x l1 -> exists y, R x y.
Proof.
  induction 1 as [|x y l1 l2 Hxy _ IH]; intros x0 Hx; [destruct Hx|].
  destruct Hx as [<-|Hx]; [exists y; exact Hxy|exact (IH x0 Hx)].
Qed.

Lemma dcn_forall2_in_r {X Y : Type} (R : X -> Y -> Prop) l1 l2 :
  Forall2 R l1 l2 -> forall y, In y l2 -> exists x, In x l1 /\ R x y.
Proof.
  induction 1 as [|x y l1 l2 Hxy _ IH]; intros y0 Hy; [destruct Hy|].
  destruct Hy as [<-|Hy]; [exists x; split; [left; reflexivity|exact Hxy]|].
  destruct (IH y0 Hy) as [x0 [Hx0 H0]]. exists x0. split; [right; exact Hx0|exact H0].
Qed.

(* ------------------------------------------------------------------ *)
(* Facts about one output of delta_inst.                               *)
(* ------------------------------------------------------------------ *)

Section Out.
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
Context (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
  (A : talg V Ty Sym Sk Att2 Obj).

Lemma dcn_row_data_atts r en d :
  delta_row_data V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A r en = dl_ok d ->
  forall a v, In (a, v) (snd (fst d)) ->
    (exists ty, In (a, ty) (atts_from En1_eq_dec Att1_eq_dec (Spec.base_mapping.map_src M) en))
    /\ exists e, delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj v = dl_ok e.
Proof.
  unfold delta_row_data, dl_bind. intro H.
  destruct (dl_map _ (fks_from _ _ _ _)) as [fks|w] eqn:Hf; [|discriminate].
  destruct (dl_map _ (atts_from _ _ _ _)) as [atts|w] eqn:Ha; [|discriminate].
  injection H as <-. cbn [fst snd]. intros a v Hin.
  apply in_map_iff in Hin. destruct Hin as [[[a0 v0] e0] [E Hin]]. cbn in E.
  injection E as -> ->.
  destruct (dcn_forall2_in_r _ _ _ (dl_map_forall2 _ _ _ Ha) _ Hin) as [[a1 ty] [Hx Hxy]].
  cbn beta in Hxy. destruct (dl_bind_ok _ _ _ Hxy) as [v1 [_ H1]].
  destruct (dl_bind_ok _ _ _ H1) as [e1 [He1 H2]]. cbn in H2. injection H2 as -> -> ->.
  split; [exists ty; exact Hx|exists e0; exact He1].
Qed.

Context (o : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj).
Context (H : delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A = dl_ok o).

Lemma dcn_out_extra :
  inst_sch (dlo_pres o) = Spec.base_mapping.map_src M /\ NV (talg_eqs A).
Proof.
  pose proof H as H0.
  unfold Spec.delta_inst.delta_inst, dl_bind in H0.
  unfold Spec.delta_inst.delta_rows, dl_bind in H0.
  destruct (dl_map _ (Spec.base_schema.sch_ens _)) as [ls|w]; [|discriminate].
  destruct (dl_map _ (concat ls)) as [data|w]; [|discriminate].
  destruct (dl_map _ (talg_eqs A)) as [e1|w] eqn:He; [|discriminate].
  destruct (dl_map _ (talg_sks A)) as [e2|w]; [|discriminate].
  injection H0 as <-. split; [reflexivity|].
  intros l r Hlr.
  apply dl_map_forall2 in He.
  destruct (dcn_forall2_in_l _ _ _ He _ Hlr) as [b Hb]. cbn beta in Hb.
  destruct (dl_bind_ok _ _ _ Hb) as [a' [Ha' Hb1]].
  destruct (dl_bind_ok _ _ _ Hb1) as [b' [Hb' _]].
  split; [exact (dcn_embed_nvt _ _ Ha')|exact (dcn_embed_nvt _ _ Hb')].
Qed.
End Out.

(* ------------------------------------------------------------------ *)
(* Reading an output back (dic_read): when it succeeds, and what the   *)
(* tables read back hold.                                              *)
(* ------------------------------------------------------------------ *)

Lemma dcn_traverse_ok {X Y Z : Type} (f : X -> Y + Z) (l : list X) :
  (forall x, In x l -> exists y, f x = inl y) -> exists l', mc_traverse f l = inl l'.
Proof.
  induction l as [|x l IH]; intro H; [exists []; reflexivity|].
  destruct (H x (or_introl eq_refl)) as [y Hy].
  destruct IH as [l' Hl']; [intros x0 Hx0; apply H; right; exact Hx0|].
  exists (y :: l'). cbn. rewrite Hy, Hl'. reflexivity.
Qed.

Lemma dcn_traverse_mem {X Y Z : Type} (f : X -> Y + Z) (l : list X) : forall l',
  mc_traverse f l = inl l' -> forall x y, In x l -> f x = inl y -> In y l'.
Proof.
  induction l as [|x0 l IH]; intros l' H x y Hx Hf; [destruct Hx|].
  cbn in H. destruct (f x0) as [y0|e] eqn:E0; [|discriminate].
  destruct (mc_traverse f l) as [ys|e]; [|discriminate]. injection H as <-.
  destruct Hx as [<-|Hx].
  - rewrite E0 in Hf. injection Hf as <-. left. reflexivity.
  - right. exact (IH ys eq_refl x y Hx Hf).
Qed.

Lemma dcn_numbered_nth {X : Type} (L : list X) : forall n j p,
  nth_error L j = Some p -> In (n + j, p) (dic_numbered L n).
Proof.
  induction L as [|a L IH]; intros n j p H; [destruct j; discriminate|].
  destruct j as [|j]; cbn in H |- *.
  - injection H as <-. left. f_equal. lia.
  - right. replace (n + S j) with (S n + j) by lia. exact (IH (S n) j p H).
Qed.

Lemma dcn_nth_row_err {En : Type} (L : list (delta_row En * En)) : forall j r,
  dic_nth_row L j = Some r -> exists en, nth_error L j = Some (r, en).
Proof.
  induction L as [|[r0 e0] L IH]; intros j r H; [destruct j; discriminate|].
  destruct j as [|j]; cbn in H |- *.
  - injection H as <-. exists e0. reflexivity.
  - exact (IH j r H).
Qed.

Lemma dcn_fr_keys {En : Type} (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (l : list (delta_row En * En)) r :
  In r (map fst l) -> In r (map fst (dic_first_rows En_eq_dec l)).
Proof.
  induction l as [|p l IH]; intro H; [destruct H|].
  cbn [dic_first_rows map]. destruct (delta_row_eq_dec En_eq_dec (fst p) r) as [E|N].
  - left. exact E.
  - right. destruct H as [H|H]; [contradiction|].
    apply in_map_iff in IH; [|exact H]. destruct IH as [q [Eq Hq]].
    apply in_map_iff. exists q. split; [exact Eq|].
    apply filter_In. split; [exact Hq|].
    apply Bool.negb_true_iff. apply dic_eqb_neq. rewrite Eq. intro E. apply N. symmetry. exact E.
Qed.

Section RB.
Context {V Ty Sym En Fk Att Sk AttY Obj : Type}
  (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
  (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y}).
Context (o : delta_out V Ty Sym En Fk Att Sk AttY Obj).

Lemma dcn_fks_of_ok ids :
  (forall i r en l, In (i, (r, en)) ids ->
     key_lookup (dic_row_eq_dec En_eq_dec) r (dlo_fks o) = Some l ->
     forall k r', In (k, r') l -> exists j, dic_row_id En_eq_dec o r' = Some j) ->
  exists fks, dic_fks_of En_eq_dec o ids = inl fks.
Proof.
  induction ids as [|[i [r en]] ids IH]; intro H; [exists []; reflexivity|].
  destruct IH as [rest Hrest].
  { intros i0 r0 en0 l0 Hin. exact (H i0 r0 en0 l0 (or_intror Hin)). }
  cbn [dic_fks_of].
  destruct (key_lookup (dic_row_eq_dec En_eq_dec) r (dlo_fks o)) as [l|] eqn:El;
    [|exists rest; exact Hrest].
  destruct (dcn_traverse_ok (dic_fk_entry En_eq_dec o) l) as [l' Hl'].
  { intros [k r'] Hk. destruct (H i r en l (or_introl eq_refl) El k r' Hk) as [j Hj].
    exists (k, j). unfold dic_fk_entry. cbn [snd fst]. rewrite Hj. reflexivity. }
  rewrite Hl', Hrest. eexists; reflexivity.
Qed.

Lemma dcn_att_gens_ok ids :
  (forall i r en l, In (i, (r, en)) ids ->
     key_lookup (dic_row_eq_dec En_eq_dec) r (dlo_atts o) = Some l ->
     forall a v, In (a, v) l ->
       exists x, key_lookup Att_eq_dec a (sch_atts (inst_sch (dlo_pres o))) = Some x) ->
  exists gs, dic_att_gens En_eq_dec Att_eq_dec o ids = inl gs.
Proof.
  induction ids as [|[i [r en]] ids IH]; intro H; [exists []; reflexivity|].
  destruct IH as [rest Hrest].
  { intros i0 r0 en0 l0 Hin. exact (H i0 r0 en0 l0 (or_intror Hin)). }
  cbn [dic_att_gens].
  destruct (key_lookup (dic_row_eq_dec En_eq_dec) r (dlo_atts o)) as [l|] eqn:El;
    [|exists rest; exact Hrest].
  destruct (dcn_traverse_ok (dic_att_gen Att_eq_dec o i) l) as [l' Hl'].
  { intros [a v] Ha. destruct (H i r en l (or_introl eq_refl) El a v Ha) as [[e ty] Hx].
    eexists. unfold dic_att_gen. cbn [fst snd]. rewrite Hx. reflexivity. }
  rewrite Hl', Hrest. eexists; reflexivity.
Qed.

Lemma dcn_fks_of_key ids : forall fks,
  NoDup (map fst ids) ->
  dic_fks_of En_eq_dec o ids = inl fks ->
  forall i r en l, In (i, (r, en)) ids ->
  key_lookup (dic_row_eq_dec En_eq_dec) r (dlo_fks o) = Some l ->
  exists l', key_lookup Nat.eq_dec i fks = Some l'
    /\ mc_traverse (dic_fk_entry En_eq_dec o) l = inl l'.
Proof.
  induction ids as [|[i0 [r0 en0]] ids IH]; intros fks Hnd H i r en l Hin Hl; [destruct Hin|].
  inversion Hnd as [|? ? Hni Hnd']; subst. cbn [fst] in Hni.
  cbn [dic_fks_of] in H.
  destruct Hin as [E|Hin].
  - injection E as <- <- <-. rewrite Hl in H.
    destruct (mc_traverse (dic_fk_entry En_eq_dec o) l) as [l'|e]; [|discriminate].
    destruct (dic_fks_of En_eq_dec o ids) as [rest|e]; [|discriminate].
    injection H as <-. exists l'. split; [|reflexivity].
    cbn. destruct (Nat.eq_dec i0 i0) as [_|N]; [reflexivity|contradiction].
  - assert (Ni : i <> i0).
    { intro E. subst. apply Hni. apply in_map_iff. exists (i0, (r, en)). split; [reflexivity|exact Hin]. }
    destruct (key_lookup (dic_row_eq_dec En_eq_dec) r0 (dlo_fks o)) as [l0|].
    + destruct (mc_traverse (dic_fk_entry En_eq_dec o) l0) as [l0'|e]; [|discriminate].
      destruct (dic_fks_of En_eq_dec o ids) as [rest|e] eqn:Er; [|discriminate].
      injection H as <-.
      destruct (IH rest Hnd' eq_refl i r en l Hin Hl) as [l' [Hk Ht]].
      exists l'. split; [|exact Ht]. cbn. destruct (Nat.eq_dec i i0); [contradiction|exact Hk].
    + exact (IH fks Hnd' H i r en l Hin Hl).
Qed.

Lemma dcn_traverse_fk_fwd (l : list (Fk * delta_row En)) : forall l' k r',
  mc_traverse (dic_fk_entry En_eq_dec o) l = inl l' ->
  key_lookup Fk_eq_dec k l = Some r' ->
  exists j, key_lookup Fk_eq_dec k l' = Some j /\ dic_row_id En_eq_dec o r' = Some j.
Proof.
  induction l as [|[k0 r0] l IH]; intros l' k r' H Hk; [discriminate|].
  cbn in H. unfold dic_fk_entry in H at 1. cbn [fst snd] in H.
  destruct (dic_row_id En_eq_dec o r0) as [j0|] eqn:Ej0; [|discriminate].
  destruct (mc_traverse (dic_fk_entry En_eq_dec o) l) as [ys|e] eqn:Ey; [|discriminate].
  injection H as <-. cbn in Hk |- *.
  destruct (Fk_eq_dec k k0) as [->|N].
  - injection Hk as <-. exists j0. split; [reflexivity|exact Ej0].
  - exact (IH ys k r' eq_refl Hk).
Qed.

Lemma dcn_att_gens_mem ids : forall gs,
  dic_att_gens En_eq_dec Att_eq_dec o ids = inl gs ->
  forall i r en l p g, In (i, (r, en)) ids ->
  key_lookup (dic_row_eq_dec En_eq_dec) r (dlo_atts o) = Some l ->
  In p l -> dic_att_gen Att_eq_dec o i p = inl g -> In g gs.
Proof.
  induction ids as [|[i0 [r0 en0]] ids IH]; intros gs H i r en l p g Hin Hl Hp Hg; [destruct Hin|].
  cbn [dic_att_gens] in H.
  destruct Hin as [E|Hin].
  - injection E as <- <- <-. rewrite Hl in H.
    destruct (mc_traverse (dic_att_gen Att_eq_dec o i0) l) as [gs0|e] eqn:Et; [|discriminate].
    destruct (dic_att_gens En_eq_dec Att_eq_dec o ids) as [rest|e]; [|discriminate].
    injection H as <-. apply in_or_app. left. exact (dcn_traverse_mem _ _ _ Et p g Hp Hg).
  - destruct (key_lookup (dic_row_eq_dec En_eq_dec) r0 (dlo_atts o)) as [l0|].
    + destruct (mc_traverse (dic_att_gen Att_eq_dec o i0) l0) as [gs0|e]; [|discriminate].
      destruct (dic_att_gens En_eq_dec Att_eq_dec o ids) as [rest|e] eqn:Er; [|discriminate].
      injection H as <-. apply in_or_app. right. exact (IH rest eq_refl i r en l p g Hin Hl Hp Hg).
    + exact (IH gs H i r en l p g Hin Hl Hp Hg).
Qed.

Lemma dcn_read_eqs J2 A2 :
  dic_read En_eq_dec Att_eq_dec o = inl (J2, A2) ->
  exists gs, dic_att_gens En_eq_dec Att_eq_dec o (dic_numbered (dic_rows En_eq_dec o) 0) = inl gs
    /\ talg_eqs A2 = map (fun e => (dic_lift (fst e), dic_lift (snd e))) (talg_eqs (dlo_talg o))
                     ++ map snd gs.
Proof.
  intro Hread. unfold dic_read in Hread.
  destruct (dic_fks_of En_eq_dec o _) as [fks|e]; [|discriminate].
  unfold dic_talg in Hread.
  destruct (dic_att_gens En_eq_dec Att_eq_dec o _) as [gs|e] eqn:Hg; [|discriminate].
  injection Hread as _ <-. exists gs. split; reflexivity.
Qed.
End RB.

(* ------------------------------------------------------------------ *)
(* What a well-formed mapping gives, moved to an equal schema.         *)
(* ------------------------------------------------------------------ *)

Section WF.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
  (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
  (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
  (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}).
Context (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict) (fk_var : V).
Context (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
Context (WF : map_wf java_tys obj_test fk_var M).
Context (S : schema V Ty En2 Sym Fk2 Att2 Obj).
Context (SMF : Spec.base_transform_shape.same_map (sch_fks (map_dst M)) (sch_fks S)).

Lemma dcn_land k e e' q p :
  key_lookup Fk1_eq_dec k (sch_fks (map_src M)) = Some (e, e') ->
  map_fk_img Fk1_eq_dec M k = Some (q, p) ->
  map_en_img En1_eq_dec M e = Some q
  /\ (exists f', map_en_img En1_eq_dec M e' = Some f'
        /\ path_end En2_eq_dec Fk2_eq_dec S q p = Some f')
  /\ In e' (sch_ens (map_src M)).
Proof.
  intros Hk Hq.
  destruct WF as (_ & _ & _ & W4 & W5 & _ & _ & _ & _).
  unfold map_fk_img in Hq. apply dcn_assoc_in in Hq.
  destruct (W5 _ _ _ Hq) as (s1 & t1 & t2 & Hm1 & Hm2 & Hm3 & Hs).
  apply (dcn_kl_maps_to Fk1_eq_dec) in Hm1. rewrite Hk in Hm1. injection Hm1 as <- <-.
  split; [unfold map_en_img; exact (Proofs.base_term_type.maps_to_lookup En1_eq_dec _ _ _ Hm2)|].
  split; [|exact (proj2 (W4 _ _ (dcn_maps_to_in _ _ _ Hm3)))].
  exists t2. split; [unfold map_en_img; exact (Proofs.base_term_type.maps_to_lookup En1_eq_dec _ _ _ Hm3)|].
  unfold fk_img_has_sort, dst_decls in Hs.
  pose proof (dcn_hs_ent_sort En2_eq_dec Fk2_eq_dec Att2_eq_dec java_tys obj_test
    (map_dst M) fk_var q _ _ Hs) as Hes. cbn [dcn_srt_ent] in Hes.
  pose proof (dcn_es_path En2_eq_dec Fk2_eq_dec Att2_eq_dec (map_dst M) q p (t_var fk_var) q t2
    eq_refl Hes) as Hpe.
  rewrite dcn_path_end_dic in Hpe |- *.
  rewrite <- (dcn_dic_path_end_ext En2_eq_dec Fk2_eq_dec _ _ (dic_same_map_key Fk2_eq_dec _ _ SMF)).
  exact Hpe.
Qed.

Lemma dcn_HF :
  dic_paths_typed En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec M ->
  forall k e e',
    In (k, (e, e')) (first_keys Fk1_eq_dec (sch_fks (map_src M))) ->
    exists f f' q p,
      map_en_img En1_eq_dec M e = Some f
      /\ map_en_img En1_eq_dec M e' = Some f'
      /\ map_fk_img Fk1_eq_dec M k = Some (q, p)
      /\ path_end En2_eq_dec Fk2_eq_dec S f p = Some f'.
Proof.
  intros HPT k e e' Hin.
  pose proof (first_keys_key _ _ _ _ _ _ Hin) as Hk.
  destruct WF as (_ & _ & _ & _ & _ & _ & _ & _ & W9).
  assert (Hh : has_key (sch_fks (map_src M)) k) by (exists (e, e'); exact (key_lookup_In _ _ _ _ Hk)).
  destruct (dcn_has_key_assoc Fk1_eq_dec _ k (W9 k Hh)) as [[q p] Hq].
  destruct (HPT k e e' q p Hk Hq) as (a & b & Ha & Hb & Hp).
  exists a, b, q, p. split; [exact Ha|]. split; [exact Hb|]. split; [exact Hq|].
  rewrite dcn_path_end_dic.
  rewrite <- (dcn_dic_path_end_ext En2_eq_dec Fk2_eq_dec _ _ (dic_same_map_key Fk2_eq_dec _ _ SMF)).
  exact Hp.
Qed.

Context (SMA : Spec.base_transform_shape.same_map (sch_atts (map_dst M)) (sch_atts S)).

Lemma dcn_A1 :
  forall a e ty,
    In (a, (e, ty)) (first_keys Att1_eq_dec (sch_atts (map_src M))) ->
    exists f img,
      map_en_img En1_eq_dec M e = Some f
      /\ map_att_img Att1_eq_dec M a = Some img
      /\ ent_sort En2_eq_dec Fk2_eq_dec Att2_eq_dec S f (ai_term img) = Some None.
Proof.
  intros a e ty Hin.
  pose proof (first_keys_key _ _ _ _ _ _ Hin) as Hk.
  destruct WF as (_ & _ & _ & _ & _ & W6 & _ & W8 & _).
  assert (Hh : has_key (sch_atts (map_src M)) a) by (exists (e, ty); exact (key_lookup_In _ _ _ _ Hk)).
  destruct (dcn_has_key_assoc Att1_eq_dec _ a (W8 a Hh)) as [img Himg].
  pose proof (dcn_assoc_in _ _ _ _ Himg) as Hai.
  destruct (W6 _ _ Hai) as (en & ty' & Hm1 & Hm2 & Hs).
  apply (dcn_kl_maps_to Att1_eq_dec) in Hm1. rewrite Hk in Hm1. injection Hm1 as <- <-.
  exists (ai_en img), img. split; [unfold map_en_img; exact (Proofs.base_term_type.maps_to_lookup En1_eq_dec _ _ _ Hm2)|].
  split; [exact Himg|].
  unfold att_img_has_sort, dst_decls in Hs.
  pose proof (dcn_hs_ent_sort En2_eq_dec Fk2_eq_dec Att2_eq_dec java_tys obj_test
    (map_dst M) _ _ _ _ Hs) as Hes. cbn [dcn_srt_ent] in Hes.
  rewrite <- (dcn_ent_sort_ext En2_eq_dec Fk2_eq_dec Att2_eq_dec (map_dst M) S
    (dic_same_map_key Fk2_eq_dec _ _ SMF) (dic_same_map_key Att2_eq_dec _ _ SMA)).
  exact Hes.
Qed.
End WF.

Section RB2.
Context {V Ty Sym En Fk Att Sk AttY Obj : Type}
  (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y}).
Context (o : delta_out V Ty Sym En Fk Att Sk AttY Obj).

Lemma dcn_NL_rows i p :
  In (i, p) (dic_numbered (dic_rows En_eq_dec o) 0) -> In p (dlo_rows o).
Proof.
  intro H. destruct (dic_numbered_in _ 0 i p H) as [j [_ Hj]].
  apply nth_error_In in Hj. exact (dic_fr_in En_eq_dec _ _ Hj).
Qed.

Context (J2 : sat_tables V Ty En Sym Fk Att (delta_row En) (talg_gen Sk AttY) Obj)
  (A2 : talg V Ty Sym (talg_gen Sk AttY) Att Obj)
  (Hread : dic_read En_eq_dec Att_eq_dec o = inl (J2, A2)).

Lemma dcn_J2_mem x e :
  In x (sat_en En_eq_dec J2 e) <->
  exists r, In (x, (r, e)) (dic_numbered (dic_rows En_eq_dec o) 0).
Proof.
  rewrite (dic_J2_sat_en En_eq_dec Att_eq_dec o J2 A2 Hread e).
  split.
  - intro H. apply in_map_iff in H. destruct H as [[i [r e0]] [Ei H]].
    cbn in Ei. subst i. apply filter_In in H. destruct H as [H He]. cbn in He.
    destruct (En_eq_dec e0 e) as [<-|N]; [|discriminate He].
    exists r. exact H.
  - intros [r H]. apply in_map_iff. exists (x, (r, e)). split; [reflexivity|].
    apply filter_In. split; [exact H|]. cbn.
    destruct (En_eq_dec e e) as [_|N]; [reflexivity|contradiction].
Qed.
End RB2.


(* ------------------------------------------------------------------ *)
(* The output of a delta run reads back, with the facts the second    *)
(* run needs.                                                          *)
(* ------------------------------------------------------------------ *)

Section Gen.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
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
Context (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict) (fk_var : V).
Context (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
  (fuel : nat) (sc : schema V Ty En2 Sym Fk2 Att2 Obj)
  (C : collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
  (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
  (A : talg V Ty Sym Sk Att2 Obj)
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (o : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj).
Context (HS : saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel sc C = run_ok J)
  (HA : talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
          Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C J = ta_ok A)
  (H : delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A = dl_ok o)
  (WF : map_wf java_tys obj_test fk_var M)
  (SMF : Spec.base_transform_shape.same_map (sch_fks (map_dst M)) (sch_fks sc)).

Lemma g_rows r en : In (r, en) (dlo_rows o) ->
  In en (sch_ens (map_src M)) /\
  exists en2 x, map_en_img En1_eq_dec M en = Some en2
    /\ In x (sat_en En2_eq_dec J en2) /\ r = (en, x).
Proof.
  intro Hin.
  exact (proj1 (delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A o r en H) Hin).
Qed.

Lemma g_F1 r l k r' :
  key_lookup (delta_row_eq_dec En1_eq_dec) r (dlo_fks o) = Some l -> In (k, r') l ->
  exists j, dic_row_id En1_eq_dec o r' = Some j.
Proof.
  intros Hk Hkr.
  pose proof H as H'. apply delta_inst_inv in H'.
  destruct H' as [rows [data [Hr [HF [Erows [Efks _]]]]]].
  rewrite Efks in Hk.
  destruct (kl_combine_inv _ _ _ _ _ _ HF r l Hk) as [p [dd [Hp [Ep [Rp Ed]]]]].
  apply row_data_fks in Rp. cbn in Ed. rewrite Ed in Rp.
  apply dl_map_forall2 in Rp.
  destruct (dcn_forall2_in_r _ _ _ Rp _ Hkr) as [x [Hx Hfx]].
  apply dl_bind_ok in Hfx. destruct Hfx as [y [Hy Ey]].
  injection Ey as Ek Ey. subst r'.
  apply delta_fk_spec in Hy.
  destruct Hy as [q [pth [y0 [e1 [Himg [Htp [Hkey Hsy]]]]]]].
  destruct p as [rr en0].
  destruct (proj1 (Hr rr en0) Hp) as [_ [en2 [x0 [Hen2 [Hx0 Err]]]]].
  subst rr. cbn [fst snd] in *.
  destruct x as [fk e2]. cbn [fst snd] in *.
  pose proof (fks_from_sch _ _ En1_eq_dec Fk1_eq_dec _ _ _ _ Hx) as Hkey2.
  rewrite Hkey2 in Hkey. injection Hkey as <- Hfy.
  destruct (dcn_land En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              java_tys obj_test fk_var M WF sc SMF fk en0 e2 q pth Hkey2 Himg)
    as [Hq [[f' [Hf' Hpe]] He2]].
  rewrite Hen2 in Hq. injection Hq as <-.
  destruct (tables_path_lands En2_eq_dec Fk2_eq_dec Gen_eq_dec sc d fuel C J HS
              pth en2 f' x0 Hx0 Hpe) as [y1 [Hy1 Hin1]].
  rewrite Htp in Hy1. injection Hy1 as <-.
  destruct y as [ye yx]. cbn [fst snd] in *. subst ye yx.
  unfold dic_row_id.
  apply dic_index_in. unfold dic_rows. apply dcn_fr_keys.
  apply in_map_iff. exists ((e2, y0), e2). split; [reflexivity|].
  rewrite Erows. apply (proj2 (Hr _ _)). split; [exact He2|].
  exists f', y0. split; [exact Hf'|]. split; [exact Hin1|reflexivity].
Qed.

Lemma g_sch : inst_sch (dlo_pres o) = map_src M.
Proof.
  exact (proj1 (dcn_out_extra _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A o H)).
Qed.

Lemma g_NV : NV (talg_eqs A).
Proof.
  exact (proj2 (dcn_out_extra _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A o H)).
Qed.

Lemma g_atts r l a v :
  key_lookup (delta_row_eq_dec En1_eq_dec) r (dlo_atts o) = Some l -> In (a, v) l ->
  (exists en ty, key_lookup Att1_eq_dec a (sch_atts (map_src M)) = Some (en, ty))
  /\ nvt v = true.
Proof.
  intros Hk Hav.
  pose proof H as H'. apply delta_inst_inv in H'.
  destruct H' as [rows [data [Hr [HF [Erows [Efks Eatts]]]]]].
  rewrite Eatts in Hk.
  destruct (kl_combine_inv _ _ _ _ _ _ HF r l Hk) as [p [dd [Hp [Ep [Rp Ed]]]]].
  cbn in Ed. subst l.
  destruct (dcn_row_data_atts _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A _ _ dd Rp a v Hav)
    as [[ty Hty] [e He]].
  split.
  - apply atts_from_inv in Hty. apply first_keys_key in Hty. eexists _, _. exact Hty.
  - exact (dcn_embed_nvt v e He).
Qed.

Lemma g_read : exists J2 A2, dic_read En1_eq_dec Att1_eq_dec o = inl (J2, A2).
Proof.
  destruct (dcn_fks_of_ok En1_eq_dec o (dic_numbered (dic_rows En1_eq_dec o) 0)
    (fun i r en l Hi Hl k r' Hk => g_F1 r l k r' Hl Hk)) as [fks Hf].
  destruct (dcn_att_gens_ok En1_eq_dec Att1_eq_dec o (dic_numbered (dic_rows En1_eq_dec o) 0))
    as [gs Hg].
  { intros i r en l Hi Hl a v Hin. rewrite g_sch.
    destruct (proj1 (g_atts r l a v Hl Hin)) as [en0 [ty Hk]]. eexists. exact Hk. }
  unfold dic_read, dic_talg. rewrite Hf, Hg. eexists _, _. reflexivity.
Qed.

Lemma g_NL_row i r e : In (i, (r, e)) (dic_numbered (dic_rows En1_eq_dec o) 0) ->
  In (r, e) (dlo_rows o) /\ fst r = e.
Proof.
  intro Hi. pose proof (dcn_NL_rows En1_eq_dec o i (r, e) Hi) as Hr. split; [exact Hr|].
  destruct (g_rows r e Hr) as [_ [en2 [x [_ [_ ->]]]]]. reflexivity.
Qed.

Section Read.
Context (J2 : sat_tables V Ty En1 Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj)
  (A2 : talg V Ty Sym (talg_gen Sk Att2) Att1 Obj)
  (Hread : dic_read En1_eq_dec Att1_eq_dec o = inl (J2, A2)).

Lemma g_HFK x e k e1 :
  In x (sat_en En1_eq_dec J2 e) ->
  key_lookup Fk1_eq_dec k (sch_fks (map_src M)) = Some (e, e1) ->
  exists z, sat_fk Fk1_eq_dec J2 k x = Some z /\ In z (sat_en En1_eq_dec J2 e1).
Proof.
  intros Hx Hk.
  destruct (proj1 (dcn_J2_mem En1_eq_dec Att1_eq_dec o J2 A2 Hread x e) Hx) as [r HxNL].
  destruct (g_NL_row x r e HxNL) as [Hrow _].
  pose proof (fks_from_of_key En1_eq_dec Fk1_eq_dec (map_src M) e e1 k Hk) as Hff.
  destruct (delta_inst_fks_proof _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A o r e e1 k H Hrow Hff) as [q [p [y [fl [_ [_ [Hfl Hkfl]]]]]]].
  destruct (dic_read_parts En1_eq_dec Att1_eq_dec o J2 A2 Hread)
    as [fks [gs [Hf [_ [EJ2 _]]]]].
  destruct (dcn_fks_of_key En1_eq_dec o _ fks
              (dic_numbered_nodup _ 0) Hf x r e fl HxNL Hfl) as [l' [Hl' Ht]].
  destruct (dcn_traverse_fk_fwd En1_eq_dec Fk1_eq_dec o fl l' k (e1, y) Ht Hkfl)
    as [j [Hkj Hid]].
  exists j. split.
  - rewrite EJ2. unfold sat_fk. cbn. rewrite Hl'. exact Hkj.
  - apply (dcn_J2_mem En1_eq_dec Att1_eq_dec o J2 A2 Hread).
    unfold dic_row_id in Hid.
    destruct (dic_index_nth En1_eq_dec _ 0 _ _ Hid) as [j0 [Ej Hj0]].
    destruct (dcn_nth_row_err _ j0 _ Hj0) as [en' Hn].
    pose proof (dcn_numbered_nth _ 0 j0 _ Hn) as HNL. rewrite <- Ej in HNL.
    destruct (g_NL_row _ _ _ HNL) as [_ Ee]. cbn in Ee. subst en'.
    exists (e1, y). exact HNL.
Qed.

Lemma g_HREP y e : In y (sat_en En1_eq_dec J2 e) -> exists r, sat_repr J2 y = Some r.
Proof.
  intro Hy.
  destruct (proj1 (dcn_J2_mem En1_eq_dec Att1_eq_dec o J2 A2 Hread y e) Hy) as [r HyNL].
  eexists. exact (dic_J2_repr En1_eq_dec Att1_eq_dec o J2 A2 Hread y (r, e) HyNL).
Qed.

Lemma g_HGEN y e a ty :
  In y (sat_en En1_eq_dec J2 e) ->
  key_lookup Att1_eq_dec a (sch_atts (map_src M)) = Some (e, ty) ->
  talg_gen_mem Att1_eq_dec (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) (inr (y, a)) (talg_sks A2) = true.
Proof.
  intros Hy Hk.
  destruct (proj1 (dcn_J2_mem En1_eq_dec Att1_eq_dec o J2 A2 Hread y e) Hy) as [r HyNL].
  destruct (g_NL_row y r e HyNL) as [Hrow _].
  pose proof (atts_from_of_key En1_eq_dec Att1_eq_dec (map_src M) e a ty Hk) as Hatt.
  destruct (delta_inst_atts_proof _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M d fuel sc C J A o r e a ty HS HA H Hrow Hatt) as [img [v [al [_ [_ [Hal Hav]]]]]].
  destruct (dic_read_parts En1_eq_dec Att1_eq_dec o J2 A2 Hread)
    as [fks [gs [_ [Hg [_ Esks]]]]].
  assert (Hgen : dic_att_gen Att1_eq_dec o y (a, v)
                 = inl ((inr (y, a), ty), (t_sk (inr (y, a)), dic_lift v))).
  { unfold dic_att_gen. cbn [fst snd]. rewrite g_sch, Hk. reflexivity. }
  pose proof (dcn_att_gens_mem En1_eq_dec Att1_eq_dec o _ gs Hg y r e al (a, v) _
                HyNL Hal (key_lookup_In _ _ _ _ Hav) Hgen) as Hin.
  apply (proj2 (talg_gen_mem_iff _ _ _ _)). exists ty. rewrite Esks.
  apply in_or_app. right. apply in_map_iff. eexists. split; [|exact Hin]. reflexivity.
Qed.

Lemma g_HNV : NV (talg_eqs A2).
Proof.
  destruct (dcn_read_eqs En1_eq_dec Att1_eq_dec o J2 A2 Hread) as [gs [Hg ->]].
  apply NV_app.
  - intros l r Hin. apply in_map_iff in Hin. destruct Hin as [[l0 r0] [E Hin]].
    injection E as <- <-. rewrite !dcn_nvt_lift.
    destruct (dic_delta_rows_talg _ _ _ _ _ _ _ _ _ _ _ _ M J A o H) as [_ Et]. rewrite Et in Hin.
    exact (g_NV l0 r0 Hin).
  - intros l r Hin. apply in_map_iff in Hin. destruct Hin as [g [Eg Hin]].
    destruct (dic_att_gens_in En1_eq_dec Att1_eq_dec o _ gs Hg g Hin)
      as [i [r1 [en [al [p [_ [Hal [Hp Hgen]]]]]]]].
    destruct p as [a v]. unfold dic_att_gen in Hgen. cbn [fst snd] in Hgen.
    destruct (key_lookup Att1_eq_dec a _) as [[e0 ty]|]; [|discriminate Hgen].
    injection Hgen as <-. cbn in Eg. injection Eg as <- <-.
    split; [reflexivity|]. rewrite dcn_nvt_lift.
    exact (proj2 (g_atts r1 al a v Hal Hp)).
Qed.
End Read.
End Gen.

(* ------------------------------------------------------------------ *)
(* The statement.                                                      *)
(* ------------------------------------------------------------------ *)

Lemma delta_comp_nested_finishes_proof : delta_comp_nested_finishes.
Proof.
  unfold delta_comp_nested_finishes.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I J A M1 M2 M o o2 Cls
    java_tys1 obj_test1 fk_var1 java_tys2 obj_test2 fk_var2
    HS HA HC HEI HPT HOV HD HD2 WF1 WF2 SCH.
  unfold saturate_inst in HS.
  destruct (dic_compose_equals V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec M1 M2 M HC) as [_ [SMF1 [SMA1 _]]].
  destruct SCH as [_ [SMF2 _]].
  destruct (g_read V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              java_tys2 obj_test2 fk_var2 d fuel (inst_sch I) (inst_collage I)
              J A M2 o2 HS HD2 WF2 SMF2) as [J2 [A2 Hread]].
  pose proof (g_HFK V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              J A M2 o2 HD2 J2 A2 Hread) as HFK.
  pose proof (g_HGEN V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              d fuel (inst_sch I) (inst_collage I) J A M2 o2 HS HA HD2 J2 A2 Hread) as HGEN.
  pose proof (g_HREP En2_eq_dec Att2_eq_dec o2 J2 A2 Hread) as HREP.
  pose proof (dic_A2_HRT En2_eq_dec Fk2_eq_dec Att2_eq_dec o2 J2 A2 Hread
                (talg_gen_eq_dec Att3_eq_dec Sk_eq_dec)) as HRT.
  pose proof (g_HNV V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              J A M2 o2 HD2 J2 A2 Hread) as HNV.
  assert (W1 : forall en, In en (sch_ens (map_src M1)) ->
                 exists en2, map_en_img En1_eq_dec M1 en = Some en2).
  { intros en Hen. destruct WF1 as (_ & _ & _ & _ & _ & _ & W7 & _).
    exact (dcn_has_key_assoc En1_eq_dec _ _ (W7 en Hen)). }
  pose proof (dcn_HF En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec java_tys1 obj_test1
                fk_var1 M1 WF1 (map_src M2) SMF1 HPT) as HF.
  pose proof (dcn_A1 En1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec java_tys1
                obj_test1 fk_var1 M1 WF1 (map_src M2) SMF1 SMA1) as A1.
  destruct (f2_finishes V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (delta_row En2)
              (talg_gen Sk Att3) Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              (delta_row_eq_dec En2_eq_dec) (talg_gen_eq_dec Att3_eq_dec Sk_eq_dec)
              Obj_eq_dec (map_src M2) J2 A2 HFK HGEN HREP HRT M1 W1 HF A1 HNV)
    as [o12 Ho12].
  exists J2, A2, o12. split; [exact Hread|exact Ho12].
Qed.
