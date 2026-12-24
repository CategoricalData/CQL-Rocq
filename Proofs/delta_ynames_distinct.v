(* Proofs for piece delta-ynames-distinct. Statements: Spec/delta_ynames_distinct.v.
   Proved: delta_ynames_distinct_prep_proof, delta_ynames_distinct_proof.
   Row ids of a saturation are distinct: Proofs.base_saturate_correct.sat_x. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_term_type Spec.pi_repr Spec.delta_inst Spec.pi_inst
  Spec.delta_ynames_distinct.
From CqlCoq Require Proofs.base_saturate_correct Proofs.pi_inst.
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* List facts.                                                         *)
(* ------------------------------------------------------------------ *)

Lemma dyd_nodup_map_inj {A B : Type} (g : A -> B) (l : list A) :
  (forall x y, g x = g y -> x = y) -> NoDup l -> NoDup (map g l).
Proof. exact (Proofs.pi_inst.nodup_map_inj g l). Qed.

Lemma dyd_ndfm {A B C : Type} (k : B -> C) (f : A -> list B) (l : list A) :
  NoDup l ->
  (forall a, In a l -> NoDup (map k (f a))) ->
  (forall a a' b b', In a l -> In a' l -> In b (f a) -> In b' (f a') ->
     k b = k b' -> a = a') ->
  NoDup (map k (flat_map f l)).
Proof.
  induction l as [|a l IH]; intros Hl Hf Hd; cbn [flat_map map].
  - constructor.
  - rewrite map_app. apply NoDup_app.
    + apply Hf. left. reflexivity.
    + apply IH.
      * inversion Hl; subst. assumption.
      * intros a0 Ha0. apply Hf. right. exact Ha0.
      * intros a0 a' b b' Ha0 Ha' Hb Hb' E.
        apply (Hd a0 a' b b' (or_intror Ha0) (or_intror Ha') Hb Hb' E).
    + intros x Hx Hx2.
      apply in_map_iff in Hx. destruct Hx as (b & <- & Hb).
      apply in_map_iff in Hx2. destruct Hx2 as (b' & Heq & Hb').
      apply in_flat_map in Hb'. destruct Hb' as (a' & Ha' & Hb').
      assert (E : a = a').
      { apply (Hd a a' b b' (or_introl eq_refl) (or_intror Ha') Hb Hb').
        symmetry. exact Heq. }
      subst a'. inversion Hl; subst. contradiction.
Qed.

Lemma dyd_first_keys_nodup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) : NoDup (map fst (first_keys dec l)).
Proof.
  induction l as [|[k v] l IH]; cbn [first_keys map fst]; [constructor|].
  constructor.
  - intro H. apply in_map_iff in H. destruct H as ([k' v'] & E & I). cbn in E. subst k'.
    apply filter_In in I. destruct I as [_ I]. cbn in I.
    destruct (dec k k) as [_|n]; [discriminate|contradiction].
  - apply Proofs.pi_inst.nodup_filter_fst. exact IH.
Qed.

Lemma dyd_atts_from_nodup {V Ty En Sym Fk Att Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (sc : schema V Ty En Sym Fk Att Obj) (en : En) :
  NoDup (map fst (atts_from En_eq_dec Att_eq_dec sc en)).
Proof.
  unfold atts_from. rewrite map_map.
  exact (Proofs.pi_inst.nodup_filter_fst _ _ (dyd_first_keys_nodup Att_eq_dec _)).
Qed.

(* ------------------------------------------------------------------ *)
(* Saturation: row ids are distinct, so a row has one entity.          *)
(* ------------------------------------------------------------------ *)

Lemma dyd_map_fst_inj {A B : Type} (l : list (A * B)) :
  NoDup (map fst l) -> forall a b, In a l -> In b l -> fst a = fst b -> a = b.
Proof.
  induction l as [|c l IH]; intros H a b Ha Hb E; [destruct Ha|].
  cbn [map] in H. inversion H; subst.
  destruct Ha as [<-|Ha]; destruct Hb as [<-|Hb].
  - reflexivity.
  - exfalso. apply H2. rewrite E. apply in_map. exact Hb.
  - exfalso. apply H2. rewrite <- E. apply in_map. exact Ha.
  - apply IH; assumption.
Qed.

Section Sat.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).

Lemma dyd_sat_en_in (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (en : En) (x : nat) :
  In x (sat_en En_eq_dec T en) ->
  exists e, In (x, (en, e)) (sat_rows T).
Proof.
  unfold sat_en, rows_of. intro H.
  apply in_map_iff in H. destruct H as (r & Hr & I). apply in_map_iff in I.
  destruct I as (r' & Hr' & I'). apply filter_In in I'. destruct I' as [I1 I2].
  subst r. cbn in Hr. cbn in I2. destruct r' as [x' [en' e']]. cbn in *.
  destruct (En_eq_dec en' en) as [E|N]; [|discriminate].
  subst en'. inversion Hr; subst. exists e'. exact I1.
Qed.

Lemma dyd_sat_en_unique (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (en en' : En) (x : nat) :
  NoDup (map fst (sat_rows T)) ->
  In x (sat_en En_eq_dec T en) -> In x (sat_en En_eq_dec T en') -> en = en'.
Proof.
  intros ND H1 H2.
  destruct (dyd_sat_en_in T en x H1) as [e I1].
  destruct (dyd_sat_en_in T en' x H2) as [e' I2].
  pose proof (dyd_map_fst_inj _ ND _ _ I1 I2 eq_refl) as E.
  inversion E; reflexivity.
Qed.

Lemma dyd_sat_en_nodup (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (en : En) :
  NoDup (map fst (sat_rows T)) -> NoDup (sat_en En_eq_dec T en).
Proof.
  intro ND. unfold sat_en, rows_of. rewrite map_map.
  exact (Proofs.pi_inst.nodup_filter_fst _ _ ND).
Qed.
End Sat.

(* Row ids of y(t)'s tables are distinct. *)
Lemma dyd_repr_nodup {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
  (fuel : nat) (S : schema V Ty En Sym Fk Att Obj) (g : Gen) (en : En)
  (YT : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  repr_tables En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en = rr_ok YT ->
  NoDup (map fst (sat_rows YT)).
Proof.
  unfold repr_tables.
  destruct (in_dec En_eq_dec en (sch_ens S)) as [_|_]; [|intro H; discriminate H].
  destruct (saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (repr_pres S g en))
    as [T|w] eqn:HS; intro H; [|discriminate H].
  injection H as <-.
  destruct (Proofs.base_saturate_correct.sat_x En_eq_dec Fk_eq_dec Gen_eq_dec
    (inst_sch (repr_pres S g en)) (fun _ _ => True) (fun _ _ _ _ _ _ => I)
    d fuel (inst_collage (repr_pres S g en)) T (fun _ _ _ => I) HS) as (ND & _ & _).
  exact ND.
Qed.

(* ------------------------------------------------------------------ *)
(* The labelled nulls: talg_gens.                                      *)
(* ------------------------------------------------------------------ *)

Lemma dyd_talg_gens_nodup {V Ty En Sym Fk Att Gen Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Empty_set, {x = y} + {x <> y})
  (sc : schema V Ty En Sym Fk Att Obj)
  (C : collage V Ty En Sym Fk Att Gen Empty_set Obj)
  (T : sat_tables V Ty En Sym Fk Att Gen Empty_set Obj) :
  NoDup (sch_ens sc) -> NoDup (map fst (sat_rows T)) ->
  NoDup (map fst (talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T)).
Proof.
  intros Hens ND. unfold talg_gens.
  assert (Hnil : first_keys Sk_eq_dec (col_sks C) = []).
  { destruct (first_keys Sk_eq_dec (col_sks C)) as [|[e ty] l]; [reflexivity|destruct e]. }
  rewrite Hnil. cbn [map app].
  apply (dyd_ndfm fst _ _ Hens).
  - intros en Hen.
    apply (dyd_ndfm fst _ _ (dyd_sat_en_nodup En_eq_dec T en ND)).
    + intros x Hx. rewrite map_map.
      pose proof (dyd_nodup_map_inj
        (fun a : Att => @inr Empty_set (nat * Att) (x, a)) _
        (fun a a' E => ltac:(inversion E; reflexivity))
        (dyd_atts_from_nodup En_eq_dec Att_eq_dec sc en)) as Hn.
      rewrite map_map in Hn. exact Hn.
    + intros x x' b b' Hx Hx' Hb Hb' E.
      apply in_map_iff in Hb. destruct Hb as (p & <- & _).
      apply in_map_iff in Hb'. destruct Hb' as (p' & <- & _).
      cbn in E. inversion E; reflexivity.
  - intros en en' b b' Hen Hen' Hb Hb' E.
    apply in_flat_map in Hb. destruct Hb as (x & Hx & Hb).
    apply in_flat_map in Hb'. destruct Hb' as (x' & Hx' & Hb').
    apply in_map_iff in Hb. destruct Hb as (p & <- & _).
    apply in_map_iff in Hb'. destruct Hb' as (p' & <- & _).
    cbn in E. inversion E; subst.
    exact (dyd_sat_en_unique En_eq_dec T en en' x' ND Hx Hx').
Qed.

(* ------------------------------------------------------------------ *)
(* The generators: delta_rows.                                         *)
(* ------------------------------------------------------------------ *)

Section Rows.
Context (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).

Lemma dyd_dl_map_rows :
  NoDup (map fst (sat_rows J)) ->
  forall ens lss,
  dl_map (fun en => dl_bind (delta_en V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                              En1_eq_dec En2_eq_dec M J en)
                (fun rs => dl_ok (map (fun r => (r, en)) rs))) ens = dl_ok lss ->
  NoDup ens ->
  NoDup (map fst (concat lss))
  /\ (forall p, In p (concat lss) -> In (snd p) ens /\ fst (fst p) = snd p).
Proof.
  intro ND.
  induction ens as [|e ens IH]; intros lss H Hn; cbn in H.
  - injection H as <-. cbn. split; [constructor|intros p []].
  - destruct (dl_bind _ _) as [b|w] eqn:Hb; [|discriminate].
    destruct (dl_map _ ens) as [lss'|w] eqn:Hm; [|discriminate].
    injection H as <-. cbn [concat].
    inversion Hn as [|? ? Hnotin Hnd]; subst.
    destruct (IH lss' eq_refl Hnd) as [IH1 IH2].
    unfold delta_en, dl_bind in Hb.
    destruct (Spec.base_mapping.map_en_img En1_eq_dec M e) as [en2|] eqn:He;
      [|discriminate].
    injection Hb as <-.
    split.
    + rewrite map_app. apply NoDup_app.
      * rewrite !map_map. cbn [fst].
        pose proof (dyd_nodup_map_inj (fun x : nat => (e, x)) _
          (fun a a' E => ltac:(inversion E; reflexivity))
          (dyd_sat_en_nodup En2_eq_dec J en2 ND)) as Hn2.
        exact Hn2.
      * exact IH1.
      * intros r Hr Hr2.
        rewrite !map_map in Hr. apply in_map_iff in Hr. destruct Hr as (x & <- & _).
        apply in_map_iff in Hr2. destruct Hr2 as (p & E & Hp).
        destruct (IH2 p Hp) as [Hs Hf]. rewrite E in Hf. cbn in Hf. subst.
        exact (Hnotin Hs).
    + intros p Hp. apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
      * apply in_map_iff in Hp. destruct Hp as (r & <- & Hr).
        apply in_map_iff in Hr. destruct Hr as (x & <- & _).
        cbn. split; [left; reflexivity|reflexivity].
      * destruct (IH2 p Hp) as [A B]. split; [right; exact A|exact B].
Qed.

Lemma dyd_delta_rows_nodup (rows : list (delta_row En1 * En1)) :
  NoDup (map fst (sat_rows J)) ->
  NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
  delta_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    En1_eq_dec En2_eq_dec M J = dl_ok rows ->
  NoDup (map fst rows).
Proof.
  intros ND Hn H. unfold delta_rows, dl_bind in H.
  destruct (dl_map _ _) as [ls|w] eqn:Hl; [|discriminate].
  injection H as <-.
  exact (proj1 (dyd_dl_map_rows ND _ _ Hl Hn)).
Qed.
End Rows.

(* ------------------------------------------------------------------ *)
(* The pi_prep form.                                                   *)
(* ------------------------------------------------------------------ *)

Lemma delta_ynames_distinct_prep_proof : delta_ynames_distinct_prep.
Proof.
  unfold delta_ynames_distinct_prep.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Obj_eq_dec dY fuel size M t YT DO pl H HS HT.
  unfold Spec.pi_inst.pi_prep in H. cbv zeta in H.
  destruct (repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
              (map_dst M) tt t) as [YT0|w] eqn:HR; [|discriminate H].
  destruct (talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              Spec.pi_inst.pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec (map_dst M)
              (inst_collage (repr_pres (map_dst M) tt t)) YT0) as [YA|w] eqn:HA;
    [|discriminate H].
  destruct (Spec.delta_inst.delta_inst _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec
              M YT0 YA) as [DO0|w] eqn:HD; [|discriminate H].
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pl0 & Hpl & Hf).
  cbv beta in Hf. injection Hf as E1 E2 E3. subst YT0 DO0 pl0.
  assert (ND : NoDup (map fst (sat_rows YT))).
  { exact (dyd_repr_nodup En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
             (map_dst M) tt t YT HR). }
  (* the labelled nulls *)
  assert (Hsks : inst_sks (dlo_pres DO) = talg_sks YA).
  { unfold Spec.delta_inst.delta_inst, dl_bind in HD.
    destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M YT) as [rows|w]; [|discriminate].
    destruct (dl_map _ rows) as [data|w]; [|discriminate].
    destruct (dl_map _ (talg_eqs YA)) as [e1|w]; [|discriminate].
    destruct (dl_map _ (talg_sks YA)) as [e2|w]; [|discriminate].
    injection HD as <-. reflexivity. }
  assert (Hgens : exists rows,
            delta_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
              En1_eq_dec En2_eq_dec M YT = dl_ok rows
            /\ inst_gens (dlo_pres DO) = rows).
  { unfold Spec.delta_inst.delta_inst, dl_bind in HD.
    destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M YT) as [rows|w] eqn:HR2; [|discriminate].
    destruct (dl_map _ rows) as [data|w]; [|discriminate].
    destruct (dl_map _ (talg_eqs YA)) as [e1|w]; [|discriminate].
    destruct (dl_map _ (talg_sks YA)) as [e2|w]; [|discriminate].
    injection HD as <-. exists rows. split; reflexivity. }
  assert (Hnames : NoDup (map fst (inst_sks (dlo_pres DO)))).
  { rewrite Hsks.
    unfold talg_of in HA.
    destruct (talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec YT (col_eqs (inst_collage (repr_pres (map_dst M) tt t)))) as [e1|w]; [|discriminate].
    destruct (talg_sch_eqs V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec YT (sch_eqs (map_dst M))) as [e2|w]; [|discriminate].
    injection HA as <-. cbn [talg_sks].
    exact (dyd_talg_gens_nodup En2_eq_dec Att2_eq_dec empty_set_eq_dec _ _ _ HT ND). }
  refine (conj _ (conj Hnames _)).
  - destruct Hgens as (rows & Hr & Hg). rewrite Hg.
    exact (dyd_delta_rows_nodup V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
             En1_eq_dec En2_eq_dec M YT rows ND HS Hr).
  - unfold Spec.pi_inst.pi_free.
    apply Proofs.pi_inst.nodup_filter_fst.
    assert (Hk : map fst pl = map fst (inst_sks (dlo_pres DO))).
    { unfold Spec.pi_inst.pi_plan in Hpl.
      refine (Proofs.pi_inst.pi_map_key _ fst fst _ _ _ Hpl).
      intros a b Hab. cbv beta in Hab.
      destruct (Proofs.pi_inst.pib_inv _ _ _ Hab) as (r & _ & Hr). cbv beta in Hr.
      injection Hr as <-. reflexivity. }
    rewrite Hk. exact Hnames.
Qed.

(* ------------------------------------------------------------------ *)
(* The pi_inst form.                                                   *)
(* ------------------------------------------------------------------ *)

Lemma delta_ynames_distinct_proof : delta_ynames_distinct.
Proof.
  unfold delta_ynames_distinct.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P
    H HS HT HP.
  unfold Spec.pi_inst.pi_inst in H.
  destruct (saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HSat; [|cbn in H; discriminate H].
  cbn zeta in H. unfold Spec.pi_inst.pi_of_tables in H.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
  injection H6 as Ho. subst o. cbn [Spec.pi_inst.po_parts] in HP.
  destruct (Proofs.pi_inst.pi_map_in _ _ _ Hparts P HP) as (tp & Htp & Hpo).
  destruct (Proofs.pi_inst.pi_map_in _ _ _ Hpres tp Htp) as (t & _ & Hpr).
  cbv beta in Hpr.
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hpr) as (pr & Hprep & Hpr2). cbv beta in Hpr2.
  injection Hpr2 as <-.
  destruct pr as (YT & DO & pl). cbn [fst snd] in Hpo.
  unfold Spec.pi_inst.pi_part_of in Hpo. cbv beta zeta in Hpo. cbn [fst snd] in Hpo.
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hpo) as (ncs & _ & Hn). cbv beta zeta in Hn.
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hn) as (es & _ & He). cbv beta zeta in He.
  injection He as <-. cbn [Spec.pi_inst.pp_delta Spec.pi_inst.pp_plan].
  exact (delta_ynames_distinct_prep_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
           Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t YT DO pl
           Hprep HS HT).
Qed.

Print Assumptions delta_ynames_distinct_prep_proof.
Print Assumptions delta_ynames_distinct_proof.
