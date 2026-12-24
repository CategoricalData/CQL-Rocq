(* Helper proofs for piece pi-universal-nodup. Statement:
   Spec/pi_universal_nodup.v. The theorem itself is proved in
   Proofs/pi_universal_nodup.v, from the steps of
   Proofs/pi_universal_nodup_iface.v. Nothing is admitted or assumed.

   What is proved here (all Qed, closed under the global context):
     - claim (2) of pun_bijection in the reading of
       Spec/pi_universal_nodup.v (pic_eq):
       pun_claim2_pic, via pun_eqI_pic (pu_eqI with po_declared o gives
       pic_eq, by pi_declared_accepted_proof), pun_nsame_gen_lookup,
       pun_nsame_flat_sks and pun_same_flat_gens. Needs neither hom
       validity.
     - the labelled-null half of claim (3): pun_claim3_sks (equal h^b
       give pic_eq values on every labelled null of J), via
       pun_J_sk_in_D (a null s of J is a null inl s of Delta_M(J)).
     - pun_claim2: the same claim (2) in pi_universal.v's older reading
       (pu_hom_same / pu_flat_same_tf with pu_eqI); kept as a helper.
     - helpers: pun_repr_on, pun_ent_on, pun_flat_gen_sorted,
       pun_flat_sk_att_sorted, pun_D_inl_key, pun_same_gen_lookup,
       pun_same_flat_gens (takes the gen-lookup agreement directly),
       pun_same_flat_sks, pun_gen_imgs_keys, pun_cand_gens_keys,
       pun_refl_of_sort, pun_tf_keys, pun_tf_gen_sorted, pun_part_in,
       pun_tf_sk_keys, pun_tf_sk_sorted. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.pi_universal_nodup.
From CqlCoq Require Spec.pi_inst Spec.base_transform Proofs.pi_inst
  Spec.pi_inst_complete Proofs.pi_declared_accepted
  Spec.base_term Spec.base_collage Spec.base_decide Spec.base_decide_sound
  Spec.base_decide_cong Spec.base_saturate Spec.base_saturate_correct
  Spec.base_instance Spec.declare_monotone Spec.pi_universal
  Proofs.base_saturate Proofs.base_saturate_correct Proofs.declare_monotone
  Proofs.pi_universal Proofs.pi_fk_path_comp_reduce Proofs.pi_rows_tf_valid
  Proofs.base_term_type Proofs.pi_fk_path_comp_want Proofs.pi_parts_by_prep
  Proofs.pi_functor Proofs.pi_img_sorted Proofs.pi_fk_sound
  Proofs.delta_functor Spec.base_talg Spec.delta_inst Proofs.sd_base.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* Target, once the pieces above are proved:
   pi_universal_nodup_proof: pi_universal_nodup, closed by Qed. *)

(* A generator-image map that ends in pi_ok keeps the keys of the
   assignment, in order. *)
Lemma pun_gen_imgs_keys {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
  IT a gens :
  Spec.pi_inst.pi_gen_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls IT a
    = @Spec.pi_inst.pi_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ gens ->
  map fst gens = map fst a.
Proof.
  unfold Spec.pi_inst.pi_gen_imgs. intro H.
  refine (Proofs.pi_inst.pi_map_key _ fst fst a gens _ H).
  intros [r i] [r' u] Hf. cbn [fst snd] in *.
  destruct (Spec.base_saturate.sat_repr IT i); [|discriminate Hf].
  injection Hf as <- _. reflexivity.
Qed.

(* The generators of a candidate transform have the assignment's keys. *)
Lemma pun_cand_gens_keys {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
  En1_eq_dec Att2_eq_dec t D IP IT pl a ch T :
  Spec.pi_inst.pi_candidate V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    En1_eq_dec Att2_eq_dec t D IP IT pl a ch
    = @Spec.pi_inst.pi_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ T ->
  map fst (Spec.base_transform.tf_gens T) = map fst a.
Proof.
  unfold Spec.pi_inst.pi_candidate. intro H.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (gens & Hg & H1). cbv beta in H1.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (sks & _ & H2). cbv beta in H2.
  injection H2 as <-. cbn [Spec.base_transform.tf_gens].
  exact (pun_gen_imgs_keys IT a gens Hg).
Qed.


(* ------------------------------------------------------------------ *)
(* F1: an entity-sorted term of a collage uses only the collage's      *)
(* generators, and no labelled null.                                   *)
(* ------------------------------------------------------------------ *)

Lemma pun_ent_on {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (X : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj) :
  forall (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) e,
    Spec.base_decide_cong.kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (Spec.base_collage.kb_syms_of X) [] t = Some (inr e) ->
    Proofs.pi_universal.pu_tm_on
      (fun g => exists en, In (g, en) (Spec.base_collage.col_gens X))
      (fun _ => False) t.
Proof.
  intro t. induction t as [x|f args|a u IH|k u IH|g|s|ob ty]; intros e H;
    destruct (Proofs.base_saturate_correct.ks_inr_shape V Ty En Sym Fk Att Gen Sk Obj
                Vd Tyd Symd Fkd Attd Gend Skd Objd End X [] _ e H)
      as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)]];
    try discriminate Ht.
  - cbn in Hx. discriminate Hx.
  - injection Ht as -> ->. cbn [Proofs.pi_universal.pu_tm_on]. exact (IH e1 Hu).
  - injection Ht as ->. cbn [Proofs.pi_universal.pu_tm_on].
    eapply Proofs.base_saturate_correct.sl_in in Hg.
    unfold Spec.base_collage.kb_gen_entries in Hg.
    apply in_map_iff in Hg. destruct Hg as ([g0 en0] & E & Hin).
    cbn [fst snd] in E. injection E as -> _. exists en0. exact Hin.
Qed.

(* F1 for a saturated instance: every representative uses only the
   instance's generators and no labelled null. *)
Lemma pun_repr_on {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
           (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (JP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (JT : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  Spec.pi_universal.pu_decider_right java_tys obj_test Vd Tyd Symd Fkd Attd
    Gend Skd Objd End d ->
  Spec.base_saturate.saturate_inst End Fkd Gend d fuel JP
    = Spec.base_saturate.run_ok JT ->
  forall x u, Spec.base_saturate.sat_repr JT x = Some u ->
    Proofs.pi_universal.pu_tm_on
      (fun g => exists en, In (g, en) (Spec.base_instance.inst_gens JP))
      (fun _ => False) u.
Proof.
  intros Hdr Hs x u Hx.
  assert (Hs0 := Hs).
  unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in Hs.
  destruct (Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch JP)
              (Spec.base_collage.inst_collage JP)) as [Z|w'] eqn:HZ;
    [|discriminate Hs].
  destruct (d fuel Z) as [q|why] eqn:Hd; [|discriminate Hs].
  assert (Hright := Hdr fuel Z q [] Hd (fun p (H : In p []) => match H with end)).
  rewrite Proofs.declare_monotone.declare_monotone_nil_proof in Hright.
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof V Ty En Sym Fk
    Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End d fuel JP Z q JT
    HZ Hd Hright Hs0) as (_ & Hrep & _).
  unfold Spec.base_saturate.sat_repr in Hx.
  destruct (Spec.base_saturate.key_lookup PeanoNat.Nat.eq_dec x
              (Spec.base_saturate.sat_rows JT)) as [[en t]|] eqn:Hk;
    [|discriminate Hx].
  injection Hx as <-.
  apply Proofs.base_saturate.key_lookup_in in Hk.
  specialize (Hrep _ _ _ Hk).
  exact (pun_ent_on Vd Tyd Symd Fkd Attd Gend Skd Objd End
           (Spec.base_collage.inst_collage JP) t en Hrep).
Qed.

(* ------------------------------------------------------------------ *)
(* Reflexivity from a sort.                                            *)
(* ------------------------------------------------------------------ *)

Lemma pun_refl_of_sort {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty)) (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) s :
  Spec.pi_universal.pu_sort_with java_tys obj_test Vd Tyd Symd Fkd Attd Gend
    Skd Objd End P js u = Some s ->
  Spec.pi_universal.pu_eq_with java_tys obj_test Vd Tyd Symd Fkd Attd Gend
    Skd Objd End P js u u.
Proof.
  intro H. unfold Spec.pi_universal.pu_eq_with.
  eapply Spec.base_decide_sound.pv_refl with (s := s).
  - intros x s' Hx. destruct Hx.
  - unfold Spec.pi_universal.pu_sort_with in H.
    refine (Proofs.declare_monotone.declare_monotone_th_with_sort_proof V Ty En Sym
      Fk Att Gen Sk Obj Cls java_tys obj_test Vd Tyd Symd Fkd Attd Gend Skd Objd
      End P js js [u] [u; u] [] u s _ H).
    intros a Ha. unfold Spec.declare_monotone.dm_declared,
      Spec.pi_universal.pu_term_values in Ha |- *.
    apply in_app_iff in Ha. apply in_app_iff.
    destruct Ha as [Ha|Ha]; [left; exact Ha|right].
    apply filter_In in Ha. apply filter_In. destruct Ha as [Ha1 Ha2].
    split; [|exact Ha2]. cbn [flat_map] in Ha1 |- *.
    rewrite app_nil_r in Ha1. apply in_app_iff. left. exact Ha1.
Qed.

(* ------------------------------------------------------------------ *)
(* Facts about Pi_M(I)'s rows, in pu_setting_pi.                       *)
(* ------------------------------------------------------------------ *)

Section PiRows.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type.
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
Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
Variable fk_var : V.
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
Local Abbreviation GENS P := (Spec.base_instance.inst_gens
    (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))).
Local Abbreviation SETTING := (Spec.pi_universal.pu_setting_pi java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o).
Local Abbreviation sortI := (Spec.pi_universal.pu_sortI java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec IP o).
Local Abbreviation eqI := (Spec.pi_universal.pu_eqI java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec IP o).

(* A row's transform has the generators of D(y t) as its keys. *)
Lemma pun_tf_keys (P : PART) (alpha : ELEM) :
  PI = Spec.pi_inst.pi_ok o -> In P (Spec.pi_inst.po_parts o) ->
  In alpha (Spec.pi_inst.pp_elems P) ->
  map fst (Spec.base_transform.tf_gens (Spec.pi_inst.pe_tf alpha))
  = map fst (GENS P).
Proof.
  intros H HP Ha. pose proof H as H0.
  apply Proofs.pi_inst.part_inv in H. destruct H as (IT & HS0 & Hp).
  destruct (Hp P HP) as (t & YT & DO & pl & vs & ncs & YA & HD & HPd & HPe & _ & HE).
  destruct (Proofs.pi_inst.elems_inv HE alpha Ha) as (a' & ch & T & Hin & HC & _ & Ea).
  transitivity (map fst (Spec.pi_inst.pe_assign alpha)).
  - rewrite Ea. cbn [Spec.pi_inst.pe_assign Spec.pi_inst.pe_tf].
    eapply pun_cand_gens_keys. exact HC.
  - eapply Proofs.pi_fk_path_comp_reduce.pfc_elem_keys; eassumption.
Qed.

(* F2 at a row: an image under a row's transform has an entity sort. *)
Lemma pun_tf_gen_sorted (P : PART) (alpha : ELEM) k u :
  SETTING -> In P (Spec.pi_inst.po_parts o) ->
  In alpha (Spec.pi_inst.pp_elems P) ->
  Spec.base_transform.tf_gen_img (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
    (Spec.pi_inst.pe_tf alpha) k = Some u ->
  exists en, Spec.base_term_type.maps_to (GENS P) k en /\ sortI u = Some (inr en).
Proof.
  intros Hset HP Ha Hk.
  assert (Hpi : PI = Spec.pi_inst.pi_ok o)
    by (destruct Hset as (_&_&_&_&_&_&_&_&_&Hpi); exact Hpi).
  assert (Hin : In k (map fst (GENS P))).
  { rewrite <- (pun_tf_keys P alpha Hpi HP Ha).
    unfold Spec.base_transform.tf_gen_img in Hk.
    apply Proofs.base_term_type.lk_some in Hk.
    apply Proofs.base_term_type.maps_to_in in Hk.
    apply in_map_iff. exists (k, u). split; [reflexivity|exact Hk]. }
  apply in_map_iff in Hin. destruct Hin as ([k' en0] & Ek & Hin).
  cbn [fst] in Ek. subst k'.
  destruct (Proofs.base_term_type.has_key_lookup
              (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (GENS P) k
              (ex_intro _ en0 Hin)) as [en Hen].
  apply Proofs.base_term_type.lk_some in Hen.
  exists en. split; [exact Hen|].
  destruct (Proofs.pi_rows_tf_valid.pi_rows_tf_valid_proof V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec
              Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY
              fuel size M IP o P alpha Hset HP Ha) as (_ & _ & Hg & _).
  destruct (Hg k en Hen) as (u' & Hu' & Hs).
  change (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
    with (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) in Hu'.
  rewrite Hk in Hu'. injection Hu' as <-. exact Hs.
Qed.

Local Abbreviation hom := (Spec.pi_universal.pu_hom En2 GenJ SkJ
    (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)).
Local Abbreviation tabJ :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
Local Abbreviation flat_gen := (Spec.pi_universal.pu_flat_gen En1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec).

(* The part found by pu_part is a part of the answer. *)
Lemma pun_part_in t (P : PART) :
  Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
  In P (Spec.pi_inst.po_parts o).
Proof.
  unfold Spec.pi_universal.pu_part. intro H.
  apply Proofs.base_saturate.key_lookup_in in H.
  apply in_map_iff in H. destruct H as (q & Eq & Hq).
  injection Eq as _ <-. exact Hq.
Qed.

(* F2: a generator image of h^b has an entity sort in I. *)
Lemma pun_flat_gen_sorted (h : hom) (JT : tabJ) r u :
  SETTING -> flat_gen o h JT r = Spec.pi_universal.pu_ok u ->
  exists en, sortI u = Some (inr en).
Proof.
  intros Hset H. unfold Spec.pi_universal.pu_flat_gen in H.
  apply Proofs.pi_universal.pu_bind_ok_inv in H. destruct H as (a & _ & H).
  destruct (Spec.pi_universal.pu_part En2_eq_dec o (fst a)) as [P|] eqn:HP;
    [|discriminate H].
  destruct (nth_error (Spec.pi_inst.pp_elems P) (snd a)) as [alpha|] eqn:Ha;
    [|discriminate H].
  match type of H with
  | context [match ?x with Some _ => _ | None => _ end] => destruct x as [xg|]
  end; [|discriminate H].
  match type of H with
  | context [match ?x with Some _ => _ | None => _ end] => destruct x as [u'|] eqn:Hk
  end; [|discriminate H].
  injection H as <-.
  destruct (pun_tf_gen_sorted P alpha _ u' Hset (pun_part_in _ P HP)
              (nth_error_In _ _ Ha) Hk) as (en & _ & Hs).
  exists en. exact Hs.
Qed.

Local Abbreviation presJ :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
Local Abbreviation presD :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
       (Spec.base_talg.talg_gen SkJ Att2) Obj).
Local Abbreviation flatJ := (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec).
Local Abbreviation sameJ := (Spec.pi_universal.pu_hom_same java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
    Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec).
Local Abbreviation decJ := (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
    (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)).

(* Two sameJ transforms agree on every generator of J. *)
Lemma pun_same_gen_lookup (JP : presJ) (h1 h2 : hom) :
  sameJ IP o JP h1 h2 ->
  forall g, (exists en, In (g, en) (Spec.base_instance.inst_gens JP)) ->
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h1)
    = Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h2).
Proof.
  intros [Hg _] g [en Hin].
  destruct (Proofs.base_term_type.has_key_lookup GenJ_eq_dec
              (Spec.base_instance.inst_gens JP) g (ex_intro _ en Hin)) as [t Ht].
  apply Proofs.base_term_type.lk_some in Ht.
  destruct (Hg g t Ht) as (r & H1 & H2). rewrite H1, H2. reflexivity.
Qed.

(* Claim (2) of pu_bijection, generators: equal h give provably equal
   generator images. *)
Lemma pun_same_flat_gens (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) (D : presD)
    (h1 h2 : hom) f1 f2 :
  SETTING ->
  Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    En2_eq_dec dJ ->
  Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec GenJ_eq_dec dJ fuelJ JP
    = Spec.base_saturate.run_ok JT ->
  (forall g, (exists en, In (g, en) (Spec.base_instance.inst_gens JP)) ->
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h1)
    = Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h2)) ->
  flatJ IP o JT D h1 = Spec.pi_universal.pu_ok f1 ->
  flatJ IP o JT D h2 = Spec.pi_universal.pu_ok f2 ->
  forall g en,
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens D) g en ->
    exists u1 u2,
      Spec.base_transform.tf_gen_img (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) f1 g = Some u1 /\
      Spec.base_transform.tf_gen_img (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) f2 g = Some u2 /\
      eqI u1 u2.
Proof.
  intros Hset HdJ HJT Hsame Hf1 Hf2 g en Hm.
  destruct (Proofs.pi_universal.pu_flat_gen_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT D h1 f1 g en Hf1 Hm)
    as (u1 & Hu1 & Hi1).
  destruct (Proofs.pi_universal.pu_flat_gen_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT D h2 f2 g en Hf2 Hm)
    as (u2 & Hu2 & Hi2).
  rewrite (Proofs.pi_universal.pu_flat_gen_ext_on En1_eq_dec En2_eq_dec
             Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h1 h2 JT g
             (fun g => exists en, In (g, en) (Spec.base_instance.inst_gens JP))
             Hsame
             (pun_repr_on java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                En2_eq_dec dJ fuelJ JP JT HdJ HJT (snd g)))
    in Hu1.
  rewrite Hu2 in Hu1. injection Hu1 as ->.
  exists u1, u1. split; [exact Hi1|]. split; [exact Hi2|].
  destruct (pun_flat_gen_sorted h2 JT g u1 Hset Hu2) as (en' & Hs).
  exact (pun_refl_of_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
           IP (Spec.pi_inst.po_declared o) u1 _ Hs).
Qed.

(* A row's transform has the labelled nulls of D(y t) as its null keys. *)
Lemma pun_tf_sk_keys (P : PART) (alpha : ELEM) :
  PI = Spec.pi_inst.pi_ok o -> In P (Spec.pi_inst.po_parts o) ->
  In alpha (Spec.pi_inst.pp_elems P) ->
  map fst (Spec.base_transform.tf_sks (Spec.pi_inst.pe_tf alpha))
  = map fst (Spec.base_instance.inst_sks
               (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))).
Proof.
  intros Hpi HP Ha.
  rewrite (Proofs.pi_fk_path_comp_want.pfw_alpha_keys V Ty Sym En1 Fk1 Att1 En2
             Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
             Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
             Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o
             P alpha Hpi HP Ha).
  destruct (Proofs.pi_parts_by_prep.pi_parts_by_prep_proof V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec
              Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel
              size M IP o Hpi) as [Hfix _].
  destruct (Proofs.pi_parts_by_prep.forall2_in_r _ _ _ Hfix P HP)
    as (t0 & _ & _ & Hprep).
  eapply Proofs.pi_functor.prep_plan_keys. exact Hprep.
Qed.

(* F3 at a row: a null image under a row's transform has a type sort. *)
Lemma pun_tf_sk_sorted (P : PART) (alpha : ELEM) k u :
  SETTING -> In P (Spec.pi_inst.po_parts o) ->
  In alpha (Spec.pi_inst.pp_elems P) ->
  Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
    (Spec.pi_inst.pe_tf alpha) k = Some u ->
  exists ty, sortI u = Some (inl ty).
Proof.
  intros Hset HP Ha Hk.
  destruct Hset as (_&_&_&_&_&Hsch&_&HdI&_&Hpi).
  assert (Hin : In k (map fst (Spec.base_instance.inst_sks
                  (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))))).
  { rewrite <- (pun_tf_sk_keys P alpha Hpi HP Ha).
    unfold Spec.base_transform.tf_sk_img in Hk.
    apply Proofs.base_term_type.lk_some in Hk.
    apply Proofs.base_term_type.maps_to_in in Hk.
    apply in_map_iff. exists (k, u). split; [reflexivity|exact Hk]. }
  apply in_map_iff in Hin. destruct Hin as ([k' ty] & Ek & Hin).
  cbn [fst] in Ek. subst k'.
  destruct (Proofs.pi_img_sorted.pi_img_sorted_proof V Ty Sym En1 Fk1 Att1 En2
              Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o
              P alpha k ty HdI Hsch Hpi HP Ha Hin) as (w & Hw & Hs).
  rewrite Hk in Hw. injection Hw as <-.
  exists ty. exact (Hs [u]).
Qed.

(* F3 for h^b: a null image of h^b at x.att has a type sort in I. *)
Lemma pun_flat_sk_att_sorted (h : hom) (JT : tabJ) x att u :
  SETTING ->
  Spec.pi_universal.pu_flat_sk En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
    SkJ_eq_dec o h JT (inr (x, att)) = Spec.pi_universal.pu_ok u ->
  exists ty, sortI u = Some (inl ty).
Proof.
  intros Hset H. cbn [Spec.pi_universal.pu_flat_sk] in H.
  apply Proofs.pi_universal.pu_bind_ok_inv in H. destruct H as (a & _ & H).
  destruct (Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
              a (Spec.pi_inst.po_atts o)) as [l|] eqn:Hl; [|discriminate H].
  destruct (Spec.base_saturate.key_lookup Att2_eq_dec att l) as [u'|] eqn:Hu;
    [|discriminate H].
  injection H as <-.
  (* u' is pi_att_one's value at some row alpha of some part P. *)
  assert (Hset0 := Hset).
  destruct Hset0 as (_&_&_&_&_&_&_&_&_&Hpi).
  destruct (Proofs.pi_fk_sound.pfs_inst_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o
              Hpi) as [_ Hat].
  unfold Spec.pi_inst.pi_att_table in Hat.
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hat) as (lsa & Hlsa & E). cbv beta in E.
  injection E as E. rewrite <- E in Hl. clear E.
  apply Proofs.base_saturate.key_lookup_in in Hl.
  apply in_concat in Hl. destruct Hl as (ls & Hls & Hal).
  destruct (Proofs.pi_inst.pi_map_in _ _ _ Hlsa ls Hls) as (P & HP & Hm).
  destruct (Proofs.pi_inst.pi_map_in _ _ _ Hm (a, l) Hal) as ([j alpha] & Hja & Hb).
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hb) as (vs & Hvs & E). cbv beta in E.
  injection E as _ <-.
  apply Proofs.base_saturate.key_lookup_in in Hu.
  destruct (Proofs.pi_inst.pi_map_in _ _ _ Hvs (att, u') Hu) as (p & _ & Hp).
  unfold Spec.pi_inst.pi_att_one in Hp. cbv zeta in Hp.
  match type of Hp with
  | context [match ?x with Some _ => _ | None => _ end] => destruct x as [xg|]
  end; [|discriminate Hp].
  match type of Hp with
  | context [match ?x with Some _ => _ | None => _ end] => destruct x as [v|] eqn:Hk
  end; [|discriminate Hp].
  injection Hp as _ <-.
  assert (Ha : In alpha (Spec.pi_inst.pp_elems P)).
  { clear -Hja. revert Hja. generalize 0.
    induction (Spec.pi_inst.pp_elems P) as [|b l' IH]; intros n H;
      cbn [Spec.pi_inst.pi_number] in H; [destruct H|].
    destruct H as [H|H]; [injection H as _ ->; left; reflexivity|].
    right. exact (IH (S n) H). }
  exact (pun_tf_sk_sorted P alpha _ v Hset HP Ha Hk).
Qed.

Local Abbreviation SETJ M dJ fuelJ JP JT JA DJ := (Spec.pi_universal.pu_setting_J
    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    M dJ fuelJ JP JT JA DJ).

(* A labelled null inl s of Delta_M(J) is a labelled null of J. *)
Lemma pun_D_inl_key M' (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ s ty :
  SETJ M' dJ fuelJ JP JT JA DJ ->
  In (inl s, ty) (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) ->
  In (s, ty) (Spec.base_instance.inst_sks JP).
Proof.
  intros (_&_&_&_&HTA&HDJ) Hin.
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDJ) as [_ Hs].
  rewrite Hs in Hin. clear Hs HDJ.
  unfold Spec.base_talg.talg_of in HTA.
  match type of HTA with
  | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x; try discriminate HTA
  end.
  match type of HTA with
  | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x; try discriminate HTA
  end.
  injection HTA as <-. cbn [Spec.base_talg.talg_sks] in Hin.
  apply Proofs.delta_functor.df_talg_gens_inl in Hin.
  unfold Spec.base_collage.inst_collage in Hin. cbn [Spec.base_collage.col_sks] in Hin.
  apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [|exact Hin].
  unfold Spec.base_collage.sch_collage in Hin. cbn in Hin. destruct Hin.
Qed.

(* Claim (2) of pu_bijection, labelled nulls. *)
Lemma pun_same_flat_sks M' (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ
    (h1 h2 : hom) f1 f2 :
  SETTING -> SETJ M' dJ fuelJ JP JT JA DJ ->
  sameJ IP o JP h1 h2 ->
  flatJ IP o JT (Spec.delta_inst.dlo_pres DJ) h1 = Spec.pi_universal.pu_ok f1 ->
  flatJ IP o JT (Spec.delta_inst.dlo_pres DJ) h2 = Spec.pi_universal.pu_ok f2 ->
  forall y ty,
    Spec.base_term_type.maps_to
      (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) y ty ->
    exists u1 u2,
      Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f1 y = Some u1 /\
      Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f2 y = Some u2 /\
      eqI u1 u2.
Proof.
  intros Hset HJ Hsame Hf1 Hf2 y ty Hm.
  destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h1 f1 y ty Hf1 Hm)
    as (u1 & Hu1 & Hi1).
  destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h2 f2 y ty Hf2 Hm)
    as (u2 & Hu2 & Hi2).
  exists u1, u2. split; [exact Hi1|]. split; [exact Hi2|].
  destruct y as [s|[x att]].
  - cbn [Spec.pi_universal.pu_flat_sk] in Hu1, Hu2.
    destruct (Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h1))
      as [v1|] eqn:E1; [|discriminate Hu1].
    destruct (Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h2))
      as [v2|] eqn:E2; [|discriminate Hu2].
    injection Hu1 as <-. injection Hu2 as <-.
    apply Proofs.base_term_type.maps_to_in in Hm.
    apply (pun_D_inl_key M' dJ fuelJ JP JT JA DJ s ty HJ) in Hm.
    destruct (Proofs.base_term_type.has_key_lookup SkJ_eq_dec
                (Spec.base_instance.inst_sks JP) s (ex_intro _ ty Hm)) as [ty' Ht].
    apply Proofs.base_term_type.lk_some in Ht.
    destruct Hsame as [_ Hs].
    destruct (Hs s ty' Ht) as (w1 & w2 & H1 & H2 & Heq).
    rewrite E1 in H1. rewrite E2 in H2.
    injection H1 as <-. injection H2 as <-. exact Heq.
  - destruct HJ as (_&_&HdJ&HJT&_).
    rewrite (Proofs.pi_universal.pu_flat_sk_att_ext_on En2_eq_dec Fk2_eq_dec
               Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h1 h2 JT x att
               (fun g => exists en, In (g, en) (Spec.base_instance.inst_gens JP))
               (pun_same_gen_lookup JP h1 h2 Hsame)
               (pun_repr_on java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                  En2_eq_dec dJ fuelJ JP JT HdJ HJT x))
      in Hu1.
    rewrite Hu2 in Hu1. injection Hu1 as ->.
    destruct (pun_flat_sk_att_sorted h2 JT x att u1 Hset Hu2) as (ty' & Hs).
    exact (pun_refl_of_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
             Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
             IP (Spec.pi_inst.po_declared o) u1 _ Hs).
Qed.

(* Claim (2) of pu_bijection: equal h give equal h^b. *)
Lemma pun_claim2 M' (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ :
  SETTING -> SETJ M' dJ fuelJ JP JT JA DJ ->
  forall (h1 h2 : hom) f1 f2,
    sameJ IP o JP h1 h2 ->
    flatJ IP o JT (Spec.delta_inst.dlo_pres DJ) h1 = Spec.pi_universal.pu_ok f1 ->
    flatJ IP o JT (Spec.delta_inst.dlo_pres DJ) h2 = Spec.pi_universal.pu_ok f2 ->
    Spec.pi_universal.pu_flat_same_tf java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP o (Spec.delta_inst.dlo_pres DJ) f1 f2.
Proof.
  intros Hset HJ h1 h2 f1 f2 Hsame Hf1 Hf2.
  unfold Spec.pi_universal.pu_flat_same_tf, Spec.pi_universal.pu_tf_same.
  split.
  - destruct HJ as (_&_&HdJ&HJT&_).
    exact (pun_same_flat_gens dJ fuelJ JP JT _ h1 h2 f1 f2 Hset HdJ HJT
             (pun_same_gen_lookup JP h1 h2 Hsame) Hf1 Hf2).
  - exact (pun_same_flat_sks M' dJ fuelJ JP JT JA DJ h1 h2 f1 f2 Hset HJ Hsame Hf1 Hf2).
Qed.

(* ------------------------------------------------------------------ *)
(* Claim (2) under the reading (pic_eq).                       *)
(* ------------------------------------------------------------------ *)

Local Abbreviation picEq := (Spec.pi_inst_complete.pic_eq java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En1_eq_dec IP).
Local Abbreviation nsame := (Spec.pi_universal_nodup.pun_hom_same java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
    Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP).

(* pu_eqI (po_declared o) gives pic_eq: the declared values are accepted
   (pi_declared_accepted_proof). *)
Lemma pun_eqI_pic u v : SETTING -> eqI u v -> picEq u v.
Proof.
  intros Hset H. destruct Hset as (_&_&_&_&_&_&_&_&_&Hpi).
  exists (Spec.pi_inst.po_declared o). split; [|exact H].
  intros p Hp.
  exact (Proofs.pi_declared_accepted.pi_declared_accepted_proof V Ty Sym En1
           Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
           V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           dI dY fuel size M IP o Hpi p Hp).
Qed.

Lemma pun_nsame_gen_lookup (JP : presJ) (h1 h2 : hom) :
  nsame JP h1 h2 ->
  forall g, (exists en, In (g, en) (Spec.base_instance.inst_gens JP)) ->
    Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h1)
    = Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h2).
Proof.
  intros [Hg _] g [en Hin].
  destruct (Proofs.base_term_type.has_key_lookup GenJ_eq_dec
              (Spec.base_instance.inst_gens JP) g (ex_intro _ en Hin)) as [t Ht].
  apply Proofs.base_term_type.lk_some in Ht.
  destruct (Hg g t Ht) as (r & H1 & H2). rewrite H1, H2. reflexivity.
Qed.

Lemma pun_nsame_flat_sks M' (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ
    (h1 h2 : hom) f1 f2 :
  SETTING -> SETJ M' dJ fuelJ JP JT JA DJ ->
  nsame JP h1 h2 ->
  flatJ IP o JT (Spec.delta_inst.dlo_pres DJ) h1 = Spec.pi_universal.pu_ok f1 ->
  flatJ IP o JT (Spec.delta_inst.dlo_pres DJ) h2 = Spec.pi_universal.pu_ok f2 ->
  forall y ty,
    Spec.base_term_type.maps_to
      (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) y ty ->
    exists u1 u2,
      Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f1 y = Some u1 /\
      Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f2 y = Some u2 /\
      picEq u1 u2.
Proof.
  intros Hset HJ Hsame Hf1 Hf2 y ty Hm.
  destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h1 f1 y ty Hf1 Hm)
    as (u1 & Hu1 & Hi1).
  destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h2 f2 y ty Hf2 Hm)
    as (u2 & Hu2 & Hi2).
  exists u1, u2. split; [exact Hi1|]. split; [exact Hi2|].
  destruct y as [s|[x att]].
  - cbn [Spec.pi_universal.pu_flat_sk] in Hu1, Hu2.
    destruct (Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h1))
      as [v1|] eqn:E1; [|discriminate Hu1].
    destruct (Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h2))
      as [v2|] eqn:E2; [|discriminate Hu2].
    injection Hu1 as <-. injection Hu2 as <-.
    apply Proofs.base_term_type.maps_to_in in Hm.
    apply (pun_D_inl_key M' dJ fuelJ JP JT JA DJ s ty HJ) in Hm.
    destruct (Proofs.base_term_type.has_key_lookup SkJ_eq_dec
                (Spec.base_instance.inst_sks JP) s (ex_intro _ ty Hm)) as [ty' Ht].
    apply Proofs.base_term_type.lk_some in Ht.
    destruct Hsame as [_ Hs].
    destruct (Hs s ty' Ht) as (w1 & w2 & H1 & H2 & Heq).
    rewrite E1 in H1. rewrite E2 in H2.
    injection H1 as <-. injection H2 as <-. exact Heq.
  - destruct HJ as (_&_&HdJ&HJT&_).
    rewrite (Proofs.pi_universal.pu_flat_sk_att_ext_on En2_eq_dec Fk2_eq_dec
               Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h1 h2 JT x att
               (fun g => exists en, In (g, en) (Spec.base_instance.inst_gens JP))
               (pun_nsame_gen_lookup JP h1 h2 Hsame)
               (pun_repr_on java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                  En2_eq_dec dJ fuelJ JP JT HdJ HJT x))
      in Hu1.
    rewrite Hu2 in Hu1. injection Hu1 as ->.
    destruct (pun_flat_sk_att_sorted h2 JT x att u1 Hset Hu2) as (ty' & Hs).
    apply pun_eqI_pic; [exact Hset|].
    exact (pun_refl_of_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
             Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
             IP (Spec.pi_inst.po_declared o) u1 _ Hs).
Qed.

(* Claim (2) of pun_bijection, in the reading: equal h (pic_eq on
   nulls) give equal h^b (pic_eq). Needs neither hom validity. *)
Lemma pun_claim2_pic M' (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ :
  SETTING -> SETJ M' dJ fuelJ JP JT JA DJ ->
  forall (h1 h2 : hom) f1 f2,
    nsame JP h1 h2 ->
    flatJ IP o JT (Spec.delta_inst.dlo_pres DJ) h1 = Spec.pi_universal.pu_ok f1 ->
    flatJ IP o JT (Spec.delta_inst.dlo_pres DJ) h2 = Spec.pi_universal.pu_ok f2 ->
    Spec.pi_universal_nodup.pun_flat_same_tf java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ) f1 f2.
Proof.
  intros Hset HJ h1 h2 f1 f2 Hsame Hf1 Hf2.
  unfold Spec.pi_universal_nodup.pun_flat_same_tf, Spec.pi_universal.pu_tf_same.
  split.
  - intros g en Hm. assert (HJ0 := HJ). destruct HJ0 as (_&_&HdJ&HJT&_).
    destruct (pun_same_flat_gens dJ fuelJ JP JT _ h1 h2 f1 f2 Hset HdJ HJT
                (pun_nsame_gen_lookup JP h1 h2 Hsame) Hf1 Hf2 g en Hm)
      as (u1 & u2 & H1 & H2 & H3).
    exists u1, u2. split; [exact H1|]. split; [exact H2|].
    exact (pun_eqI_pic u1 u2 Hset H3).
  - exact (pun_nsame_flat_sks M' dJ fuelJ JP JT JA DJ h1 h2 f1 f2 Hset HJ Hsame Hf1 Hf2).
Qed.

(* A labelled null s of J is a labelled null inl s of Delta_M(J)
   (converse of pun_D_inl_key). *)
Lemma pun_J_sk_in_D M' (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ s ty :
  SETJ M' dJ fuelJ JP JT JA DJ ->
  In (s, ty) (Spec.base_instance.inst_sks JP) ->
  exists ty', In (inl s, ty')
    (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)).
Proof.
  intros (_&_&_&_&HTA&HDJ) Hin.
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDJ) as [_ Hs].
  rewrite Hs. clear Hs HDJ.
  unfold Spec.base_talg.talg_of in HTA.
  match type of HTA with
  | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x; try discriminate HTA
  end.
  match type of HTA with
  | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x; try discriminate HTA
  end.
  injection HTA as <-. cbn [Spec.base_talg.talg_sks].
  assert (Hc : In (s, ty) (Spec.base_collage.col_sks (Spec.base_collage.inst_collage JP))).
  { unfold Spec.base_collage.inst_collage. cbn [Spec.base_collage.col_sks].
    apply in_or_app. right. exact Hin. }
  destruct (Proofs.sd_base.sdb_first_keys_cover SkJ_eq_dec _ s ty Hc) as (ty' & Hf).
  exists ty'. unfold Spec.base_talg.talg_gens. apply in_or_app. left.
  apply in_map_iff. exists (s, ty'). split; [reflexivity|exact Hf].
Qed.

(* Claim (3), labelled nulls of J: when h1^b and h2^b are the same
   (pic_eq), h1 and h2 send every labelled null of J to pic_eq values.
   Needs neither hom validity nor pi_fk_sound. *)
Lemma pun_claim3_sks M' (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ
    (h1 h2 : hom) f1 f2 :
  SETJ M' dJ fuelJ JP JT JA DJ ->
  flatJ IP o JT (Spec.delta_inst.dlo_pres DJ) h1 = Spec.pi_universal.pu_ok f1 ->
  flatJ IP o JT (Spec.delta_inst.dlo_pres DJ) h2 = Spec.pi_universal.pu_ok f2 ->
  Spec.pi_universal_nodup.pun_flat_same_tf java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ) f1 f2 ->
  forall s ty,
    Spec.base_term_type.maps_to (Spec.base_instance.inst_sks JP) s ty ->
    exists u1 u2,
      Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h1)
        = Some u1 /\
      Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h2)
        = Some u2 /\
      picEq u1 u2.
Proof.
  intros HJ Hf1 Hf2 [_ Hsame] s ty Hm.
  apply Proofs.base_term_type.maps_to_in in Hm.
  destruct (pun_J_sk_in_D M' dJ fuelJ JP JT JA DJ s ty HJ Hm) as (ty0 & HD).
  destruct (Proofs.base_term_type.has_key_lookup
              (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec)
              (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) (inl s)
              (ex_intro _ ty0 HD)) as [ty' Ht].
  apply Proofs.base_term_type.lk_some in Ht.
  destruct (Hsame _ _ Ht) as (u1 & u2 & H1 & H2 & H3).
  destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h1 f1 _ _ Hf1 Ht)
    as (v1 & Hv1 & Hi1).
  destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h2 f2 _ _ Hf2 Ht)
    as (v2 & Hv2 & Hi2).
  rewrite H1 in Hi1. injection Hi1 as <-.
  rewrite H2 in Hi2. injection Hi2 as <-.
  cbn [Spec.pi_universal.pu_flat_sk] in Hv1, Hv2.
  destruct (Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h1))
    as [w1|]; [|discriminate Hv1].
  destruct (Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h2))
    as [w2|]; [|discriminate Hv2].
  injection Hv1 as ->. injection Hv2 as ->.
  exists u1, u2. split; [reflexivity|]. split; [reflexivity|exact H3].
Qed.

End PiRows.

Print Assumptions pun_claim2.
Print Assumptions pun_repr_on.
Print Assumptions pun_flat_gen_sorted.
Print Assumptions pun_flat_sk_att_sorted.
Print Assumptions pun_D_inl_key.
Print Assumptions pun_claim2_pic.
Print Assumptions pun_claim3_sks.
