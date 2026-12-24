(* Proofs for piece pi-rows-tf-valid.
   Statement: Spec/pi_rows_tf_valid.v. Proved:
   pi_rows_tf_valid_proof at the end of this file, from
   Proofs.pi_img_sorted.pi_img_sorted_proof.

   pi_rows_tf_valid_of_img_sorted: Spec.pi_img_sorted.pi_img_sorted ->
   pi_rows_tf_valid is Qed, closed under the global context; C4
   (null-image sorts) comes from piece pi-img-sorted.
   Parts: C1, C2 from pi_rows_pass_check_proof; C3 = pi_c3 (saturate_correct,
   pi_rows_gens_are_rows, declare_monotone_th_with_sort); C4 = pi_c4 (the
   hypothesis pi_img_sorted at us = [w]); C5 = Proofs/pi_rows_tf_valid_c5.v
   pi_c5_generic (tf_eqs_check_ok_iff, check_sort_to_sort_of, pu_decider_right
   with the asked terms' accepted values declared on top).
*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.pi_rows_tf_valid.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide Spec.base_collage
  Spec.base_mapping Spec.base_instance Spec.base_transform Spec.base_transform_check
  Spec.base_talg Spec.base_decide_sound Spec.delta_inst Spec.pi_inst Spec.pi_universal.
From CqlCoq Require Proofs.pi_inst Proofs.pi_rows_tf_valid_c5 Proofs.base_term_type
  Proofs.base_saturate_correct Proofs.declare_monotone.
From CqlCoq Require Proofs.pi_img_sorted.
From CqlCoq Require Spec.pi_img_sorted Spec.base_saturate Spec.base_saturate_correct
  Spec.declare_monotone.
Set Warnings "-register-all".

(* Row-level reduction. The hypotheses are the setting and memberships of
   the statement, and the three per-row clauses of pu_tf_valid that it
   takes as hypotheses (C3, C4, C5), written in exactly pu_tf_valid's form.
   C1 and C2 (source and target) are proved here. *)
Lemma pi_rows_tf_valid_row_of_clauses :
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
         (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj),
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY
      fuel size M IP o ->
    In P (Spec.pi_inst.po_parts o) ->
    In alpha (Spec.pi_inst.pp_elems P) ->
    (* C3: every generator of the source, of entity en, has an image of sort en *)
    (forall g en,
       Spec.base_term_type.maps_to
         (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))) g en ->
       exists u,
         Spec.base_transform.tf_gen_img (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
           (Spec.pi_inst.pe_tf alpha) g = Some u /\
         Spec.pi_universal.pu_sortI java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec IP o u = Some (inr en)) ->
    (* C4: every labelled null of the source, of type ty, has an image of sort ty *)
    (forall s ty,
       Spec.base_term_type.maps_to
         (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))) s ty ->
       exists u,
         Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
           (Spec.pi_inst.pe_tf alpha) s = Some u /\
         Spec.pi_universal.pu_sortI java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec IP o u = Some (inl ty)) ->
    (* C5: every equation of the source carries over under pu_eqI *)
    Spec.base_transform_check.tf_respects_eqs
      (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
      (Spec.pi_universal.pu_eqI java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec IP o)
      (Spec.pi_inst.pe_tf alpha) ->
    Spec.pi_universal.pu_tf_valid
      (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
      (Spec.pi_universal.pu_sortI java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec IP o)
      (Spec.pi_universal.pu_eqI java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec IP o)
      (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))
      IP
      (Spec.pi_inst.pe_tf alpha).
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size
    M IP o P alpha Hset HP Ha HC3 HC4 HC5.
  (* the run's answer: the last conjunct of the setting *)
  destruct Hset as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hpi).
  pose proof (Proofs.pi_inst.pi_rows_pass_check_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
    Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P alpha Hpi HP Ha) as [C1 [C2 _]].
  unfold Spec.pi_universal.pu_tf_valid.
  split; [exact C1 |].
  split; [exact C2 |].
  split; [exact HC3 | split; [exact HC4 | exact HC5]].
Qed.

(* ------------------------------------------------------------------ *)
(* C3: generator images are sorted in I.                               *)
(* ------------------------------------------------------------------ *)

Lemma pi_nodup_fst_same {A B : Type} (l : list (A * B)) i b1 b2 :
  NoDup (map fst l) -> In (i, b1) l -> In (i, b2) l -> b1 = b2.
Proof.
  induction l as [|[k v] l IH]; simpl; [intros _ [] |].
  intros ND H1 H2. inversion ND as [|? ? Hn ND']; subst.
  destruct H1 as [H1|H1], H2 as [H2|H2].
  - inversion H1; inversion H2; subst; reflexivity.
  - inversion H1; subst. exfalso. apply Hn. apply in_map_iff.
    exists (i, b2). split; [reflexivity | exact H2].
  - inversion H2; subst. exfalso. apply Hn. apply in_map_iff.
    exists (i, b1). split; [reflexivity | exact H1].
  - exact (IH ND' H1 H2).
Qed.

Section C3.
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
  Variable P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
  Variable alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj.

  Lemma pi_c3 :
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    In P (Spec.pi_inst.po_parts o) ->
    In alpha (Spec.pi_inst.pp_elems P) ->
    forall g en,
       Spec.base_term_type.maps_to
         (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))) g en ->
       exists u,
         Spec.base_transform.tf_gen_img (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
           (Spec.pi_inst.pe_tf alpha) g = Some u /\
         Spec.pi_universal.pu_sortI java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec IP o u = Some (inr en).
  Proof.
    intros Hdr Hpi HP Ha g en Hm.
    apply Proofs.base_term_type.maps_to_in in Hm.
    assert (Hs : exists IT, Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                    Gen_eq_dec dI fuel IP = Spec.base_saturate.run_ok IT).
    { unfold Spec.pi_inst.pi_inst in Hpi.
      destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                  Gen_eq_dec dI fuel IP) as [IT|w] eqn:Hs;
        [exists IT; reflexivity | discriminate Hpi]. }
    destruct Hs as [IT Hs].
    assert (Hs0 := Hs).
    unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in Hs.
    destruct (Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch IP)
                (Spec.base_collage.inst_collage IP)) as [Z|w'] eqn:HZ;
      [|discriminate Hs].
    destruct (dI fuel Z) as [q|why] eqn:Hd; [|discriminate Hs].
    assert (Hright := Hdr fuel Z q [] Hd (fun p (H : In p []) => match H with end)).
    rewrite Proofs.declare_monotone.declare_monotone_nil_proof in Hright.
    pose proof (Proofs.base_saturate_correct.saturate_correct_proof V Ty En1 Sym Fk1
      Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En1_eq_dec dI fuel IP Z q IT HZ Hd Hright Hs0)
      as (ND & Hrep & _).
    destruct (Proofs.pi_inst.pi_rows_gens_are_rows_proof V Ty Sym En1 Fk1 Att1 En2
      Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o P alpha g en Hs0 Hpi HP Ha Hm)
      as (i & u & _ & Hin & Hrepr & Himg).
    exists u. split; [exact Himg|].
    (* u is the representative of a row of entity en *)
    unfold Spec.base_saturate.sat_repr in Hrepr.
    destruct (Spec.base_saturate.key_lookup PeanoNat.Nat.eq_dec i
                (Spec.base_saturate.sat_rows IT)) as [[en0 t]|] eqn:Hk;
      [|discriminate Hrepr].
    injection Hrepr as Ht. subst t.
    apply Proofs.base_saturate.key_lookup_in in Hk.
    unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of in Hin.
    rewrite map_map in Hin. apply in_map_iff in Hin.
    destruct Hin as [row [Hrow Hrin]]. apply filter_In in Hrin.
    destruct Hrin as [Hrin Hf]. simpl in Hrow.
    destruct row as [i' [en' u']]. simpl in Hrow, Hf. subst i'.
    destruct (En1_eq_dec en' en) as [Hee|Hne]; [|discriminate Hf].
    pose proof (pi_nodup_fst_same _ _ _ _ ND Hk Hrin) as Heq.
    injection Heq as He1 Hu. subst u'.
    specialize (Hrep _ _ _ Hk).
    rewrite He1, Hee in Hrep.
    (* lift the sort from I's collage to the judgment theory *)
    unfold Spec.pi_universal.pu_sortI, Spec.pi_universal.pu_sort_with.
    assert (TH := Proofs.declare_monotone.declare_monotone_th_with_sort_proof).
    unfold Spec.declare_monotone.declare_monotone_th_with_sort in TH.
    refine (TH V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec IP [] (Spec.pi_inst.po_declared o) [] [u] [] u (inr en) _ _).
    - intros x Hx. simpl in Hx. destruct Hx.
    - exact Hrep.
  Qed.

  (* C4: labelled-null images are sorted; the content is pi_img_sorted. *)
  Lemma pi_c4 :
    Spec.pi_img_sorted.pi_img_sorted ->
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI ->
    Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    In P (Spec.pi_inst.po_parts o) ->
    In alpha (Spec.pi_inst.pp_elems P) ->
    forall s ty,
       Spec.base_term_type.maps_to
         (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))) s ty ->
       exists u,
         Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
           (Spec.pi_inst.pe_tf alpha) s = Some u /\
         Spec.pi_universal.pu_sortI java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec IP o u = Some (inl ty).
  Proof.
    intros Himg Hdr Hsch Hpi HP Ha s ty Hm.
    apply Proofs.base_term_type.maps_to_in in Hm.
    destruct (Himg V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
      obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dI dY fuel size M IP o P alpha s ty Hdr Hsch Hpi HP Ha Hm) as (w & Hw & Hs).
    exists w. split; [exact Hw|].
    exact (Hs [w]).
  Qed.
End C3.

Lemma pi_rows_tf_valid_of_img_sorted :
  Spec.pi_img_sorted.pi_img_sorted -> pi_rows_tf_valid.
Proof.
  intros Himg. unfold pi_rows_tf_valid.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size
    M IP o P alpha Hset HP Ha.
  assert (Hset0 := Hset).
  destruct Hset0 as (_ & _ & _ & _ & _ & Hsch & _ & Hdr & _ & Hpi).
  pose proof (Proofs.pi_inst.pi_rows_pass_check_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
    Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P alpha Hpi HP Ha) as (C1 & C2 & Hck).
  refine (pi_rows_tf_valid_row_of_clauses V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
    Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec fk_var dI dY fuel size M IP o P alpha Hset HP Ha _ _ _).
  - exact (pi_c3 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel
      size M IP o P alpha Hdr Hpi HP Ha).
  - exact (pi_c4 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel
      size M IP o P alpha Himg Hdr Hsch Hpi HP Ha).
  - exact (Proofs.pi_rows_tf_valid_c5.pi_c5_generic V Ty En1 Sym Fk1 Att1 _ _ Gen Sk
      Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec _ _ dI fuel IP
      (Spec.pi_inst.po_declared o) (Spec.pi_inst.pe_tf alpha) Hdr C2 Hck).
Qed.

Print Assumptions pi_rows_tf_valid_of_img_sorted.

(* Closing step: pi_img_sorted is proved. *)
Definition pi_rows_tf_valid_proof : Spec.pi_rows_tf_valid.pi_rows_tf_valid :=
  pi_rows_tf_valid_of_img_sorted Proofs.pi_img_sorted.pi_img_sorted_proof.

Print Assumptions pi_rows_tf_valid_proof.
