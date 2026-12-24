(* Piece sd-valid: the UNPACKING half of the
   assembly for sdvc_delta_eqs_sorted (Proofs/sd_valid_counit_sorts.v).

   sdes_unpack: under the hypotheses of sdvc_delta_eqs_sorted, a finished
   counit run gives the saturation (HS), the type algebra (HA), delta's
   output (HD), the foreign-key hypotheses W2 and F of sdes_fk_case
   (Proofs/sd_valid_delta_eqs_sorted.v), and keys_agree of the source
   foreign keys and attributes. The source schema's sch_wf is the first
   conjunct of sdv_mapping_ok. Closed under the global context. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_transform
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.base_saturate
  Spec.base_talg Spec.base_mapping Spec.base_schema Spec.base_schema_check
  Spec.base_mapping_check Spec.delta_inst Spec.sd_counit Spec.sd_valid
  Spec.pi_universal Spec.base_instance_check Spec.map_respects_lits.
From CqlCoq Require Proofs.sd_valid_counit_shape Proofs.sd_counit
  Proofs.delta_comp_nested_finishes Proofs.base_saturate Proofs.delta_inst_valid.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Lemma sdes_unpack
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (En1d : forall x y : En1, {x = y} + {x <> y})
    (Fk1d : forall x y : Fk1, {x = y} + {x <> y})
    (Att1d : forall x y : Att1, {x = y} + {x <> y})
    (En2d : forall x y : En2, {x = y} + {x <> y})
    (Fk2d : forall x y : Fk2, {x = y} + {x <> y})
    (Att2d : forall x y : Att2, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (fk_var : V)
    (dvJ : Spec.base_diverge_guard.diverge_opts)
    (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
            (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuelJ : nat)
    (dv : Spec.base_diverge_guard.diverge_opts)
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
           (Spec.delta_inst.delta_row En1)
           (Spec.base_talg.talg_gen Sk Att2) Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
              (Spec.delta_inst.delta_row En1)
              (Spec.base_talg.talg_gen Sk Att2) Obj))
    (fuel : nat)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen Sk Obj) :
    Spec.sd_valid.sdv_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd M ->
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    Spec.sd_valid.sdv_decider_right Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d dJ ->
    Spec.sd_valid.sdv_decider_right Vd Tyd Symd Fk2d Att2d
      (Spec.delta_inst.delta_row_eq_dec En1d)
      (Spec.base_talg.talg_gen_eq_dec Att2d Skd)
      Objd En2d d ->
    Spec.sd_counit.sd_counit_pres Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d
      Gend Skd Objd dvJ dJ fuelJ dv d fuel M JP
    = Spec.sd_counit.sdr_ok o ->
    exists JT JA C dd fuel',
      C = Spec.base_collage.inst_collage JP
      /\ Spec.base_saturate.saturate En2d Fk2d Gend dd fuel'
           (Spec.base_mapping.map_dst M) C = Spec.base_saturate.run_ok JT
      /\ Spec.base_talg.talg_of Vd Tyd En2d Symd Fk2d Att2d Gend Skd Objd
           (Spec.base_mapping.map_dst M) C JT = Spec.base_talg.ta_ok JA
      /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
           Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M JT JA
         = Spec.delta_inst.dl_ok (Spec.sd_counit.sdo_delta o)
      /\ (forall k e e',
            In (k, (e, e')) (Spec.base_saturate.first_keys Fk1d
                       (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
            In e' (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)))
      /\ (forall k e e',
            In (k, (e, e')) (Spec.base_saturate.first_keys Fk1d
                       (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
            exists f f' q p,
              Spec.base_mapping.map_en_img En1d M e = Some f
              /\ Spec.base_mapping.map_en_img En1d M e' = Some f'
              /\ Spec.base_mapping.map_fk_img Fk1d M k = Some (q, p)
              /\ Spec.delta_inst_valid.path_end En2d Fk2d (Spec.base_mapping.map_dst M) f p
                 = Some f')
      /\ Spec.base_term_type.keys_agree
           (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))
      /\ Spec.base_term_type.keys_agree
           (Spec.base_schema.sch_atts (Spec.base_mapping.map_src M)).
Proof.
  intros HM _ H3 _ _ _ H7.
  destruct HM as (HSs & _ & _ & HW).
  pose proof HW as HW'.
  destruct HW' as (_ & _ & _ & _ & _ & _ & _ & _ & W9).
  unfold Spec.sd_counit.sd_counit_pres in H7.
  destruct (Spec.base_diverge_guard.saturate_inst_guarded En2d Fk2d Gend dvJ dJ fuelJ JP)
    as [fk|[JT|w]] eqn:Hgd; try discriminate H7.
  cbv beta iota zeta in H7.
  destruct (Spec.base_talg.talg_of Vd Tyd En2d Symd Fk2d Att2d Gend Skd Objd
              (Spec.base_instance.inst_sch JP)
              (Spec.base_collage.inst_collage JP) JT) as [JA|w] eqn:HJA;
    [|discriminate H7].
  pose proof (Proofs.sd_counit.sd_counit_inv H7) as [HD _].
  pose proof (Proofs.sd_valid_counit_shape.sdvcc_guard_sat_run JP Hgd) as HS0.
  unfold Spec.base_saturate.saturate_inst in HS0.
  rewrite H3 in HS0. rewrite H3 in HJA.
  destruct HSs as (_ & HKF & HKA & _ & D5 & _).
  exists JT, JA, (Spec.base_collage.inst_collage JP), dJ, fuelJ.
  split; [reflexivity|].
  split; [exact HS0|].
  split; [exact HJA|].
  split; [exact HD|].
  split.
  { (* W2 *)
    intros k e e' Hin.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin) as Hk.
    exact (proj1 (D5 k e e' (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk))). }
  split.
  { (* F *)
    intros k e e' Hin.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin) as Hk.
    assert (Hh : Spec.base_term_type.has_key
                   (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M)) k)
      by (exists (e, e'); exact (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk)).
    destruct (Proofs.delta_comp_nested_finishes.dcn_has_key_assoc Fk1d _ k
                (W9 k Hh)) as [[q p] Hq].
    destruct (Proofs.delta_comp_nested_finishes.dcn_land En1d Fk1d
      En2d Fk2d Att2d java_tys obj_test fk_var M HW (Spec.base_mapping.map_dst M)
      (fun _ _ => iff_refl _) k e e' q p Hk Hq) as (Hq0 & (f' & Hf' & Hpe) & _).
    exists q, f', q, p. split; [exact Hq0|]. split; [exact Hf'|].
    split; [exact Hq|exact Hpe]. }
  split; [exact HKF|exact HKA].
Qed.

Print Assumptions sdes_unpack.
