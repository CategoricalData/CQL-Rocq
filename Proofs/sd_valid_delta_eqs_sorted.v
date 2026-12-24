(* Piece sd-valid: helper lemmas toward
   sdvc_delta_eqs_sorted (Proofs/sd_valid_counit_sorts.v).

   Proved here:
   1. sdes_eq_if_self: delta_eq_if l l is empty (so the generator and
      labelled-null equations of delta_inst are empty).
   2. sdes_cls: every equation of delta_inst's output is a foreign-key,
      attribute or type-algebra equation (ge_cls of
      Proofs/delta_pres_shift_eqs_gap_eqs.v with the trivial case removed).
   3. sdes_rows_gen: a row (r, en) of delta's output is a generator of
      sort en over ic_decls of the output presentation.
   4. sdes_fk_case: the foreign-key equations t_fk k (t_gen r) = t_gen r'
      are well sorted (both sides at s_en e2), under the hypotheses of
      delta_inst_fks_land and keys_agree of the source foreign keys.
   The attribute case (Proofs/sd_valid_deqs_att.v), the type-algebra
   case (Proofs/sd_valid_deqs_talg.v) and sdvc_delta_eqs_sorted_proof
   (Proofs/sd_valid_deqs_final.v) are proved in other files. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_transform
  Spec.base_saturate_correct Spec.pi_inst Spec.prov_eq_cong_declared
  Spec.delta_inst.
From CqlCoq Require Spec.base_talg Spec.base_mapping Spec.base_saturate Spec.delta_inst_valid
  Spec.base_schema.
From CqlCoq Require Proofs.base_term Proofs.delta_inst_valid
  Proofs.delta_pres_shift_eqs_gap_vals Proofs.delta_pres_obs_eqs
  Proofs.sd_valid_counit_sorts Proofs.pi_apply_all_sorted Proofs.base_term_type.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Section Inst.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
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

  Local Abbreviation TM1 := (term V Ty Sym Fk1 Att1 (delta_row En1)
                               (Spec.base_talg.talg_gen Sk Att2) Obj).
  Local Abbreviation EQIF := (delta_eq_if V Ty Sym En1 Fk1 Att1 Att2 Sk Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       Att2_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation DI := (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation DFK := (delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Fk1_eq_dec Fk2_eq_dec).
  Local Abbreviation DATT := (delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
  Local Abbreviation EMB := (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation BIE := (@Build_inst_eq V Ty Sym Fk1 Att1 (delta_row En1)
                               (Spec.base_talg.talg_gen Sk Att2) Obj).

  (* Step 1: a trivial equation l = l is never produced. *)
  Lemma sdes_eq_if_self (l : TM1) (ie : inst_eq V Ty Sym Fk1 Att1 (delta_row En1) (Spec.base_talg.talg_gen Sk Att2) Obj)
    : In ie (EQIF l l) -> False.
  Proof.
    unfold delta_eq_if.
    destruct (delta_term_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l l) eqn:E.
    - intros [].
    - unfold delta_term_eqb in E.
      rewrite (proj2 (Proofs.base_term.term_eqb_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l l)
                 eq_refl) in E.
      discriminate E.
  Qed.

  (* Step 2: classification of delta's equations, without the trivial case.
     Copy of ge_cls (Proofs/delta_pres_shift_eqs_gap_eqs.v) in which the
     generator case is dismissed by sdes_eq_if_self. *)
  Lemma sdes_cls M J A out ie :
    DI M J A = dl_ok out ->
    In ie (inst_eqs (dlo_pres out)) ->
    (exists r en k e2 r',
          In (r, en) (dlo_rows out) /\
          In (k, e2) (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                        (Spec.base_mapping.map_src M) en) /\
          DFK M J k r = dl_ok r' /\
          ie = BIE (t_fk k (t_gen r)) (t_gen r'))
    \/ (exists r en att ty v em,
          In (r, en) (dlo_rows out) /\
          In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                          (Spec.base_mapping.map_src M) en) /\
          DATT M J A att r = dl_ok v /\
          EMB v = dl_ok em /\
          ie = BIE (t_att att (t_gen r)) em)
    \/ (exists a b ea eb,
          In (a, b) (Spec.base_talg.talg_eqs A) /\
          EMB a = dl_ok ea /\ EMB b = dl_ok eb /\
          ie = BIE ea eb).
  Proof.
    intros H Hie. unfold delta_inst in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [rows [Er H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e1 [E1 H3]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e9 [E2 H4]].
    cbv beta zeta in H4. injection H4 as <-.
    cbn [dlo_pres dlo_rows inst_eqs] in Hie |- *.
    destruct (in_app_or _ _ _ Hie) as [Hg|Hie2].
    { apply in_flat_map in Hg. destruct Hg as [q [_ Hq]].
      cbv beta in Hq.
      exfalso. exact (sdes_eq_if_self _ _ Hq). }
    destruct (in_app_or _ _ _ Hie2) as [Hrw|Hie3].
    { apply in_flat_map in Hrw. destruct Hrw as [d [Hd Hied]].
      destruct (Proofs.delta_pres_shift_eqs_gap_vals.dgv_dl_map_inv _ _ _ _ Ed Hd)
        as [[r en] [Hre Erd]].
      cbn [fst snd] in Erd. unfold delta_row_data in Erd.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Erd) as [fks [Efk R1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ R1) as [atts [Eat R2]].
      cbv beta zeta in R2. injection R2 as <-. cbn [snd] in Hied.
      destruct (in_app_or _ _ _ Hied) as [Hf|Ha].
      - apply in_flat_map in Hf. destruct Hf as [q [Hq Hqi]].
        cbv beta in Hqi.
        apply Proofs.delta_pres_shift_eqs_gap_vals.dgv_eq_if_in in Hqi. subst ie.
        destruct (Proofs.delta_pres_shift_eqs_gap_vals.dgv_dl_map_inv _ _ _ _ Efk Hq)
          as [[k e7] [Hk Eq]].
        cbn [fst] in Eq.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eq) as [y [Ey Q1]].
        injection Q1 as <-. cbn [fst snd].
        left. exists r, en, k, e7, y.
        split; [exact Hre|]. split; [exact Hk|]. split; [exact Ey|reflexivity].
      - apply in_flat_map in Ha. destruct Ha as [q [Hq Hqi]].
        cbv beta in Hqi.
        apply Proofs.delta_pres_shift_eqs_gap_vals.dgv_eq_if_in in Hqi. subst ie.
        destruct (Proofs.delta_pres_shift_eqs_gap_vals.dgv_dl_map_inv _ _ _ _ Eat Hq)
          as [[att ty] [Hat Eq]].
        cbn [fst] in Eq.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eq) as [v [Ev Q1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Q1) as [e [Ee Q2]].
        injection Q2 as <-. cbn [fst snd].
        right; left. exists r, en, att, ty, v, e.
        split; [exact Hre|]. split; [exact Hat|]. split; [exact Ev|].
        split; [exact Ee|reflexivity]. }
    destruct (in_app_or _ _ _ Hie3) as [Hc|Hc]; apply in_concat in Hc;
      destruct Hc as [l1 [Hl1 Hie4]].
    - destruct (Proofs.delta_pres_shift_eqs_gap_vals.dgv_dl_map_inv _ _ _ _ E1 Hl1)
        as [[a b] [Hab Eab]].
      cbn [fst snd] in Eab.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eab) as [a' [Ea Q1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Q1) as [b' [Eb Q2]].
      injection Q2 as <-.
      apply Proofs.delta_pres_shift_eqs_gap_vals.dgv_eq_if_in in Hie4. subst ie.
      right; right. exists a, b, a', b'.
      split; [exact Hab|]. split; [exact Ea|]. split; [exact Eb|reflexivity].
    - destruct (Proofs.delta_pres_shift_eqs_gap_vals.dgv_dl_map_inv _ _ _ _ E2 Hl1)
        as [[s ty] [_ Es]].
      cbn [fst snd] in Es.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Es) as [a' [Ea Q1]].
      injection Q1 as <-.
      cbn in Ea. injection Ea as <-. exfalso.
      (* labelled-null equation: delta_eq_if (EMB (t_sk s)) (t_sk s) is empty *)
      exact (sdes_eq_if_self _ _ Hie4).
  Qed.

  (* Step 3: the foreign-key case. *)
  Lemma sdes_rows_gen {Cls : Type} (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict) M J A out r en :
    DI M J A = dl_ok out ->
    In (r, en) (dlo_rows out) ->
    has_sort (V := V) obj_test (Spec.base_instance_check.ic_decls java_tys (dlo_pres out))
      [] [] (t_gen r) (s_en en).
  Proof.
    intros HD Hin.
    assert (HG : forall r0 en0, In (r0, en0) (inst_gens (dlo_pres out)) -> fst r0 = en0)
      by exact (Proofs.pi_apply_all_sorted.paas_delta_gens V_eq_dec Ty_eq_dec
        Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A out HD).
    assert (Hrow : inst_gens (dlo_pres out) = dlo_rows out).
    { unfold delta_inst, dl_bind in HD.
      destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M J) as [rows|w] eqn:HR; [|discriminate].
      destruct (dl_map _ rows) as [data|w]; [|discriminate].
      destruct (dl_map _ (Spec.base_talg.talg_eqs A)) as [e1|w]; [|discriminate].
      destruct (dl_map _ (Spec.base_talg.talg_sks A)) as [e2|w]; [|discriminate].
      injection HD as <-. reflexivity. }
    assert (Hpres : inst_sch (dlo_pres out) = Spec.base_mapping.map_src M).
    { unfold delta_inst, dl_bind in HD.
      destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M J) as [rows|w] eqn:HR; [|discriminate].
      destruct (dl_map _ rows) as [data|w]; [|discriminate].
      destruct (dl_map _ (Spec.base_talg.talg_eqs A)) as [e1|w]; [|discriminate].
      destruct (dl_map _ (Spec.base_talg.talg_sks A)) as [e2|w]; [|discriminate].
      injection HD as <-. reflexivity. }
    apply hs_gen.
    - apply (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _
               (delta_row_eq_dec En1_eq_dec) _ _ _
               (fun k v1 v2 H1 H2 => eq_trans (eq_sym (HG k v1 H1)) (HG k v2 H2)))).
      cbn. rewrite Hrow. exact Hin.
    - cbn. rewrite Hpres.
      exact (proj1 (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        M J A out r en HD) Hin)).
  Qed.

  Lemma sdes_fk_case {Cls : Type} (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> obj_verdict) dd fuel C M J A out r en k e2 r' :
    Spec.base_saturate.saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec dd fuel
      (Spec.base_mapping.map_dst M) C = Spec.base_saturate.run_ok J ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M) C J = Spec.base_talg.ta_ok A ->
    DI M J A = dl_ok out ->
    (forall k e e',
       In (k, (e, e')) (Spec.base_saturate.first_keys Fk1_eq_dec
                          (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
       In e' (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))) ->
    (forall k e e',
       In (k, (e, e')) (Spec.base_saturate.first_keys Fk1_eq_dec
                          (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
       exists f f' q p,
         Spec.base_mapping.map_en_img En1_eq_dec M e = Some f
         /\ Spec.base_mapping.map_en_img En1_eq_dec M e' = Some f'
         /\ Spec.base_mapping.map_fk_img Fk1_eq_dec M k = Some (q, p)
         /\ Spec.delta_inst_valid.path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) f p
            = Some f') ->
    keys_agree (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M)) ->
    In (r, en) (dlo_rows out) ->
    In (k, e2) (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                  (Spec.base_mapping.map_src M) en) ->
    DFK M J k r = dl_ok r' ->
    exists s,
      has_sort (V := V) obj_test (Spec.base_instance_check.ic_decls java_tys (dlo_pres out))
        [] [] (t_fk k (t_gen r)) s
      /\ has_sort (V := V) obj_test (Spec.base_instance_check.ic_decls java_tys (dlo_pres out))
        [] [] (t_gen r') s.
  Proof.
    intros HS HA HD W2 F HKF Hin Hfk HDF.
    assert (Hpres : inst_sch (dlo_pres out) = Spec.base_mapping.map_src M).
    { clear -HD. unfold delta_inst, dl_bind in HD.
      destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M J) as [rows|w] eqn:HR; [|discriminate].
      destruct (dl_map _ rows) as [data|w]; [|discriminate].
      destruct (dl_map _ (Spec.base_talg.talg_eqs A)) as [e1|w]; [|discriminate].
      destruct (dl_map _ (Spec.base_talg.talg_sks A)) as [e3|w]; [|discriminate].
      injection HD as <-. reflexivity. }
    destruct (Proofs.delta_inst_valid.delta_inst_fks_land_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M dd fuel C J A out r en e2 k HS HA HD W2 F Hin Hfk) as (fl & r'' & Hfl & Hr'' & Hin'').
    destruct (Proofs.delta_inst_valid.delta_inst_fks_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A out r en e2 k HD Hin Hfk) as (q & p & y & fl' & Hq & Hp & Hfl' & Hy).
    rewrite Hfl in Hfl'. injection Hfl' as <-. rewrite Hr'' in Hy. injection Hy as ->.
    destruct (Proofs.delta_inst_valid.delta_fk_spec _ _ _ _ _ _ _ _ _ _ _ _
      Fk1_eq_dec Fk2_eq_dec M J k r r' HDF) as (q' & p' & y0 & e1 & Hq' & Hp' & Hk' & Hy0).
    rewrite Hq in Hq'. injection Hq' as <- <-. rewrite Hp in Hp'. injection Hp' as <-.
    (* the foreign key k: en -> e2 *)
    unfold Spec.base_saturate.fks_from in Hfk.
    apply in_map_iff in Hfk. destruct Hfk as [[k0 [ea eb]] [Heq Hf]].
    cbn in Heq. injection Heq as -> ->.
    apply filter_In in Hf. destruct Hf as [Hf Hen].
    cbn in Hen. destruct (En1_eq_dec ea en) as [->|N]; [|discriminate Hen].
    pose proof (Proofs.delta_inst_valid.key_lookup_In _ _ _ _
      (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hf)) as Hkin.
    pose proof (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk') as Hkin'.
    pose proof (HKF _ _ _ Hkin Hkin') as Ee. injection Ee as _ Ee.
    assert (Er : r' = (e2, y)).
    { destruct r' as [a b]. cbn in Ee, Hy0. rewrite <- Ee, Hy0. reflexivity. }
    subst r'.
    exists (s_en e2). split.
    - eapply hs_fk.
      + cbn. rewrite Hpres.
        exact (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _ Fk1_eq_dec _ _ _ HKF) Hkin).
      + exact (sdes_rows_gen java_tys obj_test M J A out r en HD Hin).
      + cbn. rewrite Hpres. exact (W2 _ _ _ Hf).
    - exact (sdes_rows_gen java_tys obj_test M J A out _ e2 HD Hin'').
  Qed.

End Inst.

(* Not yet: Proofs of sdvc_delta_eqs_sorted (sortedness of the fk, att
   and type-algebra cases). See the proof note. *)

Print Assumptions sdes_cls.
Print Assumptions sdes_fk_case.
