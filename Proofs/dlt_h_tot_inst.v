(* dlt-h-tot, helper: tot_gen (Proofs/dlt_h_tot_core.v) instantiated at
   the run's model. Every hypothesis of tot_gen is discharged here except
   the object case, which is the section hypothesis Hobj (proved in
   Proofs/dlt_h_tot_obj.v). No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_decide
  Spec.base_decide_cong Spec.base_schema_check Spec.base_mapping_check
  Spec.delta_inst Spec.pi_repr Spec.pi_inst.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_decide_free Spec.pi_universal Spec.dlt_model Spec.dpf_l_transfer
  Spec.delta_pres_decider_faithful.
From CqlCoq Require Proofs.dlt_h_tot_core Proofs.sort_with_check_agree
  Proofs.delta_pres_obs_eqs Proofs.pi_repr Proofs.base_saturate
  Proofs.talg_nf_sorts.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Inst.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                  (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Variable fuel : nat.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable t : En2.
  Variable YT : sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj.
  Variable YA : talg V Ty Sym Empty_set Att2 Obj.
  Variable DO : delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj.
  Variable HT : sch_wf java_tys obj_test (map_dst M).
  Variable Hts : sch_ts (map_src M) = sch_ts (map_dst M).
  Variable HR : repr_tables En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel
                    (map_dst M) tt t = rr_ok YT.
  Variable HA : talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec (map_dst M)
      (inst_collage (@repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                       (map_dst M) tt t)) YT = ta_ok YA.
  Variable HD : delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec
      M YT YA = dl_ok DO.

  Local Abbreviation tm1 :=
    (term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Empty_set Att2) Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation Yc :=
    (inst_collage (@repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                     (map_dst M) tt t)).
  Local Abbreviation LKY := (sym_lookup Ty En2 Sym Fk2 Att2 unit Empty_set Obj
     Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec
     Obj_eq_dec).
  Local Abbreviation LKD := (sym_lookup Ty En1 Sym Fk1 Att1 (delta_row En1)
     (talg_gen Empty_set Att2) Obj Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
     (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec).
  Local Abbreviation KSD := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
     Att1_eq_dec (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec)
     Obj_eq_dec En1_eq_dec).

  Variables g s : tm1.
  Variables g' s' : tm2.
  Local Abbreviation js := (Spec.dpf_l_transfer.dlt_js java_tys obj_test
                              Ty_eq_dec M t g' s').
  Local Abbreviation SY := (kb_syms_of (pi_declare Yc js)).
  Local Abbreviation LD := (Spec.delta_pres_decider_faithful.dpf_y_values
       java_tys obj_test Ty_eq_dec M t
     ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
          (sig_sorts (col_sig (inst_collage (delta_inst.dlo_pres DO)))) [g; s]).
  Local Abbreviation SD := (kb_syms_of (pi_dec_collage (delta_inst.dlo_pres DO) LD)).

  Local Abbreviation valid := (Spec.dlt_model.dlt_valid java_tys obj_test V_eq_dec
     Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
     Att2_eq_dec Obj_eq_dec M t YT DO g s).

  Lemma ti_sortDT (a : tm1) :
    Spec.dlt_model.dlt_sortDT java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec M t DO g s a
    = KSD SD [] a.
  Proof. reflexivity. Qed.

  (* The object case: proved in Proofs/dlt_h_tot_obj.v. *)
  Hypothesis Hobj : forall o ty,
    In (o, ty) (Proofs.sort_with_check_agree.swc_eq_objs (col_eqs (pi_declare Yc js))) ->
    KSD SD [] (t_obj o ty) = Some (inl ty).

  Lemma ti_DO : inst_sch (delta_inst.dlo_pres DO) = map_src M
      /\ inst_sks (delta_inst.dlo_pres DO) = talg_sks YA.
  Proof.
    destruct (Proofs.delta_pres_obs_eqs.dpo_DO V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec M YT YA DO HD) as (E1 & E2 & _).
    split; assumption.
  Qed.

  Lemma ti_pdc_sig L : col_sig (pi_dec_collage (delta_inst.dlo_pres DO) L)
                     = ts_sig (sch_ts (map_dst M)).
  Proof.
    destruct ti_DO as [E _].
    destruct L; cbn [pi_dec_collage pi_declare col_sig inst_collage sch_collage];
      rewrite E, Hts; reflexivity.
  Qed.

  Lemma ti_pdc_sks L : col_sks (pi_dec_collage (delta_inst.dlo_pres DO) L)
                     = talg_sks YA.
  Proof.
    destruct ti_DO as [E1 E2].
    destruct L; cbn [pi_dec_collage pi_declare col_sks inst_collage sch_collage];
      rewrite E2; reflexivity.
  Qed.

  Lemma ti_HS : saturate En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel (map_dst M) Yc
                = run_ok YT.
  Proof.
    exact (Proofs.delta_pres_obs_eqs.dpo_HS (En1:=En1) (Fk1:=Fk1) (Att1:=Att1)
      En2_eq_dec Fk2_eq_dec dY fuel M t YT HR).
  Qed.

  Lemma ti_main c (E : V -> (nat + tm1)%type) (u : tm2) srt :
    Spec.dlt_model.dlt_good java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Obj_eq_dec
      M t YT DO g s c E ->
    kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec
      empty_set_eq_dec Obj_eq_dec En2_eq_dec SY c u = Some srt ->
    exists w, Spec.dlt_model.dlt_I Fk2_eq_dec YT E u = Some w /\ valid srt w.
  Proof.
    intros HG.
    refine (Proofs.dlt_h_tot_core.tot_gen V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec
      En2_eq_dec
      (Spec.dlt_model.dlt_FK Fk2_eq_dec YT) (Spec.dlt_model.dlt_GE Fk2_eq_dec YT)
      Spec.dlt_model.dlt_SKV Spec.dlt_model.dlt_AT valid SY c E
      _ _ _ _ _ _ _ _ _ _ _ _ u srt).
    - (* Hvar *) exact HG.
    - (* Hty *) intros ty w H. destruct w as [x|a]; [destruct H|]. exists a; reflexivity.
    - (* Hen *) intros en w H. destruct w as [x|a]; [|destruct H]. exists x; reflexivity.
    - (* Hsymv *)
      intros f ss r E1 rs HF.
      rewrite Proofs.sort_with_check_agree.swc_lk_sym in E1.
      cbn [pi_declare col_sig inst_collage sch_collage repr_pres inst_sch] in E1.
      destruct (Spec.base_sig.sym_lookup Ty Sym Sym_eq_dec f _) as [[dom cod]|] eqn:E2;
        [|discriminate E1].
      injection E1 as <- <-. cbn [fst snd] in HF |- *.
      cbn [Spec.dlt_model.dlt_valid]. rewrite ti_sortDT.
      rewrite Proofs.sort_with_check_agree.swc_ks_sym.
      rewrite Proofs.sort_with_check_agree.swc_lk_sym, ti_pdc_sig, E2. cbn [option_map fst snd].
      enough (EA : Proofs.sort_with_check_agree.swc_args_ok V_eq_dec Ty_eq_dec En1_eq_dec
                Sym_eq_dec Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec)
                (pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec SD [] rs (map inl dom) = true)
        by (rewrite EA; reflexivity).
      clear E2. revert dom HF. induction rs as [|a rs IH]; intros [|d dom] HF;
        inversion HF; subst; cbn [map Proofs.sort_with_check_agree.swc_args_ok];
        [reflexivity|].
      match goal with H : valid (inl d) (inr a) |- _ => rename H into Ha end.
      cbn [Spec.dlt_model.dlt_valid] in Ha. rewrite ti_sortDT in Ha. rewrite Ha.
      cbn [srt_eqb]. destruct (Ty_eq_dec d d) as [_|N]; [|contradiction N; reflexivity].
      cbn [andb]. apply IH. assumption.
    - (* Hattv *)
      intros a en r E1 x Hx.
      rewrite Proofs.sort_with_check_agree.swc_lk_att in E1.
      cbn [pi_declare col_atts inst_collage sch_collage repr_pres inst_sch] in E1.
      destruct (assoc_lookup Att2_eq_dec a _) as [[en0 ty]|] eqn:E2; [|discriminate E1].
      injection E1 as <- <-.
      apply (lk_some Att2_eq_dec) in E2.
      cbn [Spec.dlt_model.dlt_valid] in Hx |- *.
      rewrite ti_sortDT. unfold Spec.dlt_model.dlt_AT. cbn [kb_sort].
      rewrite Proofs.sort_with_check_agree.swc_lk_sk, ti_pdc_sks.
      destruct (Proofs.delta_pres_obs_eqs.dpo_in_sat_en En2_eq_dec YT _ x Hx) as (tx & Hrow).
      pose proof HT as (_ & _ & _ & Hatts & _).
      pose proof (Proofs.delta_pres_obs_eqs.dpo_att_gen V_eq_dec
        Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec pi_unit_eq_dec
        empty_set_eq_dec Obj_eq_dec (map_dst M) Yc YT YA HA
        a en0 ty x tx E2 (proj2 (Hatts a en0 ty (maps_to_in _ _ _ E2))) Hrow) as Hm.
      rewrite (proj2 (assoc_lookup_correct_proof _ _ (pi_ygen_eq_dec Att2_eq_dec) _ _ _) Hm).
      reflexivity.
    - (* Hfkv *)
      intros k en en' E1 x Hx.
      rewrite Proofs.sort_with_check_agree.swc_lk_fk in E1.
      cbn [pi_declare col_fks inst_collage sch_collage repr_pres inst_sch] in E1.
      destruct (assoc_lookup Fk2_eq_dec k _) as [[e1 e2]|] eqn:E2; [|discriminate E1].
      injection E1 as <- <-.
      apply (lk_some Fk2_eq_dec) in E2.
      cbn [Spec.dlt_model.dlt_valid] in Hx |- *.
      destruct (Proofs.delta_pres_obs_eqs.dpo_in_sat_en En2_eq_dec YT _ x Hx) as (tx & Hrow).
      destruct (Proofs.base_saturate.saturate_fk_total_proof _ _ _ _ _ _ _ _ _
        En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel (map_dst M) Yc YT x _ _ tx k ti_HS Hrow
        (Proofs.talg_nf_sorts.tns_maps_first Fk2_eq_dec _ _ _ E2)) as (y & ty & Ey & Hy).
      exists y. split.
      + unfold Spec.dlt_model.dlt_FK. exact Ey.
      + exact (Proofs.delta_pres_obs_eqs.dpo_in_sat_en_r En2_eq_dec YT _ _ _ Hy).
    - (* Hgenv *)
      intros [] r E1.
      rewrite Proofs.sort_with_check_agree.swc_lk_gen in E1.
      cbn [pi_declare col_gens inst_collage sch_collage repr_pres inst_gens app
           assoc_lookup option_map] in E1.
      destruct (pi_unit_eq_dec tt tt) as [_|N]; [|contradiction N; reflexivity].
      injection E1 as <-.
      destruct (Proofs.pi_repr.repr_gen_has_row_proof _ _ _ _ _ _ _ _ _
        En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel (map_dst M) tt t YT HR)
        as (x & tg & Ex & Hrow).
      exists x. split.
      + unfold Spec.dlt_model.dlt_GE. exact Ex.
      + cbn [Spec.dlt_model.dlt_valid].
        exact (Proofs.delta_pres_obs_eqs.dpo_in_sat_en_r En2_eq_dec YT _ _ _ Hrow).
    - (* Hskv *) intros [].
    - (* Hobjv *)
      intros o ty r E1.
      apply Proofs.sort_with_check_agree.swc_lk_obj in E1.
      destruct E1 as [E1 Hin]. injection E1 as E1. subst r.
      cbn [Spec.dlt_model.dlt_valid]. rewrite ti_sortDT.
      exact (Hobj o ty Hin).
    - (* Hsymshape *)
      intros f ss r E1.
      rewrite Proofs.sort_with_check_agree.swc_lk_sym in E1.
      destruct (Spec.base_sig.sym_lookup Ty Sym Sym_eq_dec f _) as [[dom cod]|];
        [|discriminate E1].
      injection E1 as <- _. cbn [fst].
      clear. induction dom as [|d dom IH]; constructor; [exists d; reflexivity|exact IH].
    - (* Hattshape *)
      intros a s0 r E1.
      rewrite Proofs.sort_with_check_agree.swc_lk_att in E1.
      destruct (assoc_lookup Att2_eq_dec a _) as [[en0 ty]|]; [|discriminate E1].
      injection E1 as <- _. exists en0; reflexivity.
    - (* Hfkshape *)
      intros k s0 r E1.
      rewrite Proofs.sort_with_check_agree.swc_lk_fk in E1.
      destruct (assoc_lookup Fk2_eq_dec k _) as [[e1 e2]|]; [|discriminate E1].
      injection E1 as <- <-. exists e1, e2; split; reflexivity.
  Qed.
End Inst.
