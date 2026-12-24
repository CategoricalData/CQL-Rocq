(* Piece pi-universal-nodup: helpers for
   s03_att_RL (Proofs/pi_universal_nodup_s03_Eatt.v).
   (Y) Delta's value of an attribute at the generator row of y(t) is the
       translation trans_x of M's term with the generator put in;
   (J) the path argument of an attribute, evaluated in J at a row of
       Delta_M(J), lands on a row of J that evaluates under h like the
       Pi side;
   (main) s03_att_RL's body. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.delta_inst Spec.base_talg Spec.base_collage Spec.base_saturate
  Spec.base_schema Proofs.pi_universal.
From CqlCoq Require Spec.pi_universal_nodup Spec.pi_universal Spec.pi_inst_complete
  Spec.base_transform Spec.base_transform_check Spec.base_mapping Spec.base_schema_check
  Spec.base_instance Spec.base_term_type Spec.base_saturate_correct Spec.pi_inst
  Spec.pi_fk_sound Spec.base_decide Spec.base_mapping_check
  Proofs.base_term_type Proofs.delta_inst_valid Proofs.pi_apply_all_sorted
  Proofs.pi_universal_nodup_yon1 Proofs.pi_universal_nodup_s09_lemmas
  Proofs.pi_universal_nodup_onto Proofs.pi_values_complete Proofs.pi_universal_nodup_s01
  Proofs.eval_id_law Proofs.base_saturate Proofs.pi_fk_path_comp_reduce
  Proofs.pi_universal_nodup_s08 Proofs.pi_universal_nodup_s02_lemmas
  Proofs.pi_rows_tf_valid Proofs.pi_universal_nodup_base Proofs.pi_fk_sound_wide_obs
  Proofs.pi_fk_path_comp_wide_long Proofs.pi_fk_path_comp
  Proofs.pi_fk_path_comp_wide_shift Proofs.pi_fk_path_comp_wide_kept.
From CqlCoq Require Proofs.pi_universal_nodup_s03_Efk Proofs.pi_universal_nodup_s03_Eatt_R
  Proofs.pi_universal_nodup_s06_atteqs Proofs.pi_fk_sound_wide_evalside
  Proofs.map_trans_respects_core Proofs.pi_universal_nodup_wide_bridge
  Proofs.pi_universal_nodup_claims Proofs.talg_nf_sorts Proofs.pi_repr.
Set Warnings "-register-all,-notation-for-abbreviation,-notation-overridden".

(* ------------------------------------------------------------------ *)
(* (Y)                                                                 *)
(* ------------------------------------------------------------------ *)

Section R2Y.
  Context {V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj : Type}.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable Fkd : forall x y : Fk, {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gd : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd : forall x y : Sk, {x = y} + {x <> y}.
  Variable A : Spec.base_talg.talg V Ty Sym Sk Att Obj.
  Variable T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable x : V.
  Variable g : Gen.
  Variable y0 : nat.
  Hypothesis Hg : Spec.base_saturate.sat_gen Fkd Gd T g = Some y0.

  Local Abbreviation stm := (Spec.base_schema.sch_term V Ty Sym Fk Att Obj).
  Local Abbreviation SUB p := (Spec.base_talg.subst1 Vd x
      (@t_gen V Ty Sym Fk Att Gen Sk Obj g) (Spec.base_collage.col_sch_lift p)).
  Local Abbreviation DAX p := (Spec.delta_inst.delta_att_x V Ty Sym En1 Fk1 Att1 En Fk Att
      Gen Sk Obj Fkd T p y0).
  Local Abbreviation DAY p := (Spec.delta_inst.delta_att_y V Ty Sym En1 Fk1 Att1 En Fk Att
      Gen Sk Obj Fkd Attd Skd A T p y0).

  Lemma r2y_x (p : stm) : forall y y',
    DAX p = Spec.delta_inst.dl_ok y ->
    Spec.base_talg.talg_nf Fkd Gd T (SUB p) = Some y' -> y = y'.
  Proof.
    induction p as [v|f args IH|b arg IH|k arg IH|e|s|c ty]
      using Proofs.pi_universal.pu_term_ind; intros y y' H1 H2.
    - cbn [Spec.delta_inst.delta_att_x] in H1. injection H1 as <-.
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1] in H2.
      destruct (Vd v x) as [_|_]; cbn [Spec.base_talg.talg_nf] in H2.
      + rewrite Hg in H2. injection H2 as <-. reflexivity.
      + discriminate H2.
    - discriminate H1.
    - discriminate H1.
    - cbn [Spec.delta_inst.delta_att_x] in H1.
      unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in H1.
      destruct (DAX arg) as [y1|w] eqn:Ey1; [|discriminate H1].
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1
           Spec.base_talg.talg_nf] in H2.
      destruct (Spec.base_talg.talg_nf Fkd Gd T (SUB arg)) as [y1'|] eqn:Ey1';
        [|discriminate H2].
      rewrite <- (IH y1 y1' eq_refl eq_refl) in H2.
      destruct (Spec.base_saturate.sat_fk Fkd T k y1); [|discriminate H1].
      injection H1 as <-. injection H2 as <-. reflexivity.
    - destruct e.
    - destruct s.
    - discriminate H1.
  Qed.

  Lemma r2y_y (u : stm) : forall ret l,
    DAY u = Spec.delta_inst.dl_ok ret ->
    Spec.base_talg.trans_x Fkd Gd T (SUB u) = Spec.base_talg.ta_ok l -> ret = l.
  Proof.
    induction u as [v|f args IH|b arg IH|k arg IH|e|s|c ty]
      using Proofs.pi_universal.pu_term_ind; intros ret l H1 H2.
    - discriminate H1.
    - cbn [Spec.delta_inst.delta_att_y] in H1.
      unfold Spec.delta_inst.dl_bind in H1.
      match type of H1 with
      | match ?G with _ => _ end = _ => destruct G as [rets|w] eqn:EG1; [|discriminate H1]
      end.
      injection H1 as <-.
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1 Spec.base_talg.trans_x] in H2.
      rewrite map_map in H2.
      match type of H2 with
      | match ?G with _ => _ end = _ => destruct G as [ls|w] eqn:EG2; [|discriminate H2]
      end.
      injection H2 as <-. f_equal.
      induction IH as [|u us Hu Hus IHus] in rets, ls, EG1, EG2 |- *.
      + cbn in EG1, EG2. injection EG1 as <-. injection EG2 as <-. reflexivity.
      + cbn in EG1. unfold Spec.delta_inst.dl_bind in EG1.
        destruct (DAY u) as [ru|w] eqn:Eu; [|discriminate EG1].
        match type of EG1 with
        | match ?G with _ => _ end = _ => destruct G as [rs|w] eqn:EG1'; [|discriminate EG1]
        end.
        injection EG1 as <-.
        cbn in EG2.
        destruct (Spec.base_talg.trans_x Fkd Gd T (SUB u)) as [lu|w] eqn:Elu;
          [|discriminate EG2].
        match type of EG2 with
        | match ?G with _ => _ end = _ => destruct G as [ls'|w] eqn:EG2'; [|discriminate EG2]
        end.
        injection EG2 as <-.
        rewrite (Hu ru lu ltac:(first [exact Eu|reflexivity]) ltac:(first [exact Elu|reflexivity])).
        rewrite (IHus rs ltac:(first [exact EG1'|reflexivity])
                   ls' ltac:(first [exact EG2'|reflexivity])). reflexivity.
    - cbn [Spec.delta_inst.delta_att_y] in H1.
      unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in H1.
      destruct (DAX arg) as [y|w] eqn:Ey; [|discriminate H1].
      unfold Spec.base_talg.talg_att_value in H1.
      destruct (Spec.base_talg.talg_gen_mem _ _ _ _); [|discriminate H1].
      injection H1 as <-.
      cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1 Spec.base_talg.trans_x] in H2.
      destruct (Spec.base_talg.talg_nf Fkd Gd T (SUB arg)) as [y'|] eqn:Ey';
        [|discriminate H2].
      injection H2 as <-.
      rewrite (r2y_x arg y y' Ey Ey'). reflexivity.
    - discriminate H1.
    - destruct e.
    - destruct s.
    - cbn [Spec.delta_inst.delta_att_y] in H1. injection H1 as <-.
      cbn in H2. injection H2 as <-. reflexivity.
  Qed.
End R2Y.

(* ------------------------------------------------------------------ *)
(* (J) and (main)                                                      *)
(* ------------------------------------------------------------------ *)

Lemma r2_forall2_forall {A B : Type} (R : A -> B -> Prop) (Q : A -> Prop) l m :
  (forall a b, R a b -> Q a) -> Forall2 R l m -> Forall Q l.
Proof. intros H HF. induction HF; constructor; eauto. Qed.

Section S03Att.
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
Variable dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
Variable fuelJ : nat.
Variable JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
Variable JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj.
Variable DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj.
Variable h : Spec.pi_universal.pu_hom En2 GenJ SkJ
               (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
Variable f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
               (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
               Gen Sk Obj.

Local Abbreviation SETTING := (Spec.pi_universal.pu_setting_pi java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o).
Local Abbreviation SETJ := (Spec.pi_universal.pu_setting_J
    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    M dJ fuelJ JP JT JA DJ).
Local Abbreviation HOMV := (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec
    IP o JP h).
Local Abbreviation FLAT := (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ) h).

Hypothesis Henum : Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum.
Hypothesis Hset : SETTING.
Hypothesis Hn1 : List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)).
Hypothesis Hn2 : List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)).
Hypothesis HJ : SETJ.
Hypothesis Hh : HOMV.
Hypothesis Hf : FLAT = Spec.pi_universal.pu_ok f.

Local Abbreviation stm := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
Local Abbreviation DS := (Spec.base_schema_check.sch_decls java_tys
                            (Spec.base_mapping.map_dst M)).
Local Abbreviation PFS x a u :=
  (Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x a u).
Local Abbreviation PUE u :=
  (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
     SkJ_eq_dec o h u).
Local Abbreviation DAX x0 p :=
  (Spec.delta_inst.delta_att_x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
     Fk2_eq_dec JT p x0).

(* (J): the path argument p, well sorted at entity e in the context
   x: t, evaluated in J at row x0 (of entity t, representative rx that
   h sends to the row a), is a row of J of entity e whose representative
   h sends where the Pi side sends p. *)
Lemma r2_pathJ (x : V) (t : En2) (x0 : nat) rx (a : En2 * nat) :
  In (x0, (t, rx)) (Spec.base_saturate.sat_rows JT) ->
  PUE rx = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row a) ->
  forall (p : stm) e,
    Spec.base_term_type.has_sort obj_test DS [] [(x, t)] p (Spec.base_term_type.s_en e) ->
    forall y b, DAX x0 p = Spec.delta_inst.dl_ok y ->
    PFS x a p = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row b) ->
    exists ry, In (y, (e, ry)) (Spec.base_saturate.sat_rows JT)
      /\ PUE ry = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row b).
Proof.
  intros Hx0 Erx p.
  pose proof HJ as (HJsch & HJwf & HdR & HSat & HJA & HD).
  pose proof (Proofs.pi_universal_nodup_yon1.pyo_sat_presents java_tys obj_test V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                Obj_eq_dec En2_eq_dec dJ fuelJ JP JT HdR HSat) as Hpr.
  destruct Hpr as (HN & HR & HC & HU & HFK & HG).
  induction p as [v|g0 args IH|c arg IH|k arg IH|g|s|c ty]
    using Proofs.pi_universal.pu_term_ind; intros e Hs y b H1 H2.
  - inversion Hs as [| v' e' Hm _ _ | | | | | |]; subst.
    destruct Hm as (l1 & l2 & E & _). destruct l1 as [|q l1]; cbn in E.
    + injection E as Ev Ee _. subst v e.
      cbn [Spec.delta_inst.delta_att_x] in H1. injection H1 as <-.
      cbn [Spec.pi_fk_sound.pfs_eval] in H2.
      destruct (V_eq_dec x x) as [_|_]; [|discriminate H2].
      injection H2 as <-. exists rx. split; [exact Hx0|exact Erx].
    + injection E as _ E. destruct l1; discriminate E.
  - inversion Hs.
  - inversion Hs.
  - inversion Hs as [| | | | | k' arg' en1 e' Hm Harg _ | |]; subst.
    cbn [Spec.delta_inst.delta_att_x] in H1.
    unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in H1.
    destruct (DAX x0 arg) as [y0|w] eqn:Ey0; [|discriminate H1].
    cbn [Spec.pi_fk_sound.pfs_eval] in H2.
    destruct (PFS x a arg) as [[r0|wa]|w] eqn:Ea; [|discriminate H2|discriminate H2].
    destruct (IH en1 Harg y0 r0 ltac:(first [exact Ey0|reflexivity])
                ltac:(first [exact Ea|reflexivity])) as (ry0 & In0 & Eu0).
    assert (Hp0 := Proofs.pi_universal_nodup_s09_lemmas.pun_s09_path_of_sort V Ty Sym En1
                     Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                     Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
                     M JP ry0 en1 HJsch (HR y0 en1 ry0 In0)).
    assert (Hp1 : Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP
                    (Spec.base_term.t_fk k ry0) e).
    { apply Proofs.pi_universal_nodup_onto.pun_path_fk with (t := en1); [exact Hp0|].
      apply Proofs.pi_universal_nodup_s09_lemmas.pun_s09_fks_from.
      rewrite Proofs.eval_id_law.key_lookup_assoc.
      apply (Proofs.base_term_type.assoc_lookup_correct_proof _ _ Fk2_eq_dec).
      exact Hm. }
    pose proof (Proofs.pi_universal_nodup_yon1.pyo_path_en V Ty Sym En1 Fk1 Att1 En2
                  Fk2 Att2 GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M JP HJsch _ e Hp1) as Hpe.
    destruct (HFK y0 en1 e ry0 k In0 Hpe) as (y1 & r1 & Ey1 & In1 & P1).
    rewrite Ey1 in H1. injection H1 as <-.
    assert (Efk : PUE (Spec.base_term.t_fk k ry0)
                  = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row b)).
    { cbn [Spec.pi_universal.pu_eval]. rewrite Eu0.
      destruct (Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
                  r0 (Spec.pi_inst.po_fks o)) as [l|]; [|discriminate H2].
      destruct (Spec.base_saturate.key_lookup Fk2_eq_dec k l) as [r'|];
        [|discriminate H2].
      injection H2 as <-. reflexivity. }
    pose proof (Proofs.pi_universal_nodup_yon1.pyo_provable_eq_with V Ty Sym En2 Fk2 Att2
                  GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP java_tys obj_test
                  _ _ P1) as Heq.
    destruct (Proofs.pi_universal_nodup_s01.pun_eval_sound_wide_step V Ty Sym En1 Fk1 Att1
                En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec
                Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI
                dY fuel size M IP o dJ fuelJ JP JT JA DJ h _ _ Henum Hset Hn1 Hn2 HJ Hh Heq)
      as (va & vb & Hva & Hvb & Hab).
    rewrite Efk in Hva. injection Hva as <-.
    destruct vb as [rb|ub]; cbn in Hab; [|destruct Hab]. subst rb.
    exists r1. split; [exact In1|exact Hvb].
  - destruct g.
  - destruct s.
  - inversion Hs.
Qed.

Local Abbreviation HSX x t u s :=
  (Spec.base_term_type.has_sort obj_test DS [] [(x, t)] u s).

Lemma r2_main : forall r en att ty img ret t1,
  In (r, en) (Spec.delta_inst.dlo_rows DJ) ->
  In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                  (Spec.base_mapping.map_src M) en) ->
  Spec.base_mapping.map_att_img Att1_eq_dec M att = Some img ->
  Spec.delta_inst.delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
    Fk2_eq_dec Att2_eq_dec SkJ_eq_dec JA JT (Spec.base_mapping.ai_term img) (snd r)
    = Spec.delta_inst.dl_ok ret ->
  Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj JT ret
    = Spec.delta_inst.dl_ok t1 ->
  exists w0 l,
    PUE t1 = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm w0)
    /\ Spec.base_transform.tf_apply (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
         (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f
         (Spec.base_term.t_att att (Spec.base_term.t_gen r))
       = inl l
    /\ Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP l w0.
Proof.
  intros r en att ty img ret t1 Hin Hat Himg Hret Ht1.
  pose proof HJ as (HJsch & HJwf & HdR & HSat & HJA & HD).
  assert (Hen : fst r = en).
  { refine (Proofs.pi_apply_all_sorted.paas_delta_gens V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M JT JA DJ HD r en _).
    assert (Hg : Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DJ)
                 = Spec.delta_inst.dlo_rows DJ).
    { unfold Spec.delta_inst.delta_inst in HD.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HD) as [rows [Er H1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e7 [E7 H3]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e9 [E9 H4]].
      cbv beta zeta in H4. injection H4 as <-. reflexivity. }
    rewrite Hg. exact Hin. }
  destruct r as [en0 x0]. cbn [fst snd] in Hen, Hret. subst en0.
  destruct (Proofs.pi_universal_nodup_s03_Efk.s03fk_img V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o dJ fuelJ JP JT JA DJ h f HJ Hf
              (en, x0) en Hin) as (u & Hu & Hiu).
  destruct (Proofs.pi_universal_nodup_s03_Efk.s03fk_fgen_inv V Ty Sym En1 Fk1 Att1 En2 Fk2
              Att2 Gen Sk GenJ SkJ Obj En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              GenJ_eq_dec SkJ_eq_dec o JT h _ _ Hu)
    as (a & P & alpha & xg & Ea & HPa & Hal & Hxg & Hug).
  cbn [fst snd] in Ea, Hug.
  destruct (Proofs.pi_universal_nodup_s03_Efk.s03fk_rowA V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
              dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h Hset Hn2 HJ Hh en x0 Hin)
    as (t & Hmt & Hx & a0 & al0 & Ea0 & Ht & _).
  rewrite Ea in Ea0. injection Ea0 as <-.
  destruct a as [t0 j]. cbn [fst snd] in Ht, HPa, Hal. subst t0.
  pose proof Hset as (HSs & HSd & Hts & HW & Hre & Hsch & Hiw & HdI & HdY & Hpi).
  (* M's term for att *)
  assert (Hat1 : In (att, (en, ty)) (Spec.base_saturate.first_keys Att1_eq_dec
                   (Spec.base_schema.sch_atts (Spec.base_mapping.map_src M)))).
  { unfold Spec.base_talg.atts_from in Hat. apply in_map_iff in Hat.
    destruct Hat as ([a0 [e0 t0]] & E0 & H0). apply filter_In in H0.
    destruct H0 as [H0 H1]. cbn [fst snd] in E0, H1. injection E0 as -> ->.
    destruct (En1_eq_dec e0 en) as [->|_]; [exact H0|discriminate H1]. }
  pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hat1) as Ek.
  rewrite Proofs.eval_id_law.key_lookup_assoc in Ek.
  destruct (@Proofs.map_trans_respects_core.att_step _ _ _ _ _ _ _ _ _ _ _ En1_eq_dec
              Att1_eq_dec java_tys obj_test fk_var M HW att en ty Ek)
    as (img' & Himg' & _ & Hmen & Hsort).
  rewrite Himg in Himg'. injection Himg' as <-.
  rewrite Hmt in Hmen. injection Hmen as Ete.
  unfold Spec.base_mapping_check.dst_decls in Hsort.
  rewrite <- Ete in Hsort.
  (* the Pi side *)
  destruct (Proofs.pi_fk_sound_wide_evalside.es_main V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t j P alpha
              (Spec.base_mapping.ai_var img) Hpi HdI HdY Hsch Hts Hn1 Hn2
    (Proofs.pi_fk_path_comp_wide_long.pflw_fixed_step_proof V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dI dY fuel size M IP o fk_var
    (Proofs.pi_fk_path_comp.pfc_faithful_all V Ty Sym En1 Fk1 Att1 En2 Fk2
       Att2 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
       Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M)
    (Proofs.pi_fk_path_comp_wide_shift.pflw_shift_all_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
       Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
       Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o)
    (Proofs.pi_fk_path_comp_wide_kept.pflw_kept_all_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
       Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
       Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o)
    Hset) HPa Hal (Spec.base_mapping.ai_term img) ty Hsort)
    as (aval & rref & Hpev & Href & Hwide & _).
  (* the J side *)
  pose proof (Proofs.pi_universal_nodup_yon1.pyo_sat_presents java_tys obj_test V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                Obj_eq_dec En2_eq_dec dJ fuelJ JP JT HdR HSat) as (HN & _).
  destruct (Proofs.pi_values_complete.pvc_en_rows V Ty Sym En2 Fk2 Att2 GenJ SkJ Obj
              En2_eq_dec JT x0 t Hx) as (rx & Hrx0).
  assert (Hrx : Spec.base_saturate.sat_repr JT x0 = Some rx).
  { unfold Spec.base_saturate.sat_repr.
    rewrite (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ HN Hrx0). reflexivity. }
  assert (Erx : PUE rx = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t, j))).
  { unfold Spec.pi_universal.pu_eval_row in Ea. rewrite Hrx in Ea.
    destruct (PUE rx) as [[r0|v]|w]; try discriminate Ea.
    injection Ea as ->. reflexivity. }
  set (xv := Spec.base_mapping.ai_var img) in *.
  assert (HQatt : forall b arg,
            (exists s, HSX xv t (@Spec.base_term.t_att _ _ _ _ _ _ _ _ b arg) s) ->
            exists e, HSX xv t arg (Spec.base_term_type.s_en e)).
  { intros b arg [s Hs]. inversion Hs; subst. eexists; eassumption. }
  assert (HQsym : forall g args,
            (exists s, HSX xv t (@Spec.base_term.t_sym _ _ _ _ _ _ _ _ g args) s) ->
            Forall (fun v => exists s, HSX xv t v s) args).
  { intros g args [s Hs]. inversion Hs; subst.
    eapply r2_forall2_forall; [|eassumption].
    intros a1 b1 H0. exists (Spec.base_term_type.s_ty b1). exact H0. }
  assert (HPATH : forall (p : stm) y b,
            (exists e, HSX xv t p (Spec.base_term_type.s_en e)) ->
            DAX x0 p = Spec.delta_inst.dl_ok y ->
            PFS xv (t, j) p = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row b) ->
            exists ry, Spec.base_saturate.sat_repr JT y = Some ry
              /\ PUE ry = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row b)).
  { intros p y b [e He] H1 H2.
    destruct (r2_pathJ xv t x0 rx (t, j) Hrx0 Erx p e He y b H1 H2) as (ry & Iny & Ery).
    exists ry. split; [|exact Ery].
    unfold Spec.base_saturate.sat_repr.
    rewrite (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ HN Iny). reflexivity. }
  pose proof (Proofs.pi_universal_nodup_s03_Eatt_R.s03R_eval V_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h JA JT x0 xv (t, j)
                (fun v => exists s, HSX xv t v s)
                (fun v => exists e, HSX xv t v (Spec.base_term_type.s_en e))
                HQatt HQsym HPATH (Spec.base_mapping.ai_term img)
                (ex_intro _ _ Hsort) ret t1 aval Hret Ht1 Hpev) as HJ1.
  (* the Delta_M(y t) side *)
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpi HPa)
    as (_ & HPin & HRT & YA & HDP).
  destruct (Proofs.pi_universal_nodup_s08.repr_first En2_eq_dec Fk2_eq_dec
              Spec.pi_inst.pi_unit_eq_dec (Spec.base_mapping.map_dst M) tt t dY fuel
              (Spec.pi_inst.pp_ytab P) HRT) as (G0 & R0 & I0).
  rewrite G0 in Hxg. injection Hxg as <-.
  assert (Hen1 : In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
  { exact (proj1 (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD) Hin)). }
  assert (HrowP : In ((en, 0), en) (Spec.delta_inst.dlo_rows (Spec.pi_inst.pp_delta P))).
  { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDP)).
    split; [exact Hen1|]. exists t, 0. split; [exact Hmt|]. split; [|reflexivity].
    exact (Proofs.pi_universal_nodup_s02_lemmas.s02_rows_en En2_eq_dec _ _ _ _ I0). }
  destruct (Proofs.pi_universal_nodup_s06_atteqs.p6a_att_eq V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
              M (Spec.pi_inst.pp_ytab P) YA (Spec.pi_inst.pp_delta P) (en, 0) en att ty
              HDP HrowP Hat) as (vY & eY & HvY & HeY & HeqY).
  unfold Spec.delta_inst.delta_att in HvY.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HvY) as [i1 [Ei1 Hv0]].
  apply Proofs.delta_inst_valid.dl_of_option_ok in Ei1.
  rewrite Himg in Ei1. injection Ei1 as <-. cbv beta in Hv0. cbn [snd] in Hv0.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv0) as [aY [HaY Hv1]].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv1) as [bY [HbY Hv2]].
  destruct (Proofs.pi_repr.repr_ok_is_saturation_proof _ _ _ _ _ _ _ _ _ En2_eq_dec
              Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel _ tt t _ HRT) as [_ HSYi].
  pose proof (fun i u0 =>
    Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      i u0 HSYi) as HNFY.
  pose proof (Proofs.pi_universal_nodup_s06_atteqs.p6a_rt Fk2_eq_dec Att2_eq_dec
                Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
                (Spec.pi_inst.pp_ytab P) YA HNFY
                (Spec.base_mapping.ai_term img) 0 aY bY vY HaY HbY Hv2) as ->.
  destruct Href as (l0 & b0 & Hl0 & Hb0 & Hr0).
  pose proof (r2y_y V_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                Spec.base_talg.empty_set_eq_dec YA (Spec.pi_inst.pp_ytab P) xv tt 0 G0
                (Spec.base_mapping.ai_term img) aY l0 HaY Hl0) as ->.
  rewrite Hb0 in HeY. injection HeY as <-.
  destruct (Proofs.pi_rows_tf_valid.pi_rows_tf_valid_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
              Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o P alpha
              Hset HPin (nth_error_In _ _ Hal)) as (Hsrc & _ & _ & _ & Hresp).
  destruct (Hresp _ ltac:(rewrite Hsrc; exact HeqY)) as (l' & r0 & (Hl & Hr) & HeqI).
  assert (Hug2 : Spec.base_transform.tf_gen_img (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                   (Spec.pi_inst.pe_tf alpha) (en, 0) = Some u) by exact Hug.
  unfold Spec.base_transform_check.tfc_trans in Hl, Hr.
  cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs] in Hl, Hr.
  cbn [Spec.base_transform.tf_apply] in Hl.
  rewrite Hug2 in Hl. injection Hl as <-.
  rewrite Hr0 in Hr. injection Hr as <-.
  pose proof (Proofs.pi_universal_nodup_base.pun_eqI_pic V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o _ _ Hset HeqI)
    as Hpic1.
  pose proof (Proofs.pi_universal_nodup_wide_bridge.pwb_lit_pic java_tys obj_test
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec IP aval rref Hwide) as Hpic2.
  exists aval, (Spec.base_term.t_att att u). split; [exact HJ1|]. split.
  - cbn [Spec.base_transform.tf_apply]. rewrite Hiu. reflexivity.
  - exact (Proofs.pi_universal_nodup_claims.pun_pic_trans V Ty Sym En1 Fk1 Att1 Gen Sk Obj
             Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
             Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP _ rref aval Hpic1
             (Proofs.pi_universal_nodup_claims.pun_pic_symm V Ty Sym En1 Fk1 Att1 Gen Sk
                Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP aval rref Hpic2)).
Qed.

End S03Att.
Print Assumptions r2_main.
