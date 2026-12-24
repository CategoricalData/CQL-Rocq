(* Helper for step s03 of pi-universal-nodup: every equation
   of Delta_M(J) is an fk, an attribute or a type-algebra equation (ge_cls of
   Proofs/delta_pres_shift_eqs_gap_eqs.v without its trivial case, which
   cannot occur: delta_eq_if l l = []). All Qed. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_transform
  Spec.base_saturate_correct Spec.pi_inst Spec.prov_eq_cong_declared
  Spec.delta_inst.
From CqlCoq Require Spec.base_talg Spec.base_mapping Spec.base_saturate
  Spec.base_schema Spec.delta_pres_shift_eqs Spec.pi_fk_path_comp.
From CqlCoq Require Proofs.delta_pres_shift_eqs_gap_struct Proofs.base_term
  Proofs.prov_eq_transform_cong Proofs.delta_inst_valid
  Proofs.delta_pres_shift_eqs_gap_vals Proofs.delta_pres_shift_eqs_reduce
  Proofs.delta_pres_shift_eqs_reduce2 Proofs.map_trans_respects_tables
  Proofs.declare_monotone Proofs.delta_pres_obs_eqs Proofs.ytab_nf_compose_b
  Proofs.delta_pres_shift_eqs_row Proofs.base_decide_sound.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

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

  Lemma s03_eq_if_refl (l : TM1) ie : ~ In ie (EQIF l l).
  Proof.
    unfold delta_eq_if.
    destruct (delta_term_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l l) eqn:E.
    - intros [].
    - exfalso. unfold delta_term_eqb in E.
      rewrite (proj2 (Proofs.base_term.term_eqb_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l l)
                 eq_refl) in E.
      discriminate E.
  Qed.

  Lemma s03_cls M J A out ie :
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
      cbv beta in Hq. exfalso. exact (s03_eq_if_refl _ _ Hq). }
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
      cbn in Ea. injection Ea as <-. exfalso. exact (s03_eq_if_refl _ _ Hie4).
  Qed.

  (* tf_respects_eqs for a transform out of Delta_M(J), from its three
     kinds of equations. *)
  Lemma s03_resp_of_cases {Gen2 Sk2 : Type} M J A out
      (Rd : forall x y : delta_row En1, {x = y} + {x <> y})
      (Yd : forall x y : Spec.base_talg.talg_gen Sk Att2, {x = y} + {x <> y})
      (R : term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj -> term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj -> Prop)
      (f : transform V Ty En1 Sym Fk1 Att1 (delta_row En1)
             (Spec.base_talg.talg_gen Sk Att2) Gen2 Sk2 Obj) :
    DI M J A = dl_ok out ->
    tf_src f = dlo_pres out ->
    (forall r en k e2 r',
       In (r, en) (dlo_rows out) ->
       In (k, e2) (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                     (Spec.base_mapping.map_src M) en) ->
       DFK M J k r = dl_ok r' ->
       exists l r0, Spec.base_transform_check.tfc_images Rd Yd f
                      (BIE (t_fk k (t_gen r)) (t_gen r')) l r0 /\ R l r0) ->
    (forall r en att ty v em,
       In (r, en) (dlo_rows out) ->
       In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                       (Spec.base_mapping.map_src M) en) ->
       DATT M J A att r = dl_ok v ->
       EMB v = dl_ok em ->
       exists l r0, Spec.base_transform_check.tfc_images Rd Yd f
                      (BIE (t_att att (t_gen r)) em) l r0 /\ R l r0) ->
    (forall a b ea eb,
       In (a, b) (Spec.base_talg.talg_eqs A) ->
       EMB a = dl_ok ea -> EMB b = dl_ok eb ->
       exists l r0, Spec.base_transform_check.tfc_images Rd Yd f
                      (BIE ea eb) l r0 /\ R l r0) ->
    Spec.base_transform_check.tf_respects_eqs Rd Yd R f.
  Proof.
    intros HD Hsrc Hfk Hat Htg ie Hie. rewrite Hsrc in Hie.
    destruct (s03_cls M J A out ie HD Hie)
      as [(r & en & k & e2 & r' & H1 & H2 & H3 & ->)
         |[(r & en & att & ty & v & em & H1 & H2 & H3 & H4 & ->)
          |(a & b & ea & eb & H1 & H2 & H3 & ->)]].
    - exact (Hfk r en k e2 r' H1 H2 H3).
    - exact (Hat r en att ty v em H1 H2 H3 H4).
    - exact (Htg a b ea eb H1 H2 H3).
  Qed.
End Inst.

Print Assumptions s03_cls.
Print Assumptions s03_resp_of_cases.
