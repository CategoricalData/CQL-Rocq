(* Print Assumptions at the end reports "Closed under the global context". *)
(* Gap dpse_gap_vals of piece delta-pres-shift-eqs: every external value on a collage equation of Dm is either
   accepted (so in dpse_dm_values Dm) or on a collage equation of D. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.delta_inst.
From CqlCoq Require Spec.base_term_type Spec.base_talg Spec.base_collage
  Spec.base_mapping Spec.base_saturate Spec.base_instance Spec.base_schema
  Spec.pi_universal Spec.delta_pres_shift_eqs Spec.pi_types Spec.pi_inst.
From CqlCoq Require Proofs.delta_pres_shift_eqs_reduce2 Proofs.delta_pres_obs_eqs
  Proofs.delta_inst_valid Proofs.sigma_pointwise_types_lpa Proofs.base_term
  Proofs.base_term_type Proofs.delta_pres_shift_eqs_row Proofs.ytab_nf_compose_b
  Proofs.delta_pres_shift_eqs_reduce.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Local Notation objs := Spec.base_collage.term_objs.

(* The external values of a term, not counting those under an attribute
   or a foreign key. *)
Fixpoint dgv_nobjs {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t} : list (Obj * Ty) :=
  match t with
  | t_obj o ty => [(o, ty)]
  | t_sym _ args => flat_map dgv_nobjs args
  | _ => []
  end.

Lemma dgv_dl_map_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X Y : Type}
    (f : X -> delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Y)
    (l : list X) (bs : list Y) (b : Y) :
  dl_map f l = dl_ok bs -> In b bs -> exists a, In a l /\ f a = dl_ok b.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H Hb.
  - cbn in H. injection H as <-. destruct Hb.
  - cbn in H. destruct (f a) as [b0|w] eqn:Ef; [|discriminate].
    destruct (dl_map f l) as [bs0|w] eqn:El; [|discriminate].
    injection H as <-. destruct Hb as [<-|Hb].
    + exists a. split; [left; reflexivity|exact Ef].
    + destruct (IH bs0 eq_refl Hb) as (a0 & Ha & Fa).
      exists a0. split; [right; exact Ha|exact Fa].
Qed.

Section Terms.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj.
  Variable J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.

  Local Abbreviation run X := (delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X).
  Local Abbreviation STM := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation TTM := (Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj).
  Local Abbreviation TM2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation TM1 := (term V Ty Sym Fk1 Att1 (delta_row En1)
                               (Spec.base_talg.talg_gen Sk Att2) Obj).
  Local Abbreviation ATY := (delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                               Fk2_eq_dec Att2_eq_dec Sk_eq_dec A J).
  Local Abbreviation RPT := (delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj J).
  Local Abbreviation IY := (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec A J).
  Local Abbreviation EMB := (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  Definition dgv_goA (x : nat) : list STM -> run (list TTM) :=
    fix go ts := match ts with
      | [] => dl_ok []
      | u :: us => dl_bind (ATY u x) (fun u' => dl_bind (go us) (fun us' => dl_ok (u' :: us')))
      end.
  Lemma dgv_ATY_sym f args x :
    ATY (t_sym f args) x = dl_bind (dgv_goA x args) (fun a => dl_ok (t_sym f a)).
  Proof. reflexivity. Qed.

  Definition dgv_goR : list TTM -> run (list TM2) :=
    fix go ts := match ts with
      | [] => dl_ok []
      | u :: us => dl_bind (RPT u) (fun u' => dl_bind (go us) (fun us' => dl_ok (u' :: us')))
      end.
  Lemma dgv_RPT_sym f args :
    RPT (t_sym f args) = dl_bind (dgv_goR args) (fun a => dl_ok (t_sym f a)).
  Proof. reflexivity. Qed.

  Definition dgv_goY : list TM2 -> run (list TTM) :=
    fix go ts := match ts with
      | [] => dl_ok []
      | u :: us => dl_bind (IY u) (fun u' => dl_bind (go us) (fun us' => dl_ok (u' :: us')))
      end.
  Lemma dgv_IY_sym f args :
    IY (t_sym f args) = dl_bind (dgv_goY args) (fun a => dl_ok (t_sym f a)).
  Proof. reflexivity. Qed.

  Definition dgv_goE : list TTM -> run (list TM1) :=
    fix go ts := match ts with
      | [] => dl_ok []
      | u :: us => dl_bind (EMB u) (fun u' => dl_bind (go us) (fun us' => dl_ok (u' :: us')))
      end.
  Lemma dgv_EMB_sym f args :
    EMB (t_sym f args) = dl_bind (dgv_goE args) (fun a => dl_ok (t_sym f a)).
  Proof. reflexivity. Qed.

  Lemma dgv_att_value_objs x a (v : TTM) :
    Spec.base_talg.talg_att_value Att2_eq_dec Sk_eq_dec A x a = Some v -> objs v = [].
  Proof.
    unfold Spec.base_talg.talg_att_value.
    match goal with |- context [if ?b then _ else _] => destruct b end;
      intro H; [injection H as <-; reflexivity|discriminate].
  Qed.

  Lemma dgv_sk_value_objs s (v : TTM) :
    Spec.base_talg.talg_sk_value Att2_eq_dec Sk_eq_dec A s = Some v -> objs v = [].
  Proof.
    unfold Spec.base_talg.talg_sk_value.
    match goal with |- context [if ?b then _ else _] => destruct b end;
      intro H; [injection H as <-; reflexivity|discriminate].
  Qed.

  Lemma dgv_aty x : forall (s : STM) (y : TTM), ATY s x = dl_ok y -> objs y = dgv_nobjs s.
  Proof.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - intros v y H. discriminate H.
    - intros f args HF y H. rewrite dgv_ATY_sym in H.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [ys [E H1]].
      injection H1 as <-. cbn.
      clear H. revert ys E. induction HF as [|u us Hu HF IH]; intros ys E.
      + injection E as <-. reflexivity.
      + cbn [dgv_goA] in E.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E) as [u' [Eu E1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1) as [us' [Eus E2]].
        injection E2 as <-. cbn. rewrite (Hu u' Eu), (IH us' Eus). reflexivity.
    - intros a arg _ y H. cbn [delta_att_y] in H.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [z [_ H1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in H1.
      exact (dgv_att_value_objs _ _ _ H1).
    - intros k arg _ y H. discriminate H.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty y H. cbn [delta_att_y] in H. injection H as <-. reflexivity.
  Qed.

  Lemma dgv_rpt : forall (y : TTM) (u : TM2), RPT y = dl_ok u -> dgv_nobjs u = objs y.
  Proof.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - intros v u H. discriminate H.
    - intros f args HF u H. rewrite dgv_RPT_sym in H.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [us [E H1]].
      injection H1 as <-. cbn.
      clear H. revert us E. induction HF as [|w ws Hw HF IH]; intros us E.
      + injection E as <-. reflexivity.
      + cbn [dgv_goR] in E.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E) as [u' [Eu E1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1) as [us' [Eus E2]].
        injection E2 as <-. cbn. rewrite (Hw u' Eu), (IH us' Eus). reflexivity.
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros [s|[x a]] u H; cbn [delta_reprT] in H.
      + injection H as <-. reflexivity.
      + destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [r [_ H1]].
        injection H1 as <-. reflexivity.
    - intros o ty u H. cbn [delta_reprT] in H. injection H as <-. reflexivity.
  Qed.

  Lemma dgv_iy : forall (u : TM2) (v : TTM), IY u = dl_ok v -> objs v = dgv_nobjs u.
  Proof.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - intros w v H. cbn [delta_intoY] in H. injection H as <-. reflexivity.
    - intros f args HF v H. rewrite dgv_IY_sym in H.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [vs [E H1]].
      injection H1 as <-. cbn.
      clear H. revert vs E. induction HF as [|w ws Hw HF IH]; intros vs E.
      + injection E as <-. reflexivity.
      + cbn [dgv_goY] in E.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E) as [u' [Eu E1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1) as [us' [Eus E2]].
        injection E2 as <-. cbn. rewrite (Hw u' Eu), (IH us' Eus). reflexivity.
    - intros a arg _ v H. cbn [delta_intoY] in H.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [z [_ H1]].
      apply Proofs.delta_inst_valid.dl_of_option_ok in H1.
      exact (dgv_att_value_objs _ _ _ H1).
    - intros k arg _ v H. discriminate H.
    - intros g v H. discriminate H.
    - intros s v H. cbn [delta_intoY] in H.
      apply Proofs.delta_inst_valid.dl_of_option_ok in H.
      exact (dgv_sk_value_objs _ _ H).
    - intros o ty v H. cbn [delta_intoY] in H. injection H as <-. reflexivity.
  Qed.

  Lemma dgv_emb : forall (y : TTM) (e : TM1), EMB y = dl_ok e -> objs e = objs y.
  Proof.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - intros v e H. discriminate H.
    - intros f args HF e H. rewrite dgv_EMB_sym in H.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [es [E H1]].
      injection H1 as <-. cbn.
      clear H. revert es E. induction HF as [|w ws Hw HF IH]; intros es E.
      + injection E as <-. reflexivity.
      + cbn [dgv_goE] in E.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E) as [u' [Eu E1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ E1) as [us' [Eus E2]].
        injection E2 as <-. cbn. rewrite (Hw u' Eu), (IH us' Eus). reflexivity.
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros s e H. cbn [delta_embed] in H. injection H as <-. reflexivity.
    - intros o ty e H. cbn [delta_embed] in H. injection H as <-. reflexivity.
  Qed.

  Lemma dgv_att_objs M att (r : delta_row En1) (v : TTM) (e : TM1) :
    delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec M J A att r = dl_ok v ->
    EMB v = dl_ok e ->
    exists img, Spec.base_mapping.map_att_img Att1_eq_dec M att = Some img /\
                objs e = dgv_nobjs (Spec.base_mapping.ai_term img).
  Proof.
    intros H He. unfold delta_att in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [img [Ei H1]].
    apply Proofs.delta_inst_valid.dl_of_option_ok in Ei.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [y [Ey H2]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [u [Eu Ev]].
    exists img. split; [exact Ei|].
    rewrite (dgv_emb _ _ He), (dgv_iy _ _ Ev), (dgv_rpt _ _ Eu).
    exact (dgv_aty _ _ _ Ey).
  Qed.
End Terms.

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

  Lemma dgv_eq_if_in (l r : TM1) ie :
    In ie (EQIF l r) -> ie = Spec.base_instance.Build_inst_eq l r.
  Proof.
    unfold delta_eq_if. destruct (delta_term_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r).
    - intros [].
    - intros [<-|[]]. reflexivity.
  Qed.

  Lemma dgv_eq_if_keep (l r : TM1) p :
    In p (objs r) -> objs l = [] -> In (Spec.base_instance.Build_inst_eq l r) (EQIF l r).
  Proof.
    intros Hp Hl. unfold delta_eq_if.
    destruct (delta_term_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r) eqn:E.
    - unfold delta_term_eqb in E.
      apply (proj1 (Proofs.base_term.term_eqb_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r))
        in E.
      subst r. rewrite Hl in Hp. destruct Hp.
    - left. reflexivity.
  Qed.

  Lemma dgv_cls M J A out ie p :
    DI M J A = dl_ok out ->
    In ie (Spec.base_instance.inst_eqs (dlo_pres out)) ->
    In p (objs (Spec.base_instance.ieq_lhs ie) ++ objs (Spec.base_instance.ieq_rhs ie)) ->
    (exists l r, In (l, r) (Spec.base_talg.talg_eqs A) /\ In p (objs l ++ objs r)) \/
    (exists r en att ty img,
        In (r, en) (dlo_rows out) /\
        In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                        (Spec.base_mapping.map_src M) en) /\
        Spec.base_mapping.map_att_img Att1_eq_dec M att = Some img /\
        In p (dgv_nobjs (Spec.base_mapping.ai_term img))).
  Proof.
    intros H Hie Hp. unfold delta_inst in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [rows [Er H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e1 [E1 H3]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e2 [E2 H4]].
    cbv beta zeta in H4. injection H4 as <-.
    cbn [dlo_pres dlo_rows Spec.base_instance.inst_eqs] in Hie |- *.
    destruct (in_app_or _ _ _ Hie) as [Hg|Hie2].
    { apply in_flat_map in Hg. destruct Hg as [q [_ Hq]].
      cbv beta in Hq. apply dgv_eq_if_in in Hq. subst ie. cbn in Hp. destruct Hp. }
    destruct (in_app_or _ _ _ Hie2) as [Hrw|Hie3].
    { apply in_flat_map in Hrw. destruct Hrw as [d [Hd Hied]].
      destruct (dgv_dl_map_inv _ _ _ _ Ed Hd) as [[r en] [Hre Erd]].
      cbn [fst snd] in Erd. unfold delta_row_data in Erd.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Erd) as [fks [Efk R1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ R1) as [atts [Eat R2]].
      cbv beta zeta in R2. injection R2 as <-. cbn [snd] in Hied.
      destruct (in_app_or _ _ _ Hied) as [Hf|Ha].
      - apply in_flat_map in Hf. destruct Hf as [q [_ Hq]].
        cbv beta in Hq. apply dgv_eq_if_in in Hq. subst ie. cbn in Hp. destruct Hp.
      - apply in_flat_map in Ha. destruct Ha as [q [Hq Hqi]].
        cbv beta in Hqi. apply dgv_eq_if_in in Hqi. subst ie.
        destruct (dgv_dl_map_inv _ _ _ _ Eat Hq) as [[att ty] [Hat Eq]].
        cbn [fst] in Eq.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eq) as [v [Ev Q1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Q1) as [e [Ee Q2]].
        injection Q2 as <-.
        cbn [fst snd Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs] in Hp.
        destruct (dgv_att_objs Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                    A J M att r v e Ev Ee) as [img [Ei Eo]].
        right. exists r, en, att, ty, img.
        split; [exact Hre|]. split; [exact Hat|]. split; [exact Ei|].
        rewrite <- Eo. exact Hp. }
    destruct (in_app_or _ _ _ Hie3) as [Hc|Hc]; apply in_concat in Hc;
      destruct Hc as [l1 [Hl1 Hie4]].
    - destruct (dgv_dl_map_inv _ _ _ _ E1 Hl1) as [[a b] [Hab Eab]].
      cbn [fst snd] in Eab.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eab) as [a' [Ea Q1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Q1) as [b' [Eb Q2]].
      injection Q2 as <-. apply dgv_eq_if_in in Hie4. subst ie.
      cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs] in Hp.
      rewrite (dgv_emb _ _ Ea), (dgv_emb _ _ Eb) in Hp.
      left. exists a, b. split; [exact Hab|exact Hp].
    - destruct (dgv_dl_map_inv _ _ _ _ E2 Hl1) as [[s ty] [_ Es]].
      cbn [fst snd] in Es.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Es) as [a' [Ea Q1]].
      injection Q1 as <-. apply dgv_eq_if_in in Hie4. subst ie.
      cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs] in Hp.
      rewrite (dgv_emb _ _ Ea) in Hp. cbn in Hp. destruct Hp.
  Qed.

  Lemma dgv_back M J A out r en att ty img p :
    DI M J A = dl_ok out ->
    In (r, en) (dlo_rows out) ->
    In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                    (Spec.base_mapping.map_src M) en) ->
    Spec.base_mapping.map_att_img Att1_eq_dec M att = Some img ->
    In p (dgv_nobjs (Spec.base_mapping.ai_term img)) ->
    exists ie, In ie (Spec.base_instance.inst_eqs (dlo_pres out)) /\
      In p (objs (Spec.base_instance.ieq_lhs ie) ++ objs (Spec.base_instance.ieq_rhs ie)).
  Proof.
    intros H Hr Hat Hi Hp. unfold delta_inst in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [rows [Er H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e1 [E1 H3]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e2 [E2 H4]].
    cbv beta zeta in H4. injection H4 as <-.
    cbn [dlo_pres dlo_rows Spec.base_instance.inst_eqs] in Hr |- *.
    destruct (Proofs.delta_pres_obs_eqs.dpo_dl_map_in _ _ _ (r, en) Ed Hr) as [d [Ed1 Hd]].
    cbn [fst snd] in Ed1. unfold delta_row_data in Ed1.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Ed1) as [fks [Efk R1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ R1) as [atts [Eat R2]].
    cbv beta zeta in R2. injection R2 as <-.
    destruct (Proofs.delta_pres_obs_eqs.dpo_dl_map_in _ _ _ (att, ty) Eat Hat) as [q [Eq Hq]].
    cbn [fst] in Eq.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eq) as [v [Ev Q1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Q1) as [e [Ee Q2]].
    injection Q2 as <-.
    destruct (dgv_att_objs Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                A J M att r v e Ev Ee) as [img' [Ei Eo]].
    rewrite Hi in Ei. injection Ei as <-.
    exists (Spec.base_instance.Build_inst_eq (t_att att (t_gen r)) e). split.
    - apply in_or_app. right. apply in_or_app. left.
      apply in_flat_map. eexists. split; [exact Hd|]. cbn [snd].
      apply in_or_app. right. apply in_flat_map. exists ((att, v), e).
      split; [exact Hq|]. cbn [fst snd].
      apply (dgv_eq_if_keep _ _ p); [rewrite Eo; exact Hp|reflexivity].
    - cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs].
      apply in_or_app. right. rewrite Eo. exact Hp.
  Qed.
End Inst.

Lemma dgv_sat_en_r {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) en x tx :
  In (x, (en, tx)) (Spec.base_saturate.sat_rows T) ->
  In x (Spec.base_saturate.sat_en En_eq_dec T en).
Proof.
  intro H. unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of.
  apply in_map_iff. exists (x, tx). split; [reflexivity|].
  apply in_map_iff. exists (x, (en, tx)). split; [reflexivity|].
  apply filter_In. split; [exact H|]. cbn [fst snd].
  destruct (En_eq_dec en en) as [_|N]; [reflexivity|contradiction N; reflexivity].
Qed.

Lemma dpse_gap_vals_proof : Proofs.delta_pres_shift_eqs_reduce2.dpse_gap_vals.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
    YT YTm YA YAm DO DOm Hh.
  destruct Hh as (Hwf & Hts & HT & HA & HD & HTm & HAm & HDm & Hans & Hansm & Hks).
  pose proof (Proofs.delta_pres_shift_eqs_reduce.dpse_pres_sch
                _ _ _ _ _ _ _ _ _ _ _ _ M YTm YAm DOm HDm) as SchM.
  pose proof (Proofs.delta_pres_shift_eqs_reduce.dpse_pres_sch
                _ _ _ _ _ _ _ _ _ _ _ _ M YT YA DO HD) as SchD.
  intros p Hp. unfold Proofs.delta_pres_shift_eqs_reduce2.dpse_col_values in Hp.
  apply in_flat_map in Hp. destruct Hp as [ce [Hce Hpe]].
  (* p is among the values of Dm's collage equations, side by side. *)
  assert (Hall : In p (flat_map Spec.base_collage.term_objs
             (flat_map (fun e => [Spec.base_collage.ceq_lhs e; Spec.base_collage.ceq_rhs e])
                (Spec.base_collage.col_eqs
                   (Spec.base_collage.inst_collage (dlo_pres DOm)))))).
  { apply in_flat_map. destruct (in_app_or _ _ _ Hpe) as [H|H].
    - exists (Spec.base_collage.ceq_lhs ce). split; [|exact H].
      apply in_flat_map. exists ce. split; [exact Hce|left; reflexivity].
    - exists (Spec.base_collage.ceq_rhs ce). split; [|exact H].
      apply in_flat_map. exists ce. split; [exact Hce|right; left; reflexivity]. }
  unfold Spec.base_collage.inst_collage in Hce. cbv zeta in Hce.
  cbn [Spec.base_collage.col_eqs] in Hce.
  destruct (in_app_or _ _ _ Hce) as [Hs|Hi].
  { (* a schema equation: D has it too *)
    right. unfold Proofs.delta_pres_shift_eqs_reduce2.dpse_col_values.
    apply in_flat_map. exists ce. split; [|exact Hpe].
    unfold Spec.base_collage.inst_collage. cbv zeta. cbn [Spec.base_collage.col_eqs].
    apply in_or_app. left. rewrite SchD, <- SchM. exact Hs. }
  apply in_map_iff in Hi. destruct Hi as [ie [Ece Hie]]. subst ce.
  unfold Spec.base_collage.inst_eq_to_col in Hpe.
  cbn [Spec.base_collage.ceq_lhs Spec.base_collage.ceq_rhs] in Hpe.
  destruct (dgv_cls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDm Hie Hpe)
    as [(l & r & Hlr & Hplr) | (r & en & att & ty & img & Hr & Hat & Hi & Hpn)].
  - (* a type-algebra equation of y(tm): its values are accepted *)
    left.
    destruct (Proofs.delta_pres_obs_eqs.dpo_ty java_tys obj_test V_eq_dec Ty_eq_dec
                Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M tm
                YTm YAm Hwf HTm HAm l r Hlr) as [ty0 [Hl Hr]].
    assert (Ho : Proofs.sigma_pointwise_types_lpa.objP obj_test
                   (Spec.pi_types.pi_types_decls
                      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) java_tys YAm) p).
    { destruct (in_app_or _ _ _ Hplr) as [H|H].
      - exact (Proofs.sigma_pointwise_types_lpa.hs_objs obj_test _ _ _ _ _ Hl p H).
      - exact (Proofs.sigma_pointwise_types_lpa.hs_objs obj_test _ _ _ _ _ Hr p H). }
    destruct p as [o ty']. destruct Ho as (c & Hm & Hok & Hsort).
    cbn [fst snd] in Hm, Hok, Hsort.
    unfold Spec.delta_pres_shift_eqs.dpse_dm_values, Spec.pi_universal.pu_term_values.
    apply filter_In. split; [exact Hall|].
    unfold Spec.pi_universal.pu_obj_accepted. cbn [fst snd].
    rewrite (proj2 (Proofs.base_term_type.assoc_lookup_correct_proof
                      _ _ Ty_eq_dec java_tys ty' c) Hm), Hok.
    rewrite Proofs.delta_pres_obs_eqs.dpo_mem_in; [reflexivity|].
    unfold Spec.base_collage.inst_collage. cbv zeta.
    cbn [Spec.base_collage.col_sig Spec.base_collage.sch_collage].
    rewrite SchM, Hts. exact Hsort.
  - (* an attribute equation of Dm: D has the matching one *)
    right.
    destruct (Proofs.delta_inst_valid.delta_inst_inv _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                Spec.base_talg.empty_set_eq_dec Obj_eq_dec M YTm YAm DOm HDm)
      as (rowsm & datam & Hrm & _ & Erm & _).
    rewrite Erm in Hr. apply Hrm in Hr.
    destruct Hr as (Hen & en2 & xm & Hei & Hxm & ->).
    destruct (Proofs.delta_pres_obs_eqs.dpo_in_sat_en _ _ _ _ Hxm) as [tx Htx].
    pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                  En2_eq_dec dY fuel _ t YT HT Hans) as SP.
    pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                  En2_eq_dec dY fuel _ tm YTm HTm Hansm) as SPm.
    rewrite Proofs.ytab_nf_compose_b.yb_pend in Hks.
    destruct (Proofs.delta_pres_shift_eqs_row.dpse_row_on_row V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                En2_eq_dec dY fuel _ t tm YT YTm ks xm en2 tx HT HTm SP SPm Hks Htx)
      as (pp & x & r0 & _ & _ & _ & _ & Hx & _).
    destruct (Proofs.delta_inst_valid.delta_inst_inv _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                Spec.base_talg.empty_set_eq_dec Obj_eq_dec M YT YA DO HD)
      as (rows & data & Hrw & _ & Er & _).
    assert (Hr' : In ((en, x), en) (dlo_rows DO)).
    { rewrite Er. apply Hrw. split; [exact Hen|]. exists en2, x.
      split; [exact Hei|]. split; [exact (dgv_sat_en_r _ _ _ _ _ Hx)|reflexivity]. }
    destruct (dgv_back _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD Hr' Hat Hi Hpn)
      as [ie' [Hie' Hp']].
    unfold Proofs.delta_pres_shift_eqs_reduce2.dpse_col_values.
    apply in_flat_map. exists (Spec.base_collage.inst_eq_to_col ie'). split; [|exact Hp'].
    unfold Spec.base_collage.inst_collage. cbv zeta. cbn [Spec.base_collage.col_eqs].
    apply in_or_app. right. apply in_map. exact Hie'.
Qed.

Print Assumptions dpse_gap_vals_proof.
