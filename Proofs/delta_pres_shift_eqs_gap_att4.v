(* Proved (Qed, Print Assumptions: closed under the global context):
     dga_att_sorted_from_same:
       Proofs.delta_pres_shift_eqs_gap_att.dga_att_same ->
       Proofs.delta_pres_shift_eqs_gap_att.dga_att_sorted.
   Helpers here:
   - att4_transport: a copy of prov_eq_transform_cong.transport whose object
     clause is needed only for objects occurring in the term being moved.
   - a4_att_eq: an object of D's attribute value at a row lies in an
     equation of inst_eqs D (delta_eq_if keeps the att equation).
   - a4_cols / a4_gens / a4_eqs_in: collage facts about pi_declare and
     pi_dec_collage (sch_collage adds no generators or labelled nulls).
   - a4_sorted (section A4Setting): the per-instance step; it moves the
     source sort of em along h (gen/sk images from dpse_gap_gens_sks_proof,
     sym/fk/att from g3_sch) and uses dga_att_same to replace em' by e.
   Nothing Admitted. *)
From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Spec.base_talg Proofs.delta_pres_shift_eqs_reduce
  Proofs.delta_pres_shift_eqs_gap_att Proofs.delta_pres_shift_eqs_gap_struct
  Proofs.prov_eq_transform_cong Proofs.delta_inst_valid Proofs.base_term
  Proofs.ytab_nf_compose_b Proofs.delta_pres_obs_eqs
  Proofs.delta_pres_shift_eqs_gap_vals Proofs.delta_pres_shift_eqs_gap_att3
  Spec.pi_inst Spec.base_instance Spec.delta_pres_shift_eqs
  Spec.prov_eq_cong_declared.
From CqlCoq Require Import Spec.base_term Spec.base_collage Spec.base_talg
  Spec.delta_inst Spec.base_transform.
Set Warnings "-register-all".

Module PT := Proofs.prov_eq_transform_cong.

Section RelTransport.

Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}.
Context {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
        {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
        {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
        {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
        {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
        {Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}}
        {Sk1_eq_dec : forall x y : Sk1, {x = y} + {x <> y}}
        {Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}}
        {Sk2_eq_dec : forall x y : Sk2, {x = y} + {x <> y}}
        {Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}}
        {En_eq_dec : forall x y : En, {x = y} + {x <> y}}.

Local Abbreviation ks1 := (@PT.ks V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
  Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec Gen1 Sk1 Gen1_eq_dec Sk1_eq_dec).
Local Abbreviation ks2 := (@PT.ks V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
  Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec Gen2 Sk2 Gen2_eq_dec Sk2_eq_dec).
Local Abbreviation kba1 := (@PT.kb_args V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
  Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec Gen1 Sk1 Gen1_eq_dec Sk1_eq_dec).
Local Abbreviation kba2 := (@PT.kb_args V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
  Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec Gen2 Sk2 Gen2_eq_dec Sk2_eq_dec).
Local Abbreviation tfa_args := (PT.tf_args (Gen1_eq_dec:=Gen1_eq_dec) (Sk1_eq_dec:=Sk1_eq_dec)).
Local Abbreviation lk1 := (@PT.lk Ty En Sym Fk Att Obj Ty_eq_dec Sym_eq_dec
  Fk_eq_dec Att_eq_dec Obj_eq_dec Gen1 Sk1 Gen1_eq_dec Sk1_eq_dec).
Local Abbreviation lk2 := (@PT.lk Ty En Sym Fk Att Obj Ty_eq_dec Sym_eq_dec
  Fk_eq_dec Att_eq_dec Obj_eq_dec Gen2 Sk2 Gen2_eq_dec Sk2_eq_dec).

Lemma att4_transport :
  forall (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) S1 S2,
  (forall f, lk1 (h_sym _ _ _ _ _ _ _ f) S1 = lk2 (h_sym _ _ _ _ _ _ _ f) S2) ->
  (forall k, lk1 (h_fk _ _ _ _ _ _ _ k) S1 = lk2 (h_fk _ _ _ _ _ _ _ k) S2) ->
  (forall a, lk1 (h_att _ _ _ _ _ _ _ a) S1 = lk2 (h_att _ _ _ _ _ _ _ a) S2) ->
  (forall g ss r, lk1 (h_gen _ _ _ _ _ _ _ g) S1 = Some (ss, r) ->
     ss = [] /\ exists u, tf_gen_img Gen1_eq_dec T g = Some u /\ ks2 S2 [] u = Some r) ->
  (forall s ss r, lk1 (h_sk _ _ _ _ _ _ _ s) S1 = Some (ss, r) ->
     ss = [] /\ exists u, tf_sk_img Sk1_eq_dec T s = Some u /\ ks2 S2 [] u = Some r) ->
  forall (t : term V Ty Sym Fk Att Gen1 Sk1 Obj),
  (forall o ty e, In (o, ty) (term_objs t) ->
     lk1 (h_obj _ _ _ _ _ _ _ o ty) S1 = Some e ->
     lk2 (h_obj _ _ _ _ _ _ _ o ty) S2 = Some e) ->
  forall c s, ks1 S1 c t = Some s ->
  exists u, tf_apply Gen1_eq_dec Sk1_eq_dec T t = inl u /\ ks2 S2 c u = Some s.
Proof.
  intros T S1 S2 Hsym Hfk Hatt Hgen Hsk t.
  induction t as [x|f args IH|a u IH|k u IH|g|s0|o ty] using PT.term_ind';
    intros Hobj c s Hs.
  - exists (t_var x). split; [reflexivity|]. exact Hs.
  - rewrite PT.ks_sym in Hs.
    destruct (lk1 (h_sym _ _ _ _ _ _ _ f) S1) as [[ss r]|] eqn:El; [|discriminate].
    destruct (kba1 S1 c args ss) eqn:E; [|discriminate].
    assert (Ha : forall ss, kba1 S1 c args ss = true ->
       (forall o ty e, In (o, ty) (flat_map term_objs args) ->
          lk1 (h_obj _ _ _ _ _ _ _ o ty) S1 = Some e ->
          lk2 (h_obj _ _ _ _ _ _ _ o ty) S2 = Some e) ->
       exists ys, tfa_args T args = inl ys /\
         kba2 S2 c ys ss = true).
    { clear E Hs El Hobj. revert IH. induction args as [|u us IHa]; intros IH ss0 Hs Ho.
      - destruct ss0 as [|s1 ss1]; [|rewrite PT.kb_args_nil_cons in Hs; discriminate].
        exists []. split; [reflexivity|reflexivity].
      - inversion IH as [|? ? IHu IHus]; subst.
        destruct ss0 as [|s1 ss1]; [rewrite PT.kb_args_cons_nil in Hs; discriminate|].
        rewrite PT.kb_args_cons in Hs.
        revert Hs; case_eq (ks1 S1 c u); [intros s' Eu Hs|intros _ Hs; discriminate].
        apply andb_true_iff in Hs as [H1 H2].
        destruct (IHu (fun o ty e Hi => Ho o ty e (in_or_app _ _ _ (or_introl Hi)))
                    c s' Eu) as [w [Hw Kw]].
        destruct (IHa IHus ss1 H2
                    (fun o ty e Hi => Ho o ty e (in_or_app _ _ _ (or_intror Hi))))
          as [ys [Hys Kys]].
        exists (w :: ys). split.
        + rewrite PT.tf_args_cons, Hw, Hys. reflexivity.
        + rewrite PT.kb_args_cons, Kw, H1, Kys. reflexivity. }
    destruct (Ha _ E Hobj) as [ys [Hys Kys]].
    exists (t_sym f ys). split.
    + rewrite PT.tf_apply_sym, Hys. reflexivity.
    + rewrite PT.ks_sym, <- Hsym, El, Kys. exact Hs.
  - rewrite PT.ks_att in Hs.
    destruct (lk1 (h_att _ _ _ _ _ _ _ a) S1) as [[[|s1 [|s2 l]] r]|] eqn:El; try discriminate.
    revert Hs; case_eq (ks1 S1 c u); [intros s' Eu Hs|intros _ Hs; discriminate].
    destruct (IH Hobj c s' Eu) as [w [Hw Kw]].
    exists (t_att a w). split.
    + rewrite PT.tf_apply_att, Hw. reflexivity.
    + rewrite PT.ks_att, <- Hatt, El, Kw. exact Hs.
  - rewrite PT.ks_fk in Hs.
    destruct (lk1 (h_fk _ _ _ _ _ _ _ k) S1) as [[[|s1 [|s2 l]] r]|] eqn:El; try discriminate.
    revert Hs; case_eq (ks1 S1 c u); [intros s' Eu Hs|intros _ Hs; discriminate].
    destruct (IH Hobj c s' Eu) as [w [Hw Kw]].
    exists (t_fk k w). split.
    + rewrite PT.tf_apply_fk, Hw. reflexivity.
    + rewrite PT.ks_fk, <- Hfk, El, Kw. exact Hs.
  - rewrite PT.ks_gen in Hs.
    destruct (lk1 (h_gen _ _ _ _ _ _ _ g) S1) as [[[|x xs] r]|] eqn:El; try discriminate.
    injection Hs as Hs. subst r.
    destruct (Hgen g [] s El) as [_ [u [Hu Ku]]].
    exists u. split.
    + simpl. rewrite Hu. reflexivity.
    + apply PT.ks_ground. exact Ku.
  - rewrite PT.ks_sk in Hs.
    destruct (lk1 (h_sk _ _ _ _ _ _ _ s0) S1) as [[[|x xs] r]|] eqn:El; try discriminate.
    injection Hs as Hs. subst r.
    destruct (Hsk s0 [] s El) as [_ [u [Hu Ku]]].
    exists u. split.
    + simpl. rewrite Hu. reflexivity.
    + apply PT.ks_ground. exact Ku.
  - rewrite PT.ks_obj in Hs.
    destruct (lk1 (h_obj _ _ _ _ _ _ _ o ty) S1) as [[[|x xs] r]|] eqn:El; try discriminate.
    injection Hs as Hs. subst r.
    exists (t_obj o ty). split; [reflexivity|].
    rewrite PT.ks_obj. rewrite (Hobj o ty _ (or_introl eq_refl) El). reflexivity.
Qed.

End RelTransport.

Print Assumptions att4_transport.

(* ------------------------------------------------------------------ *)
(* Inversion of delta_inst at one attribute: when the attribute value  *)
(* e of row r holds an external value p, D has the row equation        *)
(* att(gen r) = e (delta_eq_if keeps it, its left side has no values). *)
(* ------------------------------------------------------------------ *)

Section A4Inv.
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
  Local Abbreviation DI := (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma a4_att_eq M J A out r en att ty v (e : TM1) p :
    DI M J A = dl_ok out ->
    In (r, en) (dlo_rows out) ->
    In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                    (Spec.base_mapping.map_src M) en) ->
    delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Att1_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec M J A att r = dl_ok v ->
    delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj v = dl_ok e ->
    In p (term_objs e) ->
    exists ie, In ie (Spec.base_instance.inst_eqs (dlo_pres out)) /\
      In p (term_objs (Spec.base_instance.ieq_lhs ie)
            ++ term_objs (Spec.base_instance.ieq_rhs ie)).
  Proof.
    intros H Hr Hat Hv He Hp. unfold delta_inst in H.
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
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Eq) as [v' [Ev Q1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Q1) as [e' [Ee Q2]].
    injection Q2 as <-.
    rewrite Hv in Ev. injection Ev as <-.
    rewrite He in Ee. injection Ee as <-.
    exists (Spec.base_instance.Build_inst_eq (t_att att (t_gen r)) e). split.
    - apply in_or_app. right. apply in_or_app. left.
      apply in_flat_map. eexists. split; [exact Hd|]. cbn [snd].
      apply in_or_app. right. apply in_flat_map. exists ((att, v), e).
      split; [exact Hq|]. cbn [fst snd].
      eapply Proofs.delta_pres_shift_eqs_gap_vals.dgv_eq_if_keep; [exact Hp|reflexivity].
    - cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs].
      apply in_or_app. right. exact Hp.
  Qed.
End A4Inv.

Print Assumptions a4_att_eq.

(* ------------------------------------------------------------------ *)
(* Collage facts: pi_declare / pi_dec_collage keep the signature, the  *)
(* foreign keys and attributes; the schema collage adds no generators  *)
(* or labelled nulls (sch_collage has [] for both).                    *)
(* ------------------------------------------------------------------ *)

Lemma a4_cols {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (P1 P2 : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) js js' :
  Spec.base_instance.inst_sch P1 = Spec.base_instance.inst_sch P2 ->
  col_sig (Spec.pi_inst.pi_declare (inst_collage P1) js)
    = col_sig (Spec.pi_inst.pi_dec_collage P2 js')
  /\ col_fks (Spec.pi_inst.pi_declare (inst_collage P1) js)
    = col_fks (Spec.pi_inst.pi_dec_collage P2 js')
  /\ col_atts (Spec.pi_inst.pi_declare (inst_collage P1) js)
    = col_atts (Spec.pi_inst.pi_dec_collage P2 js').
Proof.
  intro E. destruct js';
    unfold Spec.pi_inst.pi_dec_collage, Spec.pi_inst.pi_declare, inst_collage; cbn;
    rewrite E; repeat split.
Qed.

Lemma a4_gens {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) js :
  col_gens (Spec.pi_inst.pi_declare (inst_collage P) js)
    = Spec.base_instance.inst_gens P
  /\ col_sks (Spec.pi_inst.pi_declare (inst_collage P) js)
    = Spec.base_instance.inst_sks P.
Proof. split; reflexivity. Qed.

Lemma a4_eqs_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) js ie :
  In ie (Spec.base_instance.inst_eqs P) ->
  In (inst_eq_to_col ie) (col_eqs (Spec.pi_inst.pi_dec_collage P js)).
Proof.
  intro H.
  assert (H0 : In (inst_eq_to_col ie) (col_eqs (inst_collage P))).
  { unfold inst_collage. cbv zeta. cbn [col_eqs].
    apply in_or_app. right. apply in_map. exact H. }
  destruct js as [|j js]; [exact H0|].
  unfold Spec.pi_inst.pi_dec_collage, Spec.pi_inst.pi_declare. cbn [col_eqs].
  apply in_or_app. left. exact H0.
Qed.

Print Assumptions a4_cols.
Print Assumptions a4_eqs_in.

(* ------------------------------------------------------------------ *)
(* dga_att_same -> dga_att_sorted.                                     *)
(* ------------------------------------------------------------------ *)

Section A4Setting.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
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
  Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Variable fuel : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variables t tm : En2.
  Variable ks : list Fk2.
  Variables YT YTm : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj.
  Variables YA YAm : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj.
  Variables DO DOm : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj.

  Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
  Local Abbreviation ed := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation rd := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
  Local Abbreviation yd := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).
  Local Abbreviation D := (Spec.delta_inst.dlo_pres DO).
  Local Abbreviation Dm := (Spec.delta_inst.dlo_pres DOm).
  Local Abbreviation DM := (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test
    Ty_eq_dec Dm).

  Lemma a4_sorted :
    @Proofs.delta_pres_shift_eqs_gap_att.dga_att_same_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm ->
    @Proofs.delta_pres_shift_eqs_gap_att.dga_att_sorted_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm.
  Proof.
    intros Hsame Hh h Htf r en att ty x vm v em em' e Hr Hat Hx Hvm Hem Hs Hem' Hv He.
    pose proof (Hsame Hh h Htf r en att ty x vm v em em' e Hr Hat Hx Hvm Hem Hs Hem' Hv He)
      as E.
    subst em'.
    pose proof Hh as (Hwf & Hts & HT & HA & HD & HTm & HAm & HDm & Hans & Hansm & Hks).
    destruct (Proofs.delta_pres_shift_eqs_gap_struct.dpse_gap_gens_sks_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
                YT YTm YA YAm DO DOm Hh h Htf) as [Wg Wk].
    (* source and target of h *)
    assert (Esd : Spec.base_transform.tf_src h = Dm /\ Spec.base_transform.tf_dst h = D).
    { unfold Spec.delta_pres_shift_eqs.dpse_tf in Htf.
      repeat match type of Htf with
             | context [match ?x with _ => _ end] => destruct x
             end; try discriminate Htf.
      injection Htf as <-. split; reflexivity. }
    destruct Esd as [Esrc Edst].
    (* the schemas of D and Dm *)
    pose proof (Proofs.delta_pres_shift_eqs_gap_att3.g3_sch
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD) as SchD.
    pose proof (Proofs.delta_pres_shift_eqs_gap_att3.g3_sch
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDm) as SchM.
    (* the row (fst r, x) of D *)
    pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                  En2_eq_dec dY fuel _ t YT HT Hans) as SP.
    pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                  En2_eq_dec dY fuel _ tm YTm HTm Hansm) as SPm.
    rewrite Proofs.ytab_nf_compose_b.yb_pend in Hks.
    pose proof (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof V Ty Sym En1 Fk1 Att1
           En2 Fk2 Att2 unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           ud ed Obj_eq_dec M YTm YAm DOm r en HDm) Hr)
      as (Hen & en2 & xm & Hm & Hxm & Er).
    subst r. cbn [fst snd] in Hx, Hv.
    destruct (Proofs.delta_pres_shift_eqs_gap_struct.gs_row HT HTm SP SPm Hks xm en2 Hxm)
      as (x' & Hx' & HxD).
    rewrite Hx in Hx'. injection Hx' as <-.
    assert (HrD : In ((en, x), en) (Spec.delta_inst.dlo_rows DO)).
    { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof V Ty Sym En1 Fk1 Att1
           En2 Fk2 Att2 unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           ud ed Obj_eq_dec M YT YA DO (en, x) en HD)).
      split; [exact Hen|]. exists en2, x.
      split; [exact Hm|]. split; [exact HxD|reflexivity]. }
    destruct Hs as (js & s & _ & Hs2).
    exists s.
    destruct (a4_cols Dm D js DM (eq_trans SchM (eq_sym SchD))) as (Esig & Efk & Eatt).
    destruct (a4_gens Dm js) as [Egen Esk].
    destruct (@att4_transport V Ty En1 Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Empty_set Att2) (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Empty_set Att2) Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec rd yd rd yd
                Obj_eq_dec En1_eq_dec h
                (kb_syms_of (Spec.pi_inst.pi_declare (inst_collage Dm) js))
                (kb_syms_of (Spec.pi_inst.pi_dec_collage D DM)))
      with (t := em) (c := @nil (V * (Ty + En1))) (s := s) as (u & Hu & Ku).
    - intro f. rewrite !PT.lk_syms_sym, Esig. reflexivity.
    - intro k. rewrite !PT.lk_syms_fk, Efk. reflexivity.
    - intro a. rewrite !PT.lk_syms_att, Eatt. reflexivity.
    - intros g ss r0 Hl. rewrite PT.lk_syms_gen, Egen in Hl.
      destruct (Spec.base_term_type.assoc_lookup rd g (Spec.base_instance.inst_gens Dm))
        as [en0|] eqn:Eg; [|discriminate Hl].
      cbn [option_map] in Hl. injection Hl as <- <-. split; [reflexivity|].
      assert (Hmt : Spec.base_term_type.maps_to
                      (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h)) g en0).
      { rewrite Esrc. eapply PT.assoc_maps_to; exact Eg. }
      destruct (Wg g en0 Hmt) as (u & Hu & Su).
      exists u. split; [exact Hu|]. rewrite Edst in Su. exact Su.
    - intros s0 ss r0 Hl. rewrite PT.lk_syms_sk, Esk in Hl.
      destruct (Spec.base_term_type.assoc_lookup yd s0 (Spec.base_instance.inst_sks Dm))
        as [ty0|] eqn:Es; [|discriminate Hl].
      cbn [option_map] in Hl. injection Hl as <- <-. split; [reflexivity|].
      assert (Hmt : Spec.base_term_type.maps_to
                      (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h)) s0 ty0).
      { rewrite Esrc. eapply PT.assoc_maps_to; exact Es. }
      destruct (Wk s0 ty0 Hmt) as (u & Hu & Su).
      exists u. split; [exact Hu|]. rewrite Edst in Su. exact Su.
    - intros o ty0 e0 Hin Hl.
      rewrite PT.lk_syms_obj in Hl. rewrite PT.lk_syms_obj.
      apply PT.lk_map_obj in Hl. destruct Hl as [_ ->].
      apply PT.lk_map_obj_in.
      assert (Hin' : In (o, ty0) (term_objs e)).
      { eapply PT.tf_objs; [exact Hem'|exact Hin]. }
      destruct (a4_att_eq V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec ud ed Obj_eq_dec
                  M YT YA DO (en, x) en att ty v e (o, ty0) HD HrD Hat Hv He Hin')
        as (ie & Hie & Hpe).
      unfold PT.objs_of. apply in_flat_map.
      exists (inst_eq_to_col ie). split; [exact (a4_eqs_in D DM ie Hie)|].
      exact Hpe.
    - exact Hs2.
    - rewrite Hem' in Hu. injection Hu as <-. exact Ku.
  Qed.

End A4Setting.

Lemma dga_att_sorted_from_same :
  Proofs.delta_pres_shift_eqs_gap_att.dga_att_same ->
  Proofs.delta_pres_shift_eqs_gap_att.dga_att_sorted.
Proof.
  intros Hs. unfold Proofs.delta_pres_shift_eqs_gap_att.dga_att_sorted. intros.
  apply a4_sorted. apply Hs.
Qed.

Print Assumptions dga_att_sorted_from_same.
