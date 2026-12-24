(* Proofs for piece pi-plan-fixed-given-faithful. Statement: Spec/pi_plan_fixed_given_faithful.v
  . Proves pi_plan_fixed_given_faithful_proof. Helper lemmas prefixed pfg_.
   Route: part_inv3 (copied from pi_plan_fixed_provable.v) gives the finished run's
   parts; prep_inv unfolds pi_prep into its three run equations and pi_plan;
   pmap_entry and pfg_pfa/pfg_fs find the search that fixed a plan entry; pfg_top
   and pi_apply_all_sorted (question (3)) give question_ok; then the premise
   ppf_delta_faithful. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.pi_plan_fixed_given_faithful.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_sound Spec.base_collage Spec.base_saturate
  Spec.base_saturate_correct Spec.base_instance Spec.base_mapping
  Spec.base_talg Spec.pi_repr Spec.delta_inst Spec.pi_inst
  Spec.pi_apply_all_sorted Spec.pi_plan_fixed_provable.
From CqlCoq Require Proofs.pi_apply_all_sorted.
Set Warnings "-register-all".
Arguments Spec.pi_inst.pi_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B} r f.

Section PPF.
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

Local Abbreviation PELEMS := (Spec.pi_inst.pi_elems V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
Local Abbreviation PAP := (Spec.pi_inst.pi_apply_plan V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj Cls En1_eq_dec Att2_eq_dec).
Local Abbreviation RD := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
Local Abbreviation YD := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).

Lemma part_inv3 dI dY fuel size M IP o :
  Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = Spec.pi_inst.pi_ok o ->
  exists IT,
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
      = Spec.base_saturate.run_ok IT /\
    forall P, In P (Spec.pi_inst.po_parts o) ->
      exists t YT DO pl cs,
        Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
          V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
          Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t
          = Spec.pi_inst.pi_ok (YT, (DO, pl))
      /\ Spec.pi_inst.pp_delta P = DO /\ Spec.pi_inst.pp_en P = t
      /\ Spec.pi_inst.pp_plan P = pl
      /\ PELEMS t (dI fuel (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)))
           (Spec.delta_inst.dlo_pres DO) IP IT pl cs
         = Spec.pi_inst.pi_ok (Spec.pi_inst.pp_elems P).
Proof.
  unfold Spec.pi_inst.pi_inst.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HS.
  - cbn zeta. intro H. exists IT. split; [reflexivity|].
    unfold Spec.pi_inst.pi_of_tables in H.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
    injection H6 as Ho. subst o. cbn [Spec.pi_inst.po_parts Spec.pi_inst.po_declared].
    intros P HP.
    destruct (Proofs.pi_inst.pi_map_in _ _ _ Hparts P HP) as (tp & Htp & Hpo).
    destruct (Proofs.pi_inst.pi_map_in _ _ _ Hpres tp Htp) as (t0 & _ & Hprep).
    destruct (Proofs.pi_inst.pib_inv _ _ _ Hprep) as (pr & Hpr & Hpr2). cbv beta in Hpr2.
    injection Hpr2 as <-.
    destruct pr as [YT [DO pl]].
    unfold Spec.pi_inst.pi_part_of in Hpo. cbv beta zeta in Hpo. cbn [fst snd] in Hpo.
    destruct (Proofs.pi_inst.pib_inv _ _ _ Hpo) as (ncs & Hncs & H7). cbv beta in H7.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H7) as (es & Hes & H8). cbv beta in H8.
    injection H8 as <-.
    cbn [Spec.pi_inst.pp_delta Spec.pi_inst.pp_en Spec.pi_inst.pp_elems Spec.pi_inst.pp_plan].
    eexists t0, YT, DO, pl, _.
    split; [exact Hpr|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. exact Hes.
  - cbn. intro H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* Helpers of this piece.                                              *)
(* ------------------------------------------------------------------ *)

Local Abbreviation PFA := (Spec.pi_inst.pi_fix_ask V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj Cls Ty_eq_dec En1_eq_dec).
Local Abbreviation FS := (Spec.pi_inst.pi_fix_search V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
  Att1_eq_dec Att2_eq_dec Obj_eq_dec).
Local Abbreviation PAS := (Spec.pi_apply_all_sorted.pas_level V_eq_dec Ty_eq_dec
  Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec).
Local Abbreviation NEW l ts := (Spec.pi_inst.pi_new V Ty Sym En1 Fk1 Att1 Att2 Obj
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec
  Obj_eq_dec l ts).
Local Abbreviation APL D l := (Spec.pi_inst.pi_apply_all V Ty Sym En1 Fk1 Att1
  Att2 Obj Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec D l).
Local Abbreviation TSK g := (@Spec.base_term.t_sk V Ty Sym Fk1 Att1
  (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj g).

(* A finished bind returns the value of its second step. *)
Lemma pfg_pbind {A B : Type}
    (X : Spec.pi_inst.pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A)
    (f : A -> Spec.pi_inst.pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B)
    (v : B) :
  Spec.pi_inst.pi_bind X f = Spec.pi_inst.pi_ok v ->
  exists a, X = Spec.pi_inst.pi_ok a /\ f a = Spec.pi_inst.pi_ok v.
Proof.
  destruct X as [a|w]; intro H.
  - exists a. split; [reflexivity | exact H].
  - cbn [Spec.pi_inst.pi_bind] in H. discriminate H.
Qed.

(* The search asks the first term found equal to the null, of the null's
   type, and that term comes from the level it was found at. *)
Lemma pfg_pfa t q g ty ts s :
  PFA t q g ty ts = Spec.pi_inst.pi_ok (Some s) ->
  exists so, In (s, so) ts
    /\ Spec.pi_inst.pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec so (inl ty) = true
    /\ q [] (@Spec.base_term.t_sk V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj g) s = Spec.base_decide.d_equal.
Proof.
  induction ts as [|[s' so'] ts IH]; intro H.
  - cbn [Spec.pi_inst.pi_fix_ask] in H. injection H as H'. discriminate H'.
  - cbn [Spec.pi_inst.pi_fix_ask] in H.
    destruct (Spec.pi_inst.pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec so' (inl ty))
      eqn:Hs.
    + destruct (q [] (@Spec.base_term.t_sk V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj g) s') eqn:Hq.
      * assert (Hss : s' = s) by congruence. subst s.
        exists so'. split; [left; reflexivity|]. split; [exact Hs | exact Hq].
      * destruct (IH H) as (so & Hin & Hs2 & Hq2).
        exists so. split; [right; exact Hin|]. split; [exact Hs2 | exact Hq2].
      * discriminate H.
    + destruct (IH H) as (so & Hin & Hs2 & Hq2).
      exists so. split; [right; exact Hin|]. split; [exact Hs2 | exact Hq2].
Qed.

(* The search, from level j of the terms, finds s at some level j' of
   the terms (pas_level), as a new term of that level. *)
Lemma pfg_fs (n : nat) : forall j l t q D g ty s,
  l = PAS D j ->
  FS t q D g ty n l = Spec.pi_inst.pi_ok (Some s) ->
  exists j' so, In (s, so) (NEW (PAS D j') (APL D (PAS D j')))
    /\ Spec.pi_inst.pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec so (inl ty) = true
    /\ q [] (@Spec.base_term.t_sk V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj g) s = Spec.base_decide.d_equal.
Proof.
  induction n as [|n IH]; intros j l t q D g ty s Hl H.
  - cbn [Spec.pi_inst.pi_fix_search] in H. injection H as H'. discriminate H'.
  - subst l.
    cbn [Spec.pi_inst.pi_fix_search] in H.
    destruct (pfg_pbind _ _ _ H) as (a & Ha & Hf).
    destruct a as [s'|].
    + cbn in Hf.
      assert (Hss : s' = s) by congruence. subst s.
      destruct (pfg_pfa t q g ty _ s' Ha) as (so & Hin & Hsort & Hq).
      exists j, so. split; [exact Hin|]. split; [exact Hsort | exact Hq].
    + cbn in Hf.
      exact (IH (S j) (PAS D j ++ NEW (PAS D j) (APL D (PAS D j))) t q D g ty s
                eq_refl Hf).
Qed.

Lemma pfg_top t q D g ty n s :
  FS t q D g ty n [] = Spec.pi_inst.pi_ok (Some s) ->
  exists j' so, In (s, so) (NEW (PAS D j') (APL D (PAS D j')))
    /\ Spec.pi_inst.pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec so (inl ty) = true
    /\ q [] (@Spec.base_term.t_sk V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj g) s = Spec.base_decide.d_equal.
Proof.
  exact (pfg_fs n 0 [] t q D g ty s eq_refl).
Qed.

(* An entry of a finished map: each output comes from an input. *)
Lemma pfg_pmap {A B : Type} (f : A -> Spec.pi_inst.pi_run V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk Obj Cls B) (l : list A) (b : B) :
  forall (pl : list B), Spec.pi_inst.pi_map f l = Spec.pi_inst.pi_ok pl ->
  In b pl -> exists a, In a l /\ f a = Spec.pi_inst.pi_ok b.
Proof.
  induction l as [|a l IH]; intros pl H Hb.
  - cbn [Spec.pi_inst.pi_map] in H. injection H as <-. contradiction.
  - cbn [Spec.pi_inst.pi_map] in H.
    destruct (f a) as [b0|w] eqn:Ef.
    + destruct (Spec.pi_inst.pi_map f l) as [bs|w'] eqn:Em.
      * cbn in H. injection H as <-.
        destruct Hb as [->|Hb].
        -- exists a. split; [left; reflexivity | exact Ef].
        -- destruct (IH bs eq_refl Hb) as (a' & Ha' & Hf').
           exists a'. split; [right; exact Ha' | exact Hf'].
      * cbn in H. discriminate H.
    + cbn in H. discriminate H.
Qed.

(* pi_prep at t, unfolded: its three run equations and its plan. *)
Lemma pfg_prep dY fuel size M t YT DO pl :
  Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t
    = Spec.pi_inst.pi_ok (YT, (DO, pl)) ->
  exists YA,
    Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      dY fuel (Spec.base_mapping.map_dst M) tt t = Spec.pi_repr.rr_ok YT
    /\ Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M)
      (Spec.base_collage.inst_collage
         (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst M) tt t))
      YT = Spec.base_talg.ta_ok YA
    /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      M YT YA = Spec.delta_inst.dl_ok DO
    /\ Spec.pi_inst.pi_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Att2_eq_dec Obj_eq_dec t
      (Spec.delta_inst.delta_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
         Empty_set Obj V_eq_dec Fk1_eq_dec Att1_eq_dec M YT
         (Spec.base_decide.ask
            (dY fuel (Spec.base_collage.inst_collage
               (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst M) tt t)))))
      size (Spec.delta_inst.dlo_pres DO)
      = Spec.pi_inst.pi_ok pl.
Proof.
  intro H. unfold Spec.pi_inst.pi_prep in H. cbn zeta in H.
  destruct (Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec
              Spec.pi_inst.pi_unit_eq_dec dY fuel (Spec.base_mapping.map_dst M) tt t)
    as [YT0|w1] eqn:E1; try (cbn in H; discriminate H).
  cbn in H.
  destruct (Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
              Spec.base_talg.empty_set_eq_dec Obj_eq_dec
              (Spec.base_mapping.map_dst M)
              (Spec.base_collage.inst_collage
                 (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst M) tt t))
              YT0)
    as [YA|w2] eqn:E2; try (cbn in H; discriminate H).
  cbn in H.
  destruct (Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
              Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
              M YT0 YA)
    as [DO0|w3] eqn:E3; try (cbn in H; discriminate H).
  cbn zeta in H.
  apply pfg_pbind in H as (a & Ha & Hb).
  cbn [fst snd] in Hb.
  inversion Hb; subst.
  exists YA. repeat split; first [reflexivity | exact E2 | exact E3 | exact Ha].
Qed.

(* The part of the run at t: part_inv3's form. *)

End PPF.

(* ------------------------------------------------------------------ *)
(* The piece.                                                          *)
(* ------------------------------------------------------------------ *)

Theorem pi_plan_fixed_given_faithful_proof : pi_plan_fixed_given_faithful.
Proof.
  unfold pi_plan_fixed_given_faithful.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP
    o P g s.
  intros Hs1 Hs2 Hts Hmw Hdr Hfa Hrun HP Hpl.
  unfold ppf_delta_faithful in Hfa.
  apply part_inv3 in Hrun. destruct Hrun as (IT & _ & Hp).
  destruct (Hp P HP) as (t & YT & DO & pl & cs & Hprep & HPd & HPt & HPl & _).
  apply pfg_prep in Hprep as (YA & E1 & E2 & E3 & Hplan).
  rewrite HPl in Hpl.
  unfold Spec.pi_inst.pi_plan in Hplan.
  destruct (pfg_pmap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (g, Some s) pl Hplan Hpl)
    as ((g' & ty) & Hin & Hf).
  cbn [fst snd] in Hf.
  apply pfg_pbind in Hf as (r & Hr & Hf2).
  cbn beta in Hf2; cbn in Hf2.
  assert (Hgr : g' = g /\ r = Some s) by (inversion Hf2; subst; split; reflexivity).
  destruct Hgr as [Hg Hrs]. subst g' r.
  destruct (pfg_top _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr) as (j' & so & Hnew & Hsort & Hq).
  pose proof (Proofs.pi_apply_all_sorted.pi_apply_all_sorted_proof V Ty Sym En1 Fk1
    Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t YT YA DO
    E1 E2 E3) as HA.
  cbn zeta in HA.
  destruct HA as (_ & _ & H3).
  pose proof (H3 j' g ty s so Hin Hnew Hsort) as HQ.
  rewrite HPd, HPt.
  exact (Hfa Hs1 Hs2 Hts Hmw Hdr t YT YA DO g ty s E1 E2 E3 Hin HQ Hq).
Qed.

Print Assumptions pi_plan_fixed_given_faithful_proof.
