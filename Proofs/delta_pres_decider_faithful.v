(* delta_pres_decider_faithful_proof, at the end of this file, proves the
   proposition. dpf_from_open derives it from two lemmas,
   dpf_L_sort and dpf_L_transfer (stated below as Props); they are proved
   in Proofs/dpf_l_sort.v and Proofs/dpf_l_transfer.v. Steps 1, 2 and 4
   and the assembly are proved here. The plan of the proof follows. *)

(* Proofs for delta-pres-decider-faithful.

   The proposition is Spec.delta_pres_decider_faithful.delta_pres_decider_faithful.

   CHAIN (names are those of the spec and of pi_universal.v,
   base_decide_sound.v, delta_inst.v):

   Step 1 (unfolding; mechanical).
     delta_question... M YT (ask (dY fuel Yc)) c g s = d_equal, with
     Yc:= inst_collage (repr_pres (map_dst M) tt t), unfolds (delta_inst.v,
     lines 553-564) to: delta_translate M YT g = dl_ok g' and
     delta_translate M YT s = dl_ok s' (otherwise the answer is d_undecided),
     and (ask (dY fuel Yc)) [] g' s' = d_equal. Then ask on built_ok q is q
     (base_decide.v, ask), so q [] g' s' = d_equal, where
     dY fuel Yc = built_ok q (otherwise ask gives d_undecided).

   Step 2 (pu_decider_right, applied; needs only filter_In).
     Take js:= pu_term_values java_tys obj_test Ty_eq_dec
                  (sig_sorts (col_sig Yc)) [g'; s'].
     Every element is accepted (pu_term_values is a filter; use filter_In),
     so pu_decider_right gives answers_right (col_theory (pi_declare Yc js)) q.

   Step 3 (sort premise; lemma L_sort, proved in Proofs/dpf_l_sort.v).
     answers_right needs question_ok (col_theory (pi_declare Yc js)) [] g' s'
     (base_decide_sound.v: ctx_declared [] and a common sort of both sides).
     Needs: from question_ok (col_theory (inst_collage D)) [] g s (assumption 7),
     the translated terms g', s' have a common sort in y(t)'s theory with js
     declared. This is sort preservation of delta_translate along M, and
     needs the well-formedness assumptions 1-4 and the saturation facts of
     pi_repr.v.

   Step 4 (answers_right; mechanical once steps 2-3 are in hand).
     q [] g' s' = d_equal and answers_right give
     provable (col_theory (pi_declare Yc js)) [] g' s'.

   Step 5 (transfer; lemma L_transfer, proved in Proofs/dpf_l_transfer.v;
   this is the hard part).
     From provable in y(t)'s theory (with js = the accepted values of g and s)
     to pu_eq_with java_tys obj_test... (dlo_pres DO) (dpf_y_values... M t) g s.
     The derivation is an induction on base_decide_sound.v's inductive
     `provable` (pv_refl, pv_symm, pv_trans, pv_ax, and the congruence and
     substitution rules). Each axiom of y(t)'s collage theory must become
     provable in D's collage theory with dpf_y_values and the values of g, s
     declared, after translation by delta_translate. Three kinds of axiom:
       (a) type-sorted equations of y(t): these are YA's equations, and
           D carries them (assumption 3 for typeside
           equations with variables);
       (b) T's equations at entities of T that M reaches: D's own presentation
           (delta_inst's Instance.eqs / trans_eq);
       (c) T's equations at unreached entities, or with identical sides: D does
           not carry them. Their external values are declared by dpf_y_values
           (that is why the conclusion declares them), but the equations
           themselves must be shown to hold in D's theory with those values
           declared.
     The substitution case needs delta_translate to commute with substitution
     of variables, and the pv_ax case needs the translation of an instantiated
     equation to be provable in D.
     Related files: pu_eq_with_trans.v,
     pi_plan_fixed_provable.v, delta_pres_shift_eqs*.v, delta_pres_obs_eqs.v.

   Step 6 (assembly). Steps 1-5 give the statement, with L_sort and L_transfer
   as premises (dpf_from_open). The file pi_inst_complete.v takes this
   statement as a hypothesis (DPF).
*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.delta_pres_decider_faithful.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_sound Spec.base_collage Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_saturate Spec.base_saturate_correct
  Spec.base_talg Spec.base_schema_check Spec.base_mapping_check Spec.pi_repr
  Spec.delta_inst Spec.pi_inst Spec.pi_universal.

Set Warnings "-register-all".

Module S := Spec.delta_pres_decider_faithful.

Section DPF.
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
  Variable fk_var : V.
  Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj).
  Variable fuel : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable t : En2.
  Variable YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit
                 Empty_set Obj.
  Variable YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj.
  Variable DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj.

  (* y(t)'s collage, the one dY is built on. *)
  Definition dpf_Yc :=
    Spec.base_collage.inst_collage
      (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
         (Spec.base_mapping.map_dst M) tt t).

  Definition dpf_D := Spec.delta_inst.dlo_pres DO.

  Definition dpf_tm1 :=
    Spec.base_term.term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
      (Spec.base_talg.talg_gen Empty_set Att2) Obj.
  Definition dpf_tm2 := Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj.

  (* The setting: hypotheses 1-6 of the proposition (everything
     but dY, the sort premise and the question). *)
  Definition dpf_setting : Prop :=
    Spec.base_schema_check.sch_wf java_tys obj_test
      (Spec.base_mapping.map_src M) /\
    Spec.base_schema_check.sch_wf java_tys obj_test
      (Spec.base_mapping.map_dst M) /\
    Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)
      = Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M) /\
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var M /\
    Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      dY fuel (Spec.base_mapping.map_dst M) tt t
      = Spec.pi_repr.rr_ok YT /\
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M) dpf_Yc YT
      = Spec.base_talg.ta_ok YA /\
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      M YT YA
      = Spec.delta_inst.dl_ok DO.

  Definition dpf_translate (g : dpf_tm1) :=
    Spec.delta_inst.delta_translate V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj V_eq_dec Fk1_eq_dec Att1_eq_dec M YT g.

  (* Question sort in D's collage theory, empty context. *)
  Definition dpf_qok_D (g s : dpf_tm1) : Prop :=
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage dpf_D)) nil g s.

  (* The values declared on y(t)'s side for the question g' = s'. *)
  Definition dpf_js (g' s' : dpf_tm2) : list (Obj * Ty) :=
    Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
      (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig dpf_Yc)) [g'; s'].

  (* y(t)'s theory with those values declared. *)
  Definition dpf_Yth (g' s' : dpf_tm2) :=
    Spec.base_saturate_correct.col_theory
      (Spec.pi_inst.pi_declare dpf_Yc (dpf_js g' s')).

  Definition dpf_prov_Y (g' s' : dpf_tm2) : Prop :=
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
      Obj_eq_dec En2_eq_dec (dpf_Yth g' s') nil g' s'.

  (* OPEN (not proved): L_sort. Sort preservation of delta_translate along M:
     a pair g, s with one sort in D's theory translates to a pair with one
     sort in y(t)'s theory with the accepted values of g', s' declared.
     Entity sort en in D becomes M(en); type sorts are kept. Needs map_wf
     (sorts of M's fk paths and att terms, a substitution lemma for sort_of),
     the sat_repr path facts of pi_repr/base_saturate, and that talg gens
     (x,a) of YA carry a's type. *)
  Definition dpf_L_sort : Prop :=
    forall (g s : dpf_tm1) (g' s' : dpf_tm2),
      dpf_setting -> dpf_qok_D g s ->
      dpf_translate g = Spec.delta_inst.dl_ok g' ->
      dpf_translate s = Spec.delta_inst.dl_ok s' ->
      Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
        Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec
        (dpf_Yth g' s') nil g' s'.

  (* OPEN (not proved): L_transfer. Induction on `provable` in y(t)'s theory
     (axioms: T's equations at all entities, in contexts, plus pi_declare's
     o = o), landing in D's theory with dpf_y_values and the values of g, s
     declared. Hard case (c): T equations at entities M does not reach. *)
  Definition dpf_L_transfer : Prop :=
    forall (g s : dpf_tm1) (g' s' : dpf_tm2),
      dpf_setting -> dpf_qok_D g s ->
      dpf_translate g = Spec.delta_inst.dl_ok g' ->
      dpf_translate s = Spec.delta_inst.dl_ok s' ->
      dpf_prov_Y g' s' ->
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
        dpf_D (S.dpf_y_values java_tys obj_test Ty_eq_dec M t) g s.

  (* Step 1: unfold the question. *)
  Lemma dpf_unfold (c : Spec.base_decide.dp_ctx V Ty En1) (g s : dpf_tm1) :
    Spec.delta_inst.delta_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj V_eq_dec Fk1_eq_dec Att1_eq_dec M YT
      (Spec.base_decide.ask (dY fuel dpf_Yc)) c g s
      = Spec.base_decide.d_equal ->
    exists g' s' q,
      dpf_translate g = Spec.delta_inst.dl_ok g' /\
      dpf_translate s = Spec.delta_inst.dl_ok s' /\
      dY fuel dpf_Yc = Spec.base_decide.built_ok q /\
      q nil g' s' = Spec.base_decide.d_equal.
  Proof.
    unfold Spec.delta_inst.delta_question. cbv beta.
    unfold dpf_translate.
    destruct (Spec.delta_inst.delta_translate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                M YT g) as [g'|w1] eqn:Eg; [|intro H; discriminate H].
    destruct (Spec.delta_inst.delta_translate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                M YT s) as [s'|w2] eqn:Es; [|intro H; discriminate H].
    intro H. exists g', s'.
    destruct (dY fuel dpf_Yc) as [q|w] eqn:Eq.
    - exists q. repeat split; auto.
    - discriminate H.
  Qed.

  (* Steps 2 and 4. *)
  Lemma dpf_step24 (q : Spec.base_decide.question_fn V Ty En2 Sym Fk2 Att2 unit
                         Empty_set Obj) (g' s' : dpf_tm2) :
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec dY ->
    dY fuel dpf_Yc = Spec.base_decide.built_ok q ->
    q nil g' s' = Spec.base_decide.d_equal ->
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec
      (dpf_Yth g' s') nil g' s' ->
    dpf_prov_Y g' s'.
  Proof.
    intros Hr Hb Hq Hok.
    pose proof (Hr fuel dpf_Yc q (dpf_js g' s') Hb) as Hans.
    assert (Hacc : forall p, In p (dpf_js g' s') ->
      Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
        (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig dpf_Yc)) p = true).
    { intros p Hp. unfold dpf_js, Spec.pi_universal.pu_term_values in Hp.
      apply filter_In in Hp. exact (proj2 Hp). }
    specialize (Hans Hacc).
    unfold Spec.base_decide_sound.answers_right in Hans.
    exact (proj1 (Hans nil g' s' Hok) Hq).
  Qed.

  (* Assembly from the two open lemmas. *)
  Lemma dpf_from_open :
    dpf_L_sort -> dpf_L_transfer ->
    forall (c : Spec.base_decide.dp_ctx V Ty En1) (g s : dpf_tm1),
      dpf_setting ->
      Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
        Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec dY ->
      dpf_qok_D g s ->
      Spec.delta_inst.delta_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
        Empty_set Obj V_eq_dec Fk1_eq_dec Att1_eq_dec M YT
        (Spec.base_decide.ask (dY fuel dpf_Yc)) c g s
        = Spec.base_decide.d_equal ->
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
        dpf_D (S.dpf_y_values java_tys obj_test Ty_eq_dec M t) g s.
  Proof.
    intros Hsort Htr c g s Hset Hr Hqd Hq.
    destruct (dpf_unfold c g s Hq) as (g' & s' & q & Eg & Es & Eb & Eq).
    apply (Htr g s g' s' Hset Hqd Eg Es).
    apply (dpf_step24 q g' s' Hr Eb Eq).
    exact (Hsort g s g' s' Hset Hqd Eg Es).
  Qed.

End DPF.

(* The two lemmas, closed over every parameter (the form in which
   Proofs/dpf_l_sort.v and Proofs/dpf_l_transfer.v prove them). *)
Definition dpf_L_sort_all : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (fk_var : V)
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : En2)
         (YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit
                 Empty_set Obj)
         (YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj)
         (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2
                 Obj),

    dpf_L_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t
      YT YA DO.

Definition dpf_L_transfer_all : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (fk_var : V)
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : En2)
         (YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit
                 Empty_set Obj)
         (YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj)
         (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2
                 Obj),

    dpf_L_transfer java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t
      YT YA DO.

(* The proposition from the two lemmas. *)
Lemma dpf_final : dpf_L_sort_all -> dpf_L_transfer_all -> S.delta_pres_decider_faithful.
Proof.
  intros Hs Ht V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO c g s
    H1 H2 H3 H4 Hr H5 H6 H7 Hqd Hq.
  eapply (dpf_from_open java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Obj_eq_dec fk_var dY fuel M t YT YA DO).
  - apply Hs.
  - apply Ht.
  - exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 H7)))))).
  - exact Hr.
  - exact Hqd.
  - exact Hq.
Qed.

Print Assumptions dpf_final.

(* ASSEMBLY: both lemmas are proved, as pieces of their own:
   dpf-l-sort (Proofs/dpf_l_sort.v) and dpf-l-transfer
   (Proofs/dpf_l_transfer.v, from the six dlt-h- helper pieces). *)
From CqlCoq Require Proofs.dpf_l_sort Proofs.dpf_l_transfer.

(* The Spec.dpf_l_transfer has one premise more than dpf_L_transfer
   above: dlt_dY_right (dY answers rightly). The main proposition supplies
   it as its own premise Hr, so this variant of dpf_final passes it on. *)
Lemma dpf_final_spec :
  dpf_L_sort_all -> Spec.dpf_l_transfer.dpf_l_transfer ->
  S.delta_pres_decider_faithful.
Proof.
  intros Hs Ht V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO c g s
    H1 H2 H3 H4 Hr H5 H6 H7 Hqd Hq.
  eapply (dpf_from_open java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Obj_eq_dec fk_var dY fuel M t YT YA DO).
  - apply Hs.
  - intros g0 s0 g0' s0' Hset Hqd0.
    exact (Ht V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO
      g0 s0 g0' s0' Hset Hr Hqd0).
  - exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 H7)))))).
  - exact Hr.
  - exact Hqd.
  - exact Hq.
Qed.

Theorem delta_pres_decider_faithful_proof :
  S.delta_pres_decider_faithful.
Proof.
  exact (dpf_final_spec Proofs.dpf_l_sort.dpf_l_sort_proof
                        Proofs.dpf_l_transfer.dpf_l_transfer_proof).
Qed.

Print Assumptions delta_pres_decider_faithful_proof.
