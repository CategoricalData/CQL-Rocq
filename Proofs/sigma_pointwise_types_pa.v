(* Helper for piece sigma-pointwise: the gaps pw_ty_gap_pres and
   pw_ty_gap_att of Proofs/sigma_pointwise_types.v, proved modulo
   three named Props (stated below, not proved here):
   - pa_pres_core: translation keeps provable equality between the
     instance collages with external values, at every sort, in the
     empty context (the lit/type-sort analogue of the main lemma of
     Proofs/sigma_pw_trans_prov.v);
   - pa_lift_ty: a target-schema equation with external values, in a
     one-entity-variable context, lifts into J with external values
     (the type-sort analogue of LIFT of Proofs/sigma_pw_trans_prov.v);
   - pa_trs_ty: translating r substituted into a source schema term
     of type sort is substituting tr(r) into its translation (the
     type-sort analogue of TRL plus TRS there).
   pw_ty_gap_att_of is a full proof modulo the last two (the chain
   a(ry) = a(tr r) = trans(g)[tr r] in J, as in pwf_fks);
   pw_ty_gap_pres_of only unpacks pa_pres_core. No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.base_decide_sound
  Proofs.sigma_pw_trans_sort Proofs.sigma_pointwise_fks Proofs.sigma_pointwise_types_lpa.
From CqlCoq Require Proofs.sigma_pointwise_types Proofs.sigma_sat_presents Proofs.base_term
  Proofs.delta_inst_provable.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* A theory embeds in itself with external values added: sorts and
   provable equality carry over (the plain-to-lits form of pvL_mono of
   Proofs/sigma_pw_reflect_pl.v). *)
Section ToLits.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma ks_lits : forall (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) L c t s,
    ksort (kb_syms th) c t = Some s ->
    ksort (kb_syms (with_lits th L)) c t = Some s.
  Proof.
    intros th L c t s H. eapply ksort_mono; [|exact H].
    intros h e He. unfold with_lits. cbn [kb_syms]. rewrite lk_app, He. reflexivity.
  Qed.

  Lemma pv_lits : forall (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) L c t u,
    PV th c t u -> PV (with_lits th L) c t u.
  Proof.
    intros th L c t u H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c l r s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u u' s _ IH H1 H2 | c k u u' s _ IH H1 H2
                   | gamma theta t t' sigma _ IH Hd Hm
                   | c | c t u ts us _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ =>
        provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End
          (with_lits th L) c ts us);
      unfold sort_of in *.
    - apply pv_refl with (s := s); [exact Hd | apply ks_lits; exact Hs].
    - apply pv_symm, IH.
    - eapply pv_trans; eassumption.
    - apply pv_ax with (s := s);
        [exact Hin | exact Hd | apply ks_lits; exact H1 | apply ks_lits; exact H2].
    - apply pv_sym with (s := s);
        [exact Hd | exact IH | apply ks_lits; exact H1 | apply ks_lits; exact H2].
    - apply pv_att with (s := s);
        [exact IH | apply ks_lits; exact H1 | apply ks_lits; exact H2].
    - apply pv_fk with (s := s);
        [exact IH | apply ks_lits; exact H1 | apply ks_lits; exact H2].
    - apply pv_subst with (theta := theta); [exact IH | exact Hd |].
      unfold ctx_morphism, sort_of in *. intros x s Hx.
      apply ks_lits. apply Hm. exact Hx.
    - apply pa_nil.
    - apply pa_cons; assumption.
  Qed.
End ToLits.

(* Named Prop 1: translation keeps provable equality between the
   instance collages with external values (all sorts, empty context),
   with one list L2 for a given L1. *)
Definition pa_pres_core : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (tau : Ty),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    let J := sgt_out_pres o in
    forall L1 : list (Obj * Ty),
      Forall (lit_ok java_tys obj_test (inst_sch I)) L1 ->
      exists L2,
        Forall (lit_ok java_tys obj_test (inst_sch J)) L2 /\
        forall (u w : term V Ty Sym Fk1 Att1 Gen Sk Obj)
               (u' w' : term V Ty Sym Fk2 Att2 Gen Sk Obj),
          provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
            Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
            (with_lits (col_to_kb (inst_collage I)) L1) [] u w ->
          map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u = tr_ok u' ->
          map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M w = tr_ok w' ->
          provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
            Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (with_lits (col_to_kb (inst_collage J)) L2) [] u' w'.

(* Named Prop 2: an equation of the target schema with external values,
   in the context (v: t), lifts into J with external values. *)
Definition pa_lift_ty : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (tau : Ty),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    forall (W : list (Obj * Ty)) (v : V) (t : En2)
           (g' f : sch_term V Ty Sym Fk2 Att2 Obj),
      Forall (lit_ok java_tys obj_test (map_dst M)) W ->
      provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        empty_set_eq_dec empty_set_eq_dec Obj_eq_dec En2_eq_dec
        (with_lits (sch_theory (map_dst M)) W) [(v, inr t)] g' f ->
      exists L,
        Forall (lit_ok java_tys obj_test (inst_sch (sgt_out_pres o))) L /\
        provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
          Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
          (with_lits (col_to_kb (inst_collage (sgt_out_pres o))) L)
          [(v, inr t)]
          (col_sch_lift (Gen := Gen) (Sk := Sk) g')
          (col_sch_lift (Gen := Gen) (Sk := Sk) f).

(* Named Prop 3: for a source schema term g of type sort with external
   values in the context (v: s), and r of sort s in I, translating
   g[r] is substituting tr(r) into the translation of g. *)
Definition pa_trs_ty : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (tau : Ty),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    forall (s : En1) (v : V) (g : sch_term V Ty Sym Fk1 Att1 Obj)
           (L1 : list (Obj * Ty)) (tau' : Ty)
           (r : term V Ty Sym Fk1 Att1 Gen Sk Obj)
           (w : term V Ty Sym Fk2 Att2 Gen Sk Obj)
           (g' : sch_term V Ty Sym Fk2 Att2 Obj),
      Forall (lit_ok java_tys obj_test (map_src M)) L1 ->
      sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        empty_set_eq_dec empty_set_eq_dec Obj_eq_dec En1_eq_dec
        (with_lits (sch_theory (map_src M)) L1) [(v, inr s)] g = Some (inl tau') ->
      trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M g = tr_ok g' ->
      sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        (col_to_kb (inst_collage I)) [] r = Some (inr s) ->
      map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M r = tr_ok w ->
      map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
        (tm_subst (fun _ => r) (sch_term_lift g)) =
      tr_ok (tm_subst (fun _ => w) (col_sch_lift (Gen := Gen) (Sk := Sk) g')).

Lemma pw_ty_gap_pres_of (HC : pa_pres_core) :
  Proofs.sigma_pointwise_types.pw_ty_gap_pres.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o tau HS.
  pose proof (HC V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o tau HS) as HC1.
  cbv zeta in HC1 |- *.
  intros u1 u2 u1' u2' _ _ E1 E2 [L1 [HL1 HP]].
  destruct (HC1 L1 HL1) as [L2 [HL2 HT]].
  exists L2. split; [exact HL2|]. exact (HT _ _ _ _ HP E1 E2).
Qed.

Lemma pw_ty_gap_att_of (HL : pa_lift_ty) (HT : pa_trs_ty) :
  Proofs.sigma_pointwise_types.pw_ty_gap_att.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o tau HS.
  cbv zeta.
  intros t a s v g x y r ry Ha Hs Hx Hlift Hr Hrow Hry.
  pose proof (HL V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o tau HS) as LIFTT.
  pose proof (HT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o tau HS) as TRST.
  pose proof (Proofs.sigma_pw_trans_sort.sigma_pw_trans_sort_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o HS) as G1.
  destruct HS as (_ & HwfT & _ & Hwf & _ & _ & _ & Hsch & HPI & Hd & Hsgt).
  pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od dv d fuel M I o Hd Hsgt) as HPJ.
  set (J := Spec.sigma_tables.sgt_out_pres o) in *.
  set (To := Spec.sigma_tables.sgt_out_tables o) in *.
  destruct HPI as (NI & RI & EvI & UqI & FkI & _).
  destruct HPJ as (NJ & RJ & EvJ & UqJ & FkJ & _).
  pose proof (pwf_fibre_img E1d E2d M t s Hs) as Himg.
  apply pwf_sat_en_in in Hx. destruct Hx as (r0 & Hr0).
  pose proof (pwf_repr_of_row TI x s r0 NI Hr0) as Rep.
  rewrite Hr in Rep. injection Rep as <-.
  unfold pw_row in Hrow. rewrite Hr in Hrow.
  pose proof (RI x s r Hr0) as Rs.
  destruct (G1 s t r Himg Rs) as (w & Hw & Pw).
  rewrite Hw in Hrow.
  destruct (EvJ t w Pw) as (y0 & R & Ny & HyR & PwR).
  rewrite Hrow in Ny. injection Ny as <-.
  pose proof (pwf_repr_of_row To y t R NJ HyR) as RepJ.
  rewrite Hry in RepJ. injection RepJ as <-.
  destruct Hlift as ([L1 [HL1 HLs]] & Himg1 & g' & Htg & [W [HW HP]]).
  unfold Spec.base_saturate_correct.pres_provable,
    Spec.base_saturate_correct.pres_en_term in *.
  unfold col_theory in *.
  destruct (LIFTT W v t g' (t_att a (t_var v)) HW HP) as [L3 [HL3 P3]].
  pose proof (TRST s v g L1 tau r w g' HL1 HLs Htg Rs Hw) as Etr.
  exists (tm_subst (fun _ => w) (col_sch_lift (Gen := Gen) (Sk := Sk) g')).
  split; [exact Etr|].
  exists L3. split; [exact HL3|].
  (* sorts in J with the external values L3 *)
  destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P3)
    as [_ [s0 [_ Hs0]]].
  destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PwR)
    as [_ [s1 [Hw1 HR1]]].
  unfold sort_of in *.
  cbn [col_sch_lift] in Hs0.
  apply ksort_att_inv in Hs0. destruct Hs0 as (s2 & Hla & Hv).
  cbn [kb_sort ctx_lookup] in Hv.
  destruct (Vd v v) as [_|C]; [|exfalso; apply C; reflexivity].
  injection Hv as <-.
  rewrite Pw in Hw1. injection Hw1 as <-.
  assert (PwL := ks_lits _ L3 _ _ _ Pw).
  assert (PRL := ks_lits _ L3 _ _ _ HR1).
  eapply pv_trans.
  { apply pv_att with (s := s0).
    - apply pv_symm. apply pv_lits. exact PwR.
    - unfold sort_of. exact (ksort_att_intro _ _ _ _ _ _ Hla PRL).
    - unfold sort_of. exact (ksort_att_intro _ _ _ _ _ _ Hla PwL). }
  change (t_att a w) with
    (tm_subst (fun _ : V => w)
       (col_sch_lift (Gen := Gen) (Sk := Sk) (t_att a (t_var v)))).
  apply pv_symm.
  apply pv_subst with (theta := [(v, inr t)]).
  - exact P3.
  - intros x0 s3 Hx0. destruct Hx0.
  - intros x0 s3 Hx0. unfold sort_of in Hx0 |- *. cbn [kb_sort ctx_lookup] in Hx0.
    destruct (Vd x0 v); [|discriminate].
    injection Hx0 as <-. exact PwL.
Qed.

(* ------------------------------------------------------------------ *)
(* pa_lift_ty, proved: the target schema with external values W embeds *)
(* in J with the same W, at every sort and context.                    *)
(* ------------------------------------------------------------------ *)
Section LiftTy.
  Context {V Ty Sym En Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Variable D : schema V Ty En Sym Fk Att Obj.
  Variable J : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable HJ : inst_sch J = D.
  Variable W : list (Obj * Ty).

  Local Abbreviation E0 := empty_set_eq_dec.
  Local Abbreviation TH := (with_lits (sch_theory D) W).
  Local Abbreviation GL := (with_lits (col_to_kb (inst_collage J)) W).
  Local Abbreviation ksL := (kb_sort Vd Tyd Symd Fkd Attd E0 E0 Objd End).
  Local Abbreviation ksG := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation lkL := (sym_lookup Ty En Sym Fk Att Empty_set Empty_set Obj
                               Tyd Symd Fkd Attd E0 E0 Objd).
  Local Abbreviation lkG := (sym_lookup Ty En Sym Fk Att Gen Sk Obj
                               Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation PVL := (provable Vd Tyd Symd Fkd Attd E0 E0 Objd End).
  Local Abbreviation PVG := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation lift := (col_sch_lift (V := V) (Ty := Ty) (Sym := Sym) (Fk := Fk)
                                (Att := Att) (Obj := Obj) (Gen := Gen) (Sk := Sk)).

  Lemma Lsig : sig_syms (col_sig (inst_collage J))
             = sig_syms (col_sig (sch_collage (Gen := Empty_set) (Sk := Empty_set) D)).
  Proof. rewrite <- HJ. reflexivity. Qed.

  Lemma Latts : col_atts (inst_collage J)
              = col_atts (sch_collage (Gen := Empty_set) (Sk := Empty_set) D).
  Proof. rewrite <- HJ. reflexivity. Qed.

  Lemma Lfks : col_fks (inst_collage J)
             = col_fks (sch_collage (Gen := Empty_set) (Sk := Empty_set) D).
  Proof. rewrite <- HJ. reflexivity. Qed.

  Lemma Ltys : kb_tys GL = kb_tys TH.
  Proof. cbn [with_lits kb_tys col_to_kb]. unfold sch_theory. rewrite <- HJ. reflexivity. Qed.

  Lemma objs_in : forall p,
    In p (col_objs (sch_collage (Gen := Empty_set) (Sk := Empty_set) D)) ->
    In p (col_objs (inst_collage J)).
  Proof.
    intros p H. unfold col_objs in *. apply in_flat_map in H as [e [He Hp]].
    apply in_flat_map.
    cbn [sch_collage col_eqs] in He. rewrite in_app_iff, !in_map_iff in He.
    destruct He as [[se [<- Hse]] | [te [<- Hte]]].
    - exists (sch_eq_to_col (Gen := Gen) (Sk := Sk) se). split.
      + unfold inst_collage. cbn [col_eqs sch_collage]. rewrite HJ.
        rewrite !in_app_iff. left. left. apply in_map. exact Hse.
      + unfold sch_eq_to_col in *. cbn [ceq_lhs ceq_rhs] in *.
        rewrite !objs_sch_lift in *. exact Hp.
    - exists (ts_eq_to_col (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) (En := En) te). split.
      + unfold inst_collage. cbn [col_eqs sch_collage]. rewrite HJ.
        rewrite !in_app_iff. left. right. apply in_map. exact Hte.
      + unfold ts_eq_to_col in *. cbn [ceq_lhs ceq_rhs] in *.
        rewrite !objs_ts_lift in *. exact Hp.
  Qed.

  Lemma SORTall : forall (t : term V Ty Sym Fk Att Empty_set Empty_set Obj) c s,
    ksL (kb_syms TH) c t = Some s -> ksG (kb_syms GL) c (lift t) = Some s.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => forall c s, ksL (kb_syms TH) c t = Some s ->
                            ksG (kb_syms GL) c (lift t) = Some s)
      _ _ _ _ _ _ _).
    - intros x c s H. exact H.
    - intros f args HF c s H.
      destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [Hl HA]].
      cbn [col_sch_lift]. apply ksort_sym_intro with (ss := ss).
      + rewrite lkX by (intros o0 ty0; discriminate).
        rewrite lkX in Hl by (intros o0 ty0; discriminate).
        unfold sch_theory in Hl. rewrite lk_symI in Hl. rewrite lk_symI. rewrite Lsig. exact Hl.
      + clear H Hl. revert ss HA. induction HF as [|a l Ha _ IH]; intros ss HA;
          inversion HA; subst; cbn [map]; constructor; [apply Ha; assumption|].
        apply IH. assumption.
    - intros a u IH c s H.
      destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [Hl Hu]].
      cbn [col_sch_lift]. apply ksort_att_intro with (s0 := s0); [|exact (IH _ _ Hu)].
      rewrite lkX by (intros o0 ty0; discriminate).
      rewrite lkX in Hl by (intros o0 ty0; discriminate).
      unfold sch_theory in Hl. rewrite lk_attI in Hl. rewrite lk_attI. rewrite Latts. exact Hl.
    - intros k u IH c s H.
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [Hl Hu]].
      cbn [col_sch_lift]. apply ksort_fk_intro with (s0 := s0); [|exact (IH _ _ Hu)].
      rewrite lkX by (intros o0 ty0; discriminate).
      rewrite lkX in Hl by (intros o0 ty0; discriminate).
      unfold sch_theory in Hl. rewrite ks_fk in Hl. rewrite ks_fk. rewrite Lfks. exact Hl.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty c s H. apply ksort_obj_inv in H.
      unfold sch_theory in H.
      destruct (lkO_out _ _ _ _ _ H) as [E [Hin|Hin]];
        injection E as ->; cbn [col_sch_lift]; apply ksort_obj_intro.
      + cbn [with_lits kb_syms]. rewrite lk_app.
        rewrite (lk_obj_in _ o ty (objs_in _ Hin)). reflexivity.
      + apply lkO_in. exact Hin.
  Qed.

  Lemma DECL : forall c, ctx_declared TH c -> ctx_declared GL c.
  Proof.
    intros c Hd x s Hin. rewrite Ltys. exact (Hd x s Hin).
  Qed.

  Lemma LIFTall : forall c t t', PVL TH c t t' -> PVG GL c (lift t) (lift t').
  Proof.
    intros c t t' H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c l r s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u u' s _ IH H1 H2 | c k u u' s _ IH H1 H2
                   | gamma theta t t' sigma _ IH Hd Hm
                   | c | c t u ts us _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ =>
        provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End
          GL c (map lift ts) (map lift us));
      unfold sort_of in *.
    - apply pv_refl with (s := s); [apply DECL; exact Hd | apply SORTall; exact Hs].
    - apply pv_symm, IH.
    - eapply pv_trans; eassumption.
    - apply pv_ax with (s := s).
      + eapply Proofs.delta_inst_provable.eqs_lift. rewrite HJ. exact Hin.
      + apply DECL. exact Hd.
      + apply SORTall. exact H1.
      + apply SORTall. exact H2.
    - apply pv_sym with (s := s);
        [apply DECL; exact Hd | exact IH | exact (SORTall _ _ _ H1) | exact (SORTall _ _ _ H2)].
    - apply pv_att with (s := s);
        [exact IH | exact (SORTall _ _ _ H1) | exact (SORTall _ _ _ H2)].
    - apply pv_fk with (s := s);
        [exact IH | exact (SORTall _ _ _ H1) | exact (SORTall _ _ _ H2)].
    - rewrite !(Proofs.delta_inst_provable.lift_subst V Ty Sym Fk Att Gen Sk Obj).
      apply pv_subst with (theta := theta); [exact IH | apply DECL; exact Hd |].
      unfold ctx_morphism, sort_of in *. intros x s Hx.
      apply SORTall. apply Hm. exact Hx.
    - apply pa_nil.
    - cbn [map]. apply pa_cons; assumption.
  Qed.
End LiftTy.

Lemma pa_lift_ty_proof : pa_lift_ty.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o tau HS.
  intros W v t g' f HW HP.
  destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsgt).
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
                = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres o)).
  { unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I) as [J|e];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                     Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (HJ & _ & _ & _).
  exists W. split.
  - rewrite HJ. exact HW.
  - exact (LIFTall (Gend := Gd) (Skd := Skd) (map_dst M) (sgt_out_pres o) HJ W _ _ _ HP).
Qed.


(* ------------------------------------------------------------------ *)
(* pa_trs_ty, proved: with a constant substitution no sort hypothesis  *)
(* is needed on g, only that attribute images have one variable (map_wf). *)
(* ------------------------------------------------------------------ *)
Section SubstLift.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation stm := (term V Ty Sym Fk Att Empty_set Empty_set Obj).
  Local Abbreviation lift := (col_sch_lift (V := V) (Ty := Ty) (Sym := Sym) (Fk := Fk)
                                (Att := Att) (Obj := Obj) (Gen := Gen) (Sk := Sk)).

  Lemma tm_subst_symG : forall (sg : V -> tm) f args,
    tm_subst sg (t_sym f args) = t_sym f (map (tm_subst sg) args).
  Proof.
    intros sg f args. cbn [tm_subst]. f_equal;
    try (induction args as [|a l IH]; [reflexivity|]; cbn; f_equal; exact IH).
  Qed.

  Lemma subst_path : forall (sg : V -> tm) p (t : tm),
    tm_subst sg (apply_path p t) = apply_path p (tm_subst sg t).
  Proof.
    intros sg p; induction p as [|k p IH]; intros t; [reflexivity|].
    unfold apply_path in *. cbn [fold_left]. rewrite IH. reflexivity.
  Qed.

  Lemma lift_path : forall p (t : stm),
    lift (apply_path p t) = apply_path p (lift t).
  Proof.
    intros p; induction p as [|k p IH]; intros t; [reflexivity|].
    unfold apply_path in *. cbn [fold_left]. rewrite IH. reflexivity.
  Qed.

  Lemma lift_subst1 : forall x (U : stm) (T : stm),
    lift (term_subst1 Vd x U T) = term_subst1 Vd x (lift U) (lift T).
  Proof.
    intros x U.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun T => lift (term_subst1 Vd x U T) = term_subst1 Vd x (lift U) (lift T))
      _ _ _ _ _ _ _).
    - intros y. cbn [term_subst1 col_sch_lift]. destruct (Vd x y); reflexivity.
    - intros f args HF. cbn [term_subst1 col_sch_lift]. f_equal.
      rewrite !map_map. apply map_ext_in. intros a Ha.
      rewrite Forall_forall in HF. exact (HF a Ha).
    - intros a u IH. cbn [term_subst1 col_sch_lift]. rewrite IH. reflexivity.
    - intros k u IH. cbn [term_subst1 col_sch_lift]. rewrite IH. reflexivity.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty. reflexivity.
  Qed.

  Lemma lift_stl : forall (A : stm),
    lift (sch_term_lift (Gen := Empty_set) (Sk := Empty_set) A)
    = sch_term_lift (Gen := Gen) (Sk := Sk) A.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun A => lift (sch_term_lift (Gen := Empty_set) (Sk := Empty_set) A)
                = sch_term_lift (Gen := Gen) (Sk := Sk) A)
      _ _ _ _ _ _ _).
    - intros y. reflexivity.
    - intros f args HF. cbn [sch_term_lift col_sch_lift]. f_equal.
      rewrite !map_map. apply map_ext_in. intros a Ha.
      rewrite Forall_forall in HF. exact (HF a Ha).
    - intros a u IH. cbn [sch_term_lift col_sch_lift]. rewrite IH. reflexivity.
    - intros k u IH. cbn [sch_term_lift col_sch_lift]. rewrite IH. reflexivity.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty. reflexivity.
  Qed.

  Context {En Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls.

  Lemma subst_comm_lift : forall (sg : V -> tm) x en (R : tm) (t : stm) srt,
    has_sort obj_test D [] [(x, en)] t srt ->
    tm_subst sg (term_subst1 Vd x R (sch_term_lift t))
    = term_subst1 Vd x (tm_subst sg R) (sch_term_lift t).
  Proof.
    intros sg x en R.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => forall srt, has_sort obj_test D [] [(x, en)] t srt ->
        tm_subst sg (term_subst1 Vd x R (sch_term_lift t))
        = term_subst1 Vd x (tm_subst sg R) (sch_term_lift t))
      _ _ _ _ _ _ _).
    - intros y srt H. apply hs_var1 in H. destruct H as [-> _]. cbn.
      destruct (Vd x x) as [_|C]; [reflexivity | exfalso; apply C; reflexivity].
    - intros f args HF srt H.
      destruct (hs_sym_inv _ _ _ _ _ _ _ H) as [dom [cod [_ [_ H2]]]].
      cbn [sch_term_lift term_subst1]. rewrite tm_subst_symG. f_equal.
      rewrite !map_map. apply map_ext_in. intros a Ha.
      destruct (Forall2_in_l _ _ _ _ _ _ H2 Ha) as [d Hd].
      rewrite Forall_forall in HF. exact (HF a Ha _ Hd).
    - intros a arg IH srt H.
      destruct (hs_att_inv _ _ _ _ _ _ _ H) as [en' [ty [_ [_ H2]]]].
      cbn [sch_term_lift term_subst1 tm_subst]. rewrite (IH _ H2). reflexivity.
    - intros k arg IH srt H.
      destruct (hs_fk_inv _ _ _ _ _ _ _ H) as [e1 [e2 [_ [_ H2]]]].
      cbn [sch_term_lift term_subst1 tm_subst]. rewrite (IH _ H2). reflexivity.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty srt _. reflexivity.
  Qed.
End SubstLift.

(* The translation of an argument list (the inline fix of map_trans_term). *)
Fixpoint trlG {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Fk1d : forall x y : Fk1, {x = y} + {x <> y})
    (Att1d : forall x y : Att1, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (l : list (term V Ty Sym Fk1 Att1 Gen Sk Obj))
    : sum (list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) (trans_error Fk1 Att1) :=
  match l with
  | [] => inl []
  | x :: l' =>
      match map_trans_term Vd Fk1d Att1d M x with
      | tr_err e => inr e
      | tr_ok r =>
          match trlG Vd Fk1d Att1d M l' with
          | inr e => inr e
          | inl rs => inl (r :: rs)
          end
      end
  end.

Section TRS.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable Fk1d : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1d : forall x y : Att1, {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

  Lemma tr_symX {G S : Type} : forall f (args : list (term V Ty Sym Fk1 Att1 G S Obj)),
    map_trans_term Vd Fk1d Att1d M (t_sym f args) =
    match trlG Vd Fk1d Att1d M args with
    | inr e => tr_err e
    | inl rs => tr_ok (t_sym f rs)
    end.
  Proof.
    intros f args. cbn [map_trans_term].
    assert (E : forall l : list (term V Ty Sym Fk1 Att1 G S Obj),
      (fix trans_args (l0 : list (term V Ty Sym Fk1 Att1 G S Obj)) {struct l0}
         : sum (list (term V Ty Sym Fk2 Att2 G S Obj)) (trans_error Fk1 Att1) :=
         match l0 with
         | [] => inl []
         | x :: l' =>
             match map_trans_term Vd Fk1d Att1d M x with
             | tr_err e => inr e
             | tr_ok r =>
                 match trans_args l' with
                 | inr e => inr e
                 | inl rs => inl (r :: rs)
                 end
             end
         end) l = trlG Vd Fk1d Att1d M l).
    { induction l as [|x l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. }
    rewrite E. reflexivity.
  Qed.

  Local Abbreviation tr := (map_trans_term (Gen := Gen) (Sk := Sk) Vd Fk1d Att1d M).
  Local Abbreviation tr0 := (map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                               Vd Fk1d Att1d M).

  Variable HA : forall a img, map_att_img Att1d M a = Some img ->
    forall (R : term V Ty Sym Fk2 Att2 Gen Sk Obj) sg,
    tm_subst sg (term_subst1 Vd (ai_var img) R (sch_term_lift (ai_term img)))
    = term_subst1 Vd (ai_var img) (tm_subst sg R) (sch_term_lift (ai_term img)).

  Variable r : term V Ty Sym Fk1 Att1 Gen Sk Obj.
  Variable w : term V Ty Sym Fk2 Att2 Gen Sk Obj.
  Variable Hw : tr r = tr_ok w.

  Lemma TRSc : forall (g : term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj) g',
    tr0 g = tr_ok g' ->
    tr (tm_subst (fun _ => r) (sch_term_lift g))
    = tr_ok (tm_subst (fun _ => w) (col_sch_lift (Gen := Gen) (Sk := Sk) g')).
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 Empty_set Empty_set Obj
      (fun g => forall g', tr0 g = tr_ok g' ->
        tr (tm_subst (fun _ => r) (sch_term_lift g))
        = tr_ok (tm_subst (fun _ => w) (col_sch_lift (Gen := Gen) (Sk := Sk) g')))
      _ _ _ _ _ _ _).
    - intros x g' H. cbn [map_trans_term] in H. injection H as <-.
      cbn [sch_term_lift col_sch_lift tm_subst]. exact Hw.
    - intros f args HF g' H. rewrite tr_symX in H.
      destruct (trlG Vd Fk1d Att1d M args) as [gs|e] eqn:Eg; [|discriminate].
      injection H as <-.
      cbn [sch_term_lift col_sch_lift]. rewrite !tm_subst_symG, tr_symX.
      assert (K : trlG Vd Fk1d Att1d M
                    (map (tm_subst (fun _ => r)) (map sch_term_lift args))
                  = inl (map (tm_subst (fun _ => w)) (map (col_sch_lift (Gen := Gen) (Sk := Sk)) gs))).
      { revert gs Eg. induction HF as [|a l Ha _ IH]; intros gs Eg.
        - cbn in Eg. injection Eg as <-. reflexivity.
        - cbn [trlG] in Eg.
          destruct (tr0 a) as [a2|e] eqn:Ea; [|discriminate].
          destruct (trlG Vd Fk1d Att1d M l) as [l2|e] eqn:El; [|discriminate].
          injection Eg as <-. cbn [map trlG]. rewrite (Ha _ eq_refl), (IH _ eq_refl).
          reflexivity. }
      rewrite K. reflexivity.
    - intros a u IH g' H. cbn [map_trans_term] in H.
      destruct (tr0 u) as [u2|e] eqn:Eu; [|discriminate].
      destruct (map_att_img Att1d M a) as [img|] eqn:Ea; [|discriminate].
      injection H as <-.
      cbn [sch_term_lift tm_subst map_trans_term]. rewrite (IH _ eq_refl), Ea.
      f_equal. rewrite lift_subst1, lift_stl. rewrite (HA a img Ea). reflexivity.
    - intros k u IH g' H. cbn [map_trans_term] in H.
      destruct (tr0 u) as [u2|e] eqn:Eu; [|discriminate].
      destruct (map_fk_img Fk1d M k) as [[x path]|] eqn:Ek; [|discriminate].
      injection H as <-.
      cbn [sch_term_lift tm_subst map_trans_term]. rewrite (IH _ eq_refl), Ek.
      f_equal. rewrite lift_path, subst_path. reflexivity.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty g' H. cbn [map_trans_term] in H. injection H as <-. reflexivity.
  Qed.
End TRS.

Lemma pa_trs_ty_proof : pa_trs_ty.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o tau HS.
  intros s v g L1 tau' r w g' _ _ Htg _ Hw.
  destruct HS as (_ & _ & _ & Hwf & _).
  destruct Hwf as [_ [_ [_ [_ [_ [W6 _]]]]]].
  apply (TRSc Vd F1d A1d M); [|exact Hw | exact Htg].
  intros a img Ea R sg.
  assert (Hin : In (a, img) (map_atts M))
    by (apply maps_to_in; apply (lk_some A1d); exact Ea).
  destruct (W6 a img Hin) as [en' [ty' [_ [_ H3]]]].
  exact (subst_comm_lift Vd obj_test _ sg _ _ R _ _ H3).
Qed.

Lemma pw_ty_gap_att_proof : Proofs.sigma_pointwise_types.pw_ty_gap_att.
Proof. exact (pw_ty_gap_att_of pa_lift_ty_proof pa_trs_ty_proof). Qed.

