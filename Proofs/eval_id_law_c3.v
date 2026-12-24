(* Helpers for piece eval-id-law (conjunct 3 of coeval_id_iso).
   eil_sat_presents: eval_coeval_sat_presents with the decider hypothesis
   only at the collage the run built (the form coeval_id_iso gives). The
   proof is that of Proofs.eval_coeval_sat_presents, which uses the
   hypothesis only there. *)
From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_decide Spec.base_decide_free Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_decide_sound
  Spec.base_diverge_guard Spec.base_saturate_correct Spec.eval_coeval.
From CqlCoq Require Import Proofs.base_term Proofs.sigma_tables Proofs.sigma_sat_presents_core Proofs.eval_coeval.
From CqlCoq Require Import Proofs.base_talg_simplify Proofs.eval_coeval_sat_presents.
From Stdlib Require Import Sorting.Permutation.
From CqlCoq Require Import Spec.base_term Spec.base_instance Spec.base_decide_cong Spec.sigma_tables Spec.base_talg_simplify.

Lemma eil_sat_presents :
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    (forall Z q,
       sat_en_collage (Spec.rel_query.q_src Q) (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok q ->
       Spec.base_decide_sound.answers_right
          V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
          GD KD Obj_eq_dec En1_eq_dec
          (Spec.base_saturate_correct.col_theory Z) q) ->
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast XJ XQ JS JT JA Q
      = Spec.eval_coeval.cv_ok out ->
    Spec.base_saturate_correct.sat_presents
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD
      Obj_eq_dec En1_eq_dec
      (Spec.eval_coeval.cv_out_pres out) (Spec.eval_coeval.cv_out_tables out).
Proof.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
    o d fuel order reduction require fast XJ XQ JS JT JA Q out GD KD Hd H2.
  pose proof (coeval_tables_ok_iff_proof TE IM OK OV NM RT OX V Ty Sym En1 Fk1
    Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
    Obj_eq_dec o d fuel order reduction require fast XJ XQ JS JT JA Q out) as Hok.
  pose proof (coeval_tables_schema_proof TE IM OK OV NM RT OX V Ty Sym En1 Fk1
    Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
    Obj_eq_dec o d fuel order reduction require fast XJ XQ JS JT JA Q out) as Hsc.
  cbv zeta in Hok, Hsc.
  pose proof (proj1 Hok H2) as (P & C & T & A & R & Hout & _ & HC & _ & Hsat & _).
  pose proof (Hsc H2) as HS.
  subst out. cbn in HS, Hd |- *.
  unfold coeval_collage, Spec.base_talg_simplify.ts_inst_in_order in HC.
  destruct (Spec.base_talg_simplify.ts_reorder order (inst_eqs P)) as [es|] eqn:Hre;
    [|discriminate HC].
  injection HC as <-.
  pose proof (ts_reorder_perm_proof _ _ _ _ Hre) as Hperm.
  rewrite <- HS in Hsat, Hd.
  set (P' := Build_inst_pres (inst_sch P) (inst_gens P) (inst_sks P) es) in *.
  unfold saturate in Hsat.
  destruct (sat_en_collage (inst_sch P) (Spec.sigma_tables.sigma_collage P')) as [Z|w] eqn:HZ;
    [|discriminate Hsat].
  destruct (d fuel Z) as [q|why] eqn:Hdq; [|discriminate Hsat].
  assert (Hpres : sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD
            Obj_eq_dec En1_eq_dec P' T).
  { eapply (saturate_correct_sigma V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
            Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec d fuel P' Z q T HZ Hdq).
    - exact (Hd Z q eq_refl Hdq).
    - change (inst_sch P') with (inst_sch P). unfold saturate. rewrite HZ, Hdq. exact Hsat. }
  assert (Hiff : forall e, In e (inst_eqs P') <-> In e (inst_eqs P)).
  { intro e. cbn. split; intro H.
    - exact (Permutation_in e (Permutation_sym Hperm) H).
    - exact (Permutation_in e Hperm H). }
  exact (sat_presents_perm V Ty En1 Sym Fk1 Att1 _ _ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P P' eq_refl eq_refl eq_refl Hiff T Hpres).
Qed.

(* ------------------------------------------------------------------ *)
(* Conjunct 3 of coeval_id_iso, from facts about P and CT.             *)
(* ------------------------------------------------------------------ *)

From CqlCoq Require Import Spec.base_schema Spec.rel_query Spec.eval_coeval_pres
  Spec.eval_id_law.
From CqlCoq Require Spec.eval_query_id Proofs.eval_query_id Spec.pi_universal
  Spec.declare_monotone Proofs.declare_monotone Proofs.pi_inst Proofs.base_saturate
  Proofs.base_saturate_correct Proofs.base_talg Proofs.base_inst_model_sound_part1
  Proofs.eval_coeval_id_presents_two.
From CqlCoq Require Import Proofs.eval_coeval_chain_pres
  Proofs.base_inst_model_sound_lookup.
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma c3_kl_first {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k w :
  NoDup (map fst l) -> In (k, w) l -> key_lookup dec k l = Some w.
Proof.
  induction l as [|[k' w'] l IH]; intros ND H; [destruct H|].
  cbn [map fst] in ND. inversion ND as [|? ? Hn ND']; subst. cbn.
  destruct H as [E|H].
  - injection E as E1 E2. subst. destruct (dec k k) as [_|N]; [reflexivity|congruence].
  - destruct (dec k k') as [E|_].
    + subst. exfalso. apply Hn. apply in_map_iff. exists (k', w). auto.
    + exact (IH ND' H).
Qed.

Lemma c3_fst_unique {K X : Type} (l : list (K * X)) k a b :
  NoDup (map fst l) -> In (k, a) l -> In (k, b) l -> a = b.
Proof.
  induction l as [|[k' w'] l IH]; intros ND Ha Hb; [destruct Ha|].
  cbn [map fst] in ND. inversion ND as [|? ? Hn ND']; subst.
  destruct Ha as [Ea|Ha]; destruct Hb as [Eb|Hb].
  - congruence.
  - injection Ea as E1 E2. subst. exfalso. apply Hn. apply in_map_iff. exists (k, b). auto.
  - injection Eb as E1 E2. subst. exfalso. apply Hn. apply in_map_iff. exists (k, a). auto.
  - exact (IH ND' Ha Hb).
Qed.

Lemma c3_nodup_map_on {A B : Type} (f : A -> B) (l : list A) :
  NoDup l -> (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
Proof.
  induction l as [|a l IH]; intros ND Hi; cbn; [constructor|].
  inversion ND as [|? ? Hn ND']; subst. constructor.
  - intro H. apply in_map_iff in H as [b [Eb Hb]].
    assert (a = b) as <- by (apply Hi; [left; reflexivity|right; exact Hb|symmetry; exact Eb]).
    exact (Hn Hb).
  - apply IH; [exact ND'|]. intros x y Hx Hy E. apply Hi; [right|right|]; assumption.
Qed.

Lemma c3_kl_inr {V En Sk Att Ty : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (l : list (talg_gen Sk Att * Ty)) y :
  key_lookup (ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att_eq_dec)
    (inr y : ce_sk V En Sk Att) (map (fun p => (inr (fst p) : ce_sk V En Sk Att, snd p)) l)
  = key_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) y l.
Proof.
  induction l as [|[z ty] l IH]; [reflexivity|].
  cbn [map key_lookup fst snd].
  destruct (ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att_eq_dec (inr y) (inr z)) as [E|N];
    destruct (talg_gen_eq_dec Att_eq_dec Sk_eq_dec y z) as [E'|N'].
  - reflexivity.
  - exfalso. apply N'. congruence.
  - exfalso. apply N. congruence.
  - exact IH.
Qed.

Lemma c3_sat_en_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) en x :
  In x (sat_en En_eq_dec T en) -> exists r, In (x, (en, r)) (sat_rows T).
Proof.
  intro H. unfold sat_en in H. apply in_map_iff in H as [[x' r] [E H]].
  cbn in E. subst x'. exists r. eapply Proofs.base_saturate.rows_of_in. exact H.
Qed.

Lemma c3_in_sat_en {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) en x r :
  In (x, (en, r)) (sat_rows T) -> In x (sat_en En_eq_dec T en).
Proof.
  intro H. unfold sat_en. apply in_map_iff. exists (x, r). split; [reflexivity|].
  apply Proofs.base_saturate.rows_of_back. exact H.
Qed.

Lemma c3_sat_en_nodup {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) en :
  NoDup (map fst (sat_rows T)) -> NoDup (sat_en En_eq_dec T en).
Proof.
  intro ND. unfold sat_en, rows_of. rewrite map_map.
  exact (Proofs.pi_inst.nodup_filter_fst _ _ ND).
Qed.

Section C3.

  Variables V Ty Sym En Fk Att Gen Sk Obj Cls : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Variable v : V.
  Variable S : schema V Ty En Sym Fk Att Obj.
  Variable JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable JA : talg V Ty Sym Sk Att Obj.
  Variable P : inst_pres V Ty En Sym Fk Att (ce_gen V En) (ce_sk V En Sk Att) Obj.
  Variable CT : sat_tables V Ty En Sym Fk Att (ce_gen V En) (ce_sk V En Sk Att) Obj.
  Variable SV : list (Obj * Ty).

  Local Abbreviation G := (ce_gen V En).
  Local Abbreviation K := (ce_sk V En Sk Att).
  Local Abbreviation GD := (ce_gen_eq_dec V_eq_dec En_eq_dec).
  Local Abbreviation KD := (ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att_eq_dec).
  Local Abbreviation tm := (term V Ty Sym Fk Att G K Obj).
  Local Abbreviation PT := (Spec.base_saturate_correct.col_theory (inst_collage P)).
  Local Abbreviation PSO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec PT).
  Local Abbreviation PPR := (Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P).
  Local Abbreviation PET := (Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P).

  Hypothesis HP : coeval_pres V Ty Sym En Fk Att En Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec
    Att_eq_dec Sk_eq_dec Obj_eq_dec S JT JA (Spec.eval_query_id.query_id v S) = ce_ok P.
  Hypothesis HC : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P CT.
  Hypothesis Hinj : forall e x x', In e (sch_ens S) -> In x (sat_en En_eq_dec JT e) ->
    PPR (t_gen ((v, x, e) : G)) (t_gen ((v, x', e) : G)) -> x = x'.
  Hypothesis Htwo : forall en (t : tm), PET en t ->
    exists g : G, In (g, en) (inst_gens P) /\ PPR t (t_gen g).
  Hypothesis HNDJ : forall e, NoDup (sat_en En_eq_dec JT e).
  Hypothesis Hfkrow : forall t j k t2 j', In t (sch_ens S) ->
    In j (sat_en En_eq_dec JT t) ->
    key_lookup Fk_eq_dec k (sch_fks S) = Some (t, t2) ->
    sat_fk Fk_eq_dec JT k j = Some j' -> In j' (sat_en En_eq_dec JT t2).
  Hypothesis Hfk_en : forall k e1 e2, In (k, (e1, e2)) (sch_fks S) ->
    In e2 (sch_ens S) /\ In e1 (sch_ens S).
  Hypothesis Hatt_en : forall a e ty, In (a, (e, ty)) (sch_atts S) -> In e (sch_ens S).
  Hypothesis Hsk_ty : forall e x a ty, In e (sch_ens S) -> In x (sat_en En_eq_dec JT e) ->
    key_lookup Att_eq_dec a (sch_atts S) = Some (e, ty) ->
    key_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) (inr (x, a)) (talg_sks JA) = Some ty.

  Let P2 := Proofs.eval_coeval_id_presents_two.idp_sch V Ty Sym En Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
    v S JT JA P HP.

  Lemma c3_sch : inst_sch P = S.
  Proof. exact P2. Qed.

  Lemma c3_gens_of j en : In en (sch_ens S) -> In j (sat_en En_eq_dec JT en) ->
    In (((v, j, en) : G), en) (inst_gens P).
  Proof.
    exact (Proofs.eval_coeval_id_presents_two.idp_gens_of V Ty Sym En Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
      v S JT JA P HP j en).
  Qed.

  Lemma c3_gens_in (g : G) en : In (g, en) (inst_gens P) ->
    exists j, g = (v, j, en) /\ In en (sch_ens S) /\ In j (sat_en En_eq_dec JT en).
  Proof.
    exact (Proofs.eval_coeval_id_presents_two.idp_gens_in V Ty Sym En Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
      v S JT JA P HP g en).
  Qed.

  Lemma c3_gen_sort (g : G) en c : In (g, en) (inst_gens P) -> PSO c (t_gen g) = Some (inr en).
  Proof.
    exact (Proofs.eval_coeval_id_presents_two.idp_gen_sort V Ty Sym En Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
      v S JT JA P HP g en c).
  Qed.

  Lemma c3_fk_sort k (u : tm) e1 e2 c :
    key_lookup Fk_eq_dec k (sch_fks S) = Some (e1, e2) ->
    PSO c u = Some (inr e1) -> PSO c (t_fk k u) = Some (inr e2).
  Proof.
    exact (Proofs.eval_coeval_id_presents_two.idp_fk_sort V Ty Sym En Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
      v S JT JA P HP k u e1 e2 c).
  Qed.

  Lemma c3_fk_eq t j k t2 : In t (sch_ens S) -> In j (sat_en En_eq_dec JT t) ->
    key_lookup Fk_eq_dec k (sch_fks S) = Some (t, t2) ->
    exists j', sat_fk Fk_eq_dec JT k j = Some j' /\ In t2 (sch_ens S) /\
      In (Build_inst_eq (t_gen ((v, j', t2) : G)) (t_fk k (t_gen ((v, j, t) : G))))
         (inst_eqs P).
  Proof.
    exact (Proofs.eval_coeval_id_presents_two.idp_fk_eq V Ty Sym En Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
      v S JT JA P HP t j k t2).
  Qed.

  Lemma c3_sks : inst_sks P = ce_talg_sks _ _ _ _ _ _ _ JA.
  Proof.
    exact (Proofs.eval_coeval_id_presents_two.idp_sks V Ty Sym En Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
      v S JT JA P HP).
  Qed.

  Lemma c3_ax (l r : tm) s : In (Build_inst_eq l r) (inst_eqs P) ->
    PSO [] l = Some s -> PSO [] r = Some s -> PPR l r.
  Proof.
    intros H Hl Hr. unfold Spec.base_saturate_correct.pres_provable.
    eapply Spec.base_decide_sound.pv_ax; [|intros ? ? []|exact Hl|exact Hr].
    cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory col_to_kb].
    apply in_map_iff. exists (inst_eq_to_col (En:=En) (Build_inst_eq l r)).
    split; [reflexivity|]. unfold inst_collage. cbn [col_eqs].
    apply in_or_app. right. apply in_map. exact H.
  Qed.

  Lemma c3_att_sort a (u : tm) e1 ty c :
    key_lookup Att_eq_dec a (sch_atts S) = Some (e1, ty) ->
    PSO c u = Some (inr e1) -> PSO c (t_att a u) = Some (inl ty).
  Proof.
    intros Hk Hu. unfold Spec.base_decide_sound.sort_of. eapply ks_att_intro; [|exact Hu].
    cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory col_to_kb].
    rewrite att_lk.
    assert (E : col_atts (inst_collage P) = sch_atts S) by (rewrite <- c3_sch; reflexivity).
    rewrite E, Hk. reflexivity.
  Qed.

  Lemma c3_sk_sort x a ty c :
    key_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) (inr (x, a)) (talg_sks JA) = Some ty ->
    PSO c (t_sk (inr (inr (x, a)) : K)) = Some (inl ty).
  Proof.
    intro H. unfold Spec.base_decide_sound.sort_of. apply ks_sk_iff.
    cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory col_to_kb].
    rewrite sk_lk.
    assert (E : col_sks (inst_collage P) = inst_sks P) by reflexivity.
    assert (E2 : key_lookup KD (inr (inr (x, a)) : K) (ce_talg_sks _ _ _ _ _ _ _ JA) = Some ty)
      by (rewrite <- H; exact (c3_kl_inr V_eq_dec En_eq_dec Sk_eq_dec Att_eq_dec
            (talg_sks JA) (inr (x, a)))).
    rewrite E, c3_sks, E2. reflexivity.
  Qed.

  Lemma c3_att_eq t j a ty : In t (sch_ens S) -> In j (sat_en En_eq_dec JT t) ->
    key_lookup Att_eq_dec a (sch_atts S) = Some (t, ty) ->
    In (Build_inst_eq (t_sk (inr (inr (j, a)) : K)) (t_att a (t_gen ((v, j, t) : G))))
       (inst_eqs P).
  Proof.
    intros Ht Hj Hk.
    destruct (cep_eqs_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP t j Ht Hj)
      as [es [Hr Hin]].
    unfold ce_row_eqs, ce_block in Hr.
    rewrite (proj1 (Proofs.eval_query_id.query_id_block_of_proof V Ty En Sym Fk Att Obj
      En_eq_dec v S t) Ht) in Hr.
    match type of Hr with context [ce_all ?f (fks_from ?a ?b ?c ?d)] =>
      destruct (ce_all f (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hr] end.
    match type of Hr with context [ce_all ?f (atts_from ?a ?b ?c ?d)] =>
      destruct (ce_all f (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hr] end.
    injection Hr as <-.
    assert (Hp : In (a, ty) (atts_from En_eq_dec Att_eq_dec S t)).
    { unfold atts_from. apply in_map_iff. exists (a, (t, ty)). split; [reflexivity|].
      apply filter_In. split.
      - apply Proofs.base_saturate_correct.key_first. exact Hk.
      - cbn. destruct (En_eq_dec t t); [reflexivity|congruence]. }
    destruct (cep_all_ok _ _ _ Ea (a, ty) Hp) as [bs [Hf Hb]].
    cbn [fst snd] in Hf. unfold ce_att_eqs in Hf.
    destruct (q_att_of Att_eq_dec (Spec.eval_query_id.query_id v S) a) as [r|] eqn:Er;
      [|discriminate Hf].
    destruct (Proofs.eval_query_id.query_id_att_of_proof V Ty En Sym Fk Att Obj
      Att_eq_dec v S a) as [H1 _].
    assert (Hi : In a (map fst (sch_atts S))).
    { apply in_map_iff. exists (a, (t, ty)). split; [reflexivity|].
      exact (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Hk). }
    rewrite (H1 Hi) in Er. injection Er as <-.
    destruct (talg_att_value Att_eq_dec Sk_eq_dec JA j a) as [y|] eqn:Ey;
      [|discriminate Hf].
    apply Proofs.base_talg.talg_att_value_spec_proof in Ey as [-> _].
    cbn in Hf. injection Hf as <-.
    apply Hin. cbn [ce_where_eqs Spec.eval_query_id.query_id_block qb_where flat_map app].
    apply in_or_app. right. apply Hb. left. reflexivity.
  Qed.

  Lemma c3_sym (a b : tm) : PPR a b -> PPR b a.
  Proof. apply Spec.base_decide_sound.pv_symm. Qed.
  Lemma c3_trans (a b c : tm) : PPR a b -> PPR b c -> PPR a c.
  Proof. apply Spec.base_decide_sound.pv_trans. Qed.

  Lemma c3_lift (a b : tm) : PPR a b ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P SV a b.
  Proof.
    intro H. unfold Spec.pi_universal.pu_eq_with.
    pose proof Proofs.declare_monotone.declare_monotone_th_with_provable_proof as D.
    unfold Spec.declare_monotone.declare_monotone_th_with_provable in D.
    eapply D with (js1 := []) (ts1 := []).
    - intros p Hp. unfold Spec.declare_monotone.dm_declared,
        Spec.pi_universal.pu_term_values in Hp. cbn in Hp. destruct Hp.
    - exact H.
  Qed.

  Definition c3_f (e : En) (x : nat) : nat :=
    match sat_gen Fk_eq_dec GD CT ((v, x, e) : G) with Some y => y | None => 0 end.

  Lemma c3_f_row e x : In e (sch_ens S) -> In x (sat_en En_eq_dec JT e) ->
    exists r, In (c3_f e x, (e, r)) (sat_rows CT) /\ PPR (t_gen ((v, x, e) : G)) r.
  Proof.
    destruct HC as [_ [_ [_ [_ [_ Hg]]]]]. intros He Hx.
    destruct (Hg _ e (c3_gen_sort _ e [] (c3_gens_of x e He Hx))) as [y [r [Hy [Hr Hp]]]].
    exists r. unfold c3_f. rewrite Hy. auto.
  Qed.

  Lemma c3_iso : exists f,
    eil_iso Fk_eq_dec Att_eq_dec S
      (eil_tables_view En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec JT JA)
      (eil_coeval_view En_eq_dec Fk_eq_dec CT)
      (fun w1 w2 =>
         Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P SV
           w2 (eil_up w1))
      f.
  Proof.
    destruct HC as [ND [Hrep [_ [Huniq [Hfk _]]]]].
    exists c3_f. split; [|split].
    - intros e He. exists (sat_en En_eq_dec JT e), (sat_en En_eq_dec CT e).
      split; [reflexivity|]. split; [reflexivity|].
      assert (Hi : forall x y, In x (sat_en En_eq_dec JT e) -> In y (sat_en En_eq_dec JT e) ->
                c3_f e x = c3_f e y -> x = y).
      { intros x y Hx Hy E.
        destruct (c3_f_row e x He Hx) as [r [Hr Hpr]].
        destruct (c3_f_row e y He Hy) as [r' [Hr' Hpr']].
        rewrite E in Hr.
        assert (Er : (e, r) = (e, r')) by exact (c3_fst_unique _ _ _ _ ND Hr Hr').
        injection Er as <-.
        apply (Hinj e x y He Hx). exact (c3_trans _ _ _ Hpr (c3_sym _ _ Hpr')). }
      split; [|exact Hi].
      apply NoDup_Permutation.
      + apply c3_nodup_map_on; [apply HNDJ|exact Hi].
      + apply c3_sat_en_nodup. exact ND.
      + intro y. split.
        * intro H. apply in_map_iff in H as [x [<- Hx]].
          destruct (c3_f_row e x He Hx) as [r [Hr _]].
          exact (c3_in_sat_en _ _ _ _ _ Hr).
        * intro H. destruct (c3_sat_en_in _ _ _ _ H) as [r Hr].
          destruct (Htwo e r (Hrep y e r Hr)) as [g [Hg Hpg]].
          destruct (c3_gens_in g e Hg) as [x [-> [_ Hx]]].
          destruct (c3_f_row e x He Hx) as [r2 [Hr2 Hp2]].
          apply in_map_iff. exists x. split; [|exact Hx].
          symmetry. exact (Huniq y (c3_f e x) e e r r2 Hr Hr2
            (c3_trans _ _ _ Hpg Hp2)).
    - intros k e e' x l1 Hk Hl1 Hx. cbn in Hl1. injection Hl1 as <-.
      destruct (Hfk_en k e e' (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Hk))
        as [He' He].
      destruct (c3_fk_eq e x k e' He Hx Hk) as [j' [Hj' [_ Heq]]].
      exists j'. split; [exact Hj'|]. cbn.
      destruct (c3_f_row e x He Hx) as [r [Hr Hpr]].
      pose proof (Hrep (c3_f e x) e r Hr) as Hrs.
      destruct (Hfk (c3_f e x) e e' r k Hr (c3_fk_sort k r e e' [] Hk Hrs))
        as [y [r' [Hy [Hr' Hpr']]]].
      rewrite Hy. f_equal.
      pose proof (Hfkrow e x k e' j' He Hx Hk Hj') as Hjin.
      destruct (c3_f_row e' j' He' Hjin) as [r2 [Hr2 Hp2]].
      apply (Huniq y (c3_f e' j') e' e' r' r2 Hr' Hr2).
      pose proof (c3_gen_sort _ e [] (c3_gens_of x e He Hx)) as Hgs.
      pose proof (c3_gen_sort _ e' [] (c3_gens_of j' e' He' Hjin)) as Hgs'.
      apply (c3_trans _ _ _ (c3_sym _ _ Hpr')).
      apply (c3_trans _ (t_fk k (t_gen ((v, x, e) : G)))).
      { eapply Spec.base_decide_sound.pv_fk; [exact (c3_sym _ _ Hpr)|
          exact (c3_fk_sort k r e e' [] Hk Hrs)|exact (c3_fk_sort k _ e e' [] Hk Hgs)]. }
      apply (c3_trans _ (t_gen ((v, j', e') : G))); [|exact Hp2].
      apply c3_sym. eapply c3_ax; [exact Heq|exact Hgs'|exact (c3_fk_sort k _ e e' [] Hk Hgs)].
    - intros a e ty x l1 Ha Hl1 Hx. cbn in Hl1. injection Hl1 as <-.
      pose proof (Hatt_en a e ty (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Ha)) as He.
      pose proof (Hsk_ty e x a ty He Hx Ha) as Hty.
      exists (@t_sk V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att) Obj (inr (x, a))).
      destruct (c3_f_row e x He Hx) as [r [Hr Hpr]].
      pose proof (Hrep (c3_f e x) e r Hr) as Hrs.
      pose proof (c3_gen_sort _ e [] (c3_gens_of x e He Hx)) as Hgs.
      exists (t_att a r). split; [|split].
      + cbn. apply Proofs.base_talg.talg_att_value_spec_proof. split; [reflexivity|].
        exists ty. exact (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Hty).
      + cbn. unfold sat_repr. rewrite (c3_kl_first Nat.eq_dec _ _ _ ND Hr). reflexivity.
      + apply c3_lift.
        apply (c3_trans _ (t_att a (t_gen ((v, x, e) : G)))).
        { eapply Spec.base_decide_sound.pv_att; [exact (c3_sym _ _ Hpr)|
            exact (c3_att_sort a r e ty [] Ha Hrs)|exact (c3_att_sort a _ e ty [] Ha Hgs)]. }
        apply c3_sym. eapply c3_ax; [exact (c3_att_eq e x a ty He Hx Ha)|
          exact (c3_sk_sort x a ty [] Hty)|exact (c3_att_sort a _ e ty [] Ha Hgs)].
  Qed.

End C3.
From CqlCoq Require Proofs.delta_ynames_distinct.

Lemma c3_kl_all {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k w :
  (forall w', In (k, w') l -> w' = w) -> In (k, w) l -> key_lookup dec k l = Some w.
Proof.
  induction l as [|[k' w'] l IH]; intros Hall H; [destruct H|]. cbn.
  destruct (dec k k') as [<-|N].
  - f_equal. apply Hall. left. reflexivity.
  - destruct H as [E|H]; [injection E as E1 _; congruence|].
    apply IH; [|exact H]. intros w0 H0. apply Hall. right. exact H0.
Qed.

(* The type of the generator x.a of a type algebra: the target type of
   a's first entry. *)
Lemma c3_talg_att_ty {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (sc : schema V Ty En Sym Fk Att Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj) e x a ty :
  talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T = ta_ok A ->
  In e (sch_ens sc) -> In x (sat_en En_eq_dec T e) ->
  key_lookup Att_eq_dec a (sch_atts sc) = Some (e, ty) ->
  key_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) (inr (x, a)) (talg_sks A) = Some ty.
Proof.
  intros HA He Hx Ha.
  pose proof (Proofs.base_saturate_correct.key_first _ _ _ _ _ _ Ha) as Hf.
  pose proof (Proofs.base_talg.talg_of_att_gens_proof V Ty En Sym Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec sc C T A e x a ty HA He Hx Hf) as Hin.
  apply c3_kl_all; [|exact Hin].
  unfold talg_of in HA.
  Proofs.base_talg.case_ta HA HE1; try (simpl in HA; solve [inversion HA]).
  simpl in HA.
  Proofs.base_talg.case_ta HA HE2; try (simpl in HA; solve [inversion HA]).
  simpl in HA.
  injection HA as <-. cbn [talg_sks]. unfold talg_gens.
  intros w' H. apply in_app_or in H as [H|H].
  - apply in_map_iff in H as [[s0 t0] [E _]]. discriminate E.
  - apply in_flat_map in H as [en [_ H]]. apply in_flat_map in H as [x' [_ H]].
    apply in_map_iff in H as [[a' t'] [E H]]. injection E as E1 E2 E3. subst.
    unfold atts_from in H. apply in_map_iff in H as [[b0 [en0 t0]] [E H]].
    injection E as E1 E2. subst. apply filter_In in H as [H _].
    assert (Eq : (en0, w') = (e, ty)).
    { exact (c3_fst_unique _ _ _ _
        (Proofs.delta_ynames_distinct.dyd_first_keys_nodup Att_eq_dec (sch_atts sc)) H Hf). }
    congruence.
Qed.

Print Assumptions c3_iso.
