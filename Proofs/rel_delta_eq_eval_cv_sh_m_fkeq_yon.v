(* Proof of mfk_yon (piece rel-delta-eq-eval): path Yoneda in J.
   Route: b and p1 walk from j, so both are paths fk_path p tt; J's
   saturation presents J (saturate_correct_proof); j's representative u
   is a pun_path of J at t (pun_s09_row_path); walking fk_path p from j
   is J's normal form of fk_path p u, and p is a path of T from t
   (ecl_sat_fk_src); yn_core carries b = p1 of y(t) to
   fk_path p u = fk_path p' u in J; J's tables send provably equal terms
   to one row. Nothing assumed. *)
From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.base_term_type
  Spec.base_schema_check Spec.base_instance_check Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.delta_inst Spec.rel_toquery Spec.pi_coquery
  Spec.eval_inst Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check
  Spec.pi_universal Spec.eval_id_law Spec.rel_delta_eq_eval Spec.pi_inst
  Spec.base_inst_model_sound Spec.base_decide_free Spec.base_decide_cong
  Spec.base_transform Spec.pi_repr.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface.
From CqlCoq Require Proofs.eval_id_law_c4.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
Set Warnings "-register-all".
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_m_fkeq_iface.
From CqlCoq Require Proofs.pi_universal_nodup_yon2 Proofs.pi_universal_nodup_s09_lemmas
  Proofs.pi_universal_nodup_onto Proofs.eval_comp_law_path_s_w2_lhs_iff_fk
  Proofs.base_saturate Proofs.base_saturate_correct Proofs.pi_repr
  Proofs.ytab_nf_compose_b Spec.prov_eq_transform_cong.

Section W.
Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

(* A term that walks from a row is a path of foreign keys on tt. *)
Lemma mfy_walk_shape (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (j : nat)
    (b : term V Ty Sym Fk Att unit Empty_set Obj) (y : nat) :
  rsh_walk Fk_eq_dec JT j b = Some y ->
  exists p, b = Spec.pi_repr.fk_path p (t_gen tt).
Proof.
  revert y. induction b as [| | | k u IH | g | |]; intros y0 H; cbn [rsh_walk] in H; try discriminate H.
  - destruct (rsh_walk Fk_eq_dec JT j u) as [z|] eqn:E; [|discriminate H].
    destruct (IH z eq_refl) as [p ->].
    exists (p ++ [k]). rewrite Proofs.pi_repr.pr_fk_path_snoc. reflexivity.
  - destruct g. exists []. reflexivity.
Qed.

End W.

Section J.
Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
Variable T : Spec.base_schema.schema V Ty En Sym Fk Att Obj.
Variable IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
Variable dJ : decider V Ty En Sym Fk Att Gen Sk Obj
                (collage V Ty En Sym Fk Att Gen Sk Obj).
Variable fuelJ : nat.
Variable JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
Hypothesis HIS : inst_sch IJ = T.
Hypothesis HsatJ : saturate En_eq_dec Fk_eq_dec Gen_eq_dec dJ fuelJ
                     (inst_sch IJ) (inst_collage IJ) = run_ok JT.
Hypothesis SPJ : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec
  Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec IJ JT.

Local Abbreviation M := (@Spec.base_mapping.Build_mapping V Ty Sym En Fk Att En Fk Att Obj
                       T T [] [] []).

Lemma mfy_kl_uniq {X : Type} (l : list (nat * X)) k v v' :
  NoDup (map fst l) -> In (k, v) l -> In (k, v') l -> v = v'.
Proof.
  intros N H1 H2.
  pose proof (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_kl_nodup Nat.eq_dec l k v N H1) as E1.
  rewrite (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_kl_nodup Nat.eq_dec l k v' N H2) in E1.
  injection E1 as ->. reflexivity.
Qed.

Lemma mfy_sort (r : term V Ty Sym Fk Att Gen Sk Obj) e :
  Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M IJ r e ->
  Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec IJ e r.
Proof.
  intro H.
  exact (Proofs.pi_universal_nodup_yon2.yn_path_sort V Ty En Sym Fk Att Gen Sk Obj
           En Fk Att V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec En_eq_dec M IJ HIS r e H).
Qed.

(* Walking fk_path p from j is J's normal form of fk_path p u, and p is a
   path of T from t. *)
Lemma mfy_walk (u : term V Ty Sym Fk Att Gen Sk Obj) (t : En) (j : nat) :
  Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M IJ u t ->
  Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec JT u = Some j ->
  forall (p : list Fk) (y : nat),
  rsh_walk Fk_eq_dec JT j
    (Spec.pi_repr.fk_path p (@t_gen V Ty Sym Fk Att unit Empty_set Obj tt)) = Some y ->
  exists e,
    Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M IJ
      (Spec.pi_repr.fk_path p u) e
    /\ Spec.pi_repr.fk_path_end En_eq_dec Fk_eq_dec T t p = Some e
    /\ Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec JT
         (Spec.pi_repr.fk_path p u) = Some y.
Proof.
  intros Hu Hnu p. induction p as [|k p IH] using rev_ind; intros y H.
  - cbn in H. injection H as <-. exists t. split; [exact Hu|]. split; [reflexivity|exact Hnu].
  - rewrite Proofs.pi_repr.pr_fk_path_snoc in H. cbn [rsh_walk] in H.
    destruct (rsh_walk Fk_eq_dec JT j
                (Spec.pi_repr.fk_path p (@t_gen V Ty Sym Fk Att unit Empty_set Obj tt)))
      as [x|] eqn:W; [|discriminate H].
    destruct (IH x eq_refl) as (e & Hp & He & Hn).
    destruct SPJ as (ND & _ & Tt & _).
    destruct (Tt e _ (mfy_sort _ e Hp)) as (x0 & r & Hx0 & Hin & _).
    rewrite Hn in Hx0. injection Hx0 as <-.
    unfold sat_fk in H.
    destruct (key_lookup Nat.eq_dec x (sat_fks JT)) as [m|] eqn:Em; [|discriminate H].
    pose proof Em as Em0.
    apply Proofs.base_saturate.key_lookup_in in Em.
    destruct (Proofs.eval_comp_law_path_s_w2_lhs_iff_fk.ecl_sat_fk_src En_eq_dec
                Fk_eq_dec Gen_eq_dec dJ fuelJ _ _ JT HsatJ x m Em)
      as (e' & t' & Hrow & Hfk).
    destruct (Hfk k y (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ H)) as (e2 & Hk).
    pose proof (mfy_kl_uniq _ _ _ _ ND Hin Hrow) as Ee. injection Ee as <- _.
    rewrite HIS in Hk.
    exists e2. split; [|split].
    + rewrite Proofs.pi_repr.pr_fk_path_snoc.
      apply Proofs.pi_universal_nodup_onto.pun_path_fk with (t := e); [exact Hp|].
      apply Proofs.pi_universal_nodup_s09_lemmas.pun_s09_fks_from. exact Hk.
    + rewrite Proofs.ytab_nf_compose_b.yb_fpe_app, He. cbn.
      rewrite Hk. destruct (En_eq_dec e e) as [_|N]; [reflexivity|exfalso; exact (N eq_refl)].
    + rewrite Proofs.pi_repr.pr_fk_path_snoc. cbn [Spec.base_saturate_correct.sat_nf].
      rewrite Hn. unfold sat_fk. rewrite Em0. exact H.
Qed.

End J.

Theorem mfk_yon_proof : mfk_yon.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    T IJ dJ fuelJ JT dY fuelY YT t j b p1 x y1 y2
    HwfT HIS HIwf HJ HsatJ HdY Ht Hj HYT Hnf Hrep W1 W2.
  destruct HJ as (Z & qz & HZ & Hq & Hans).
  assert (SPJ : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec IJ JT).
  { refine (Proofs.base_saturate_correct.saturate_correct_proof V Ty En Sym Fk Att
              Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec En_eq_dec dJ fuelJ IJ Z qz JT _ Hq Hans HsatJ).
    rewrite HIS. exact HZ. }
  unfold saturate_inst in HsatJ.
  pose (M := @Spec.base_mapping.Build_mapping V Ty Sym En Fk Att En Fk Att Obj
               T T [] [] []).
  assert (Hsch : inst_sch IJ = Spec.base_mapping.map_dst M) by exact HIS.
  destruct (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_row_path V Ty Sym En Fk Att
              En Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec M IJ JT j t
              Hsch SPJ Hj) as (u & Hru & Hpu).
  pose proof SPJ as (ND & _ & Tt & Dist & _).
  (* J's normal form of u is j *)
  assert (Hnu : Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec JT u = Some j).
  { destruct (Tt t u (mfy_sort V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                En_eq_dec T IJ HIS u t Hpu)) as (x0 & r & Hx0 & Hin0 & Hpr).
    unfold sat_repr in Hru.
    destruct (key_lookup Nat.eq_dec j (sat_rows JT)) as [[ej rj]|] eqn:Ej;
      [|discriminate Hru].
    injection Hru as ->.
    apply Proofs.base_saturate.key_lookup_in in Ej.
    rewrite Hx0. f_equal.
    refine (Dist x0 j t ej r u Hin0 Ej _).
    apply Spec.base_decide_sound.pv_symm. exact Hpr. }
  destruct (mfy_walk_shape V Ty En Sym Fk Att Gen Sk Obj Fk_eq_dec JT j b y1 W1) as [p ->].
  destruct (mfy_walk_shape V Ty En Sym Fk Att Gen Sk Obj Fk_eq_dec JT j p1 y2 W2) as [p' ->].
  destruct (mfy_walk V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec T IJ dJ fuelJ
              JT HIS HsatJ SPJ u t j Hpu Hnu p y1 W1) as (e & Hp & He & Hn1).
  destruct (mfy_walk V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec T IJ dJ fuelJ
              JT HIS HsatJ SPJ u t j Hpu Hnu p' y2 W2) as (e' & Hp' & _ & Hn2).
  destruct (Proofs.pi_universal_nodup_yon2.yn_core V Ty En Sym Fk Att Gen Sk Obj
              En Fk Att V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec En_eq_dec dY fuelY M IJ Hsch YT u t e p x _
              HYT (fun Z0 q0 H0 => HdY Z0 q0 H0) Hpu He Hnf Hrep)
    as (u1 & u2 & G1 & G2 & G3).
  rewrite Proofs.pi_universal_nodup_yon2.yn_graft_path in G1, G2.
  injection G1 as <-. injection G2 as <-.
  destruct (Tt e _ (mfy_sort V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                En_eq_dec T IJ HIS _ e Hp)) as (z1 & r1 & Hz1 & Hin1 & Hpr1).
  destruct (Tt e' _ (mfy_sort V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                En_eq_dec T IJ HIS _ e' Hp')) as (z2 & r2 & Hz2 & Hin2 & Hpr2).
  rewrite Hn1 in Hz1. injection Hz1 as <-.
  rewrite Hn2 in Hz2. injection Hz2 as <-.
  refine (Dist y1 y2 e e' r1 r2 Hin1 Hin2 _).
  unfold Spec.base_saturate_correct.pres_provable in *.
  eapply Spec.base_decide_sound.pv_trans; [apply Spec.base_decide_sound.pv_symm; exact Hpr1|].
  eapply Spec.base_decide_sound.pv_trans; [exact G3|exact Hpr2].
Qed.

Print Assumptions mfk_yon_proof.
