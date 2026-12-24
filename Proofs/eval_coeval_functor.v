(* Proofs/eval_coeval_functor.v: proofs of Spec/eval_coeval_functor.v.
   eval_coeval_functor_id_proof and eval_coeval_functor_comp_proof are
   proved, both closed under the global context. *)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_transform Spec.base_transform_id_comp Spec.base_diverge_guard.
From CqlCoq Require Proofs.base_saturate Proofs.base_saturate_roundtrip
  Proofs.tf_apply_id_comp Proofs.base_transform_id_comp Proofs.eval_functor.
From CqlCoq Require Spec.rel_query Spec.eval_inst Spec.eval_coeval_pres
  Spec.eval_coeval Spec.eval_coeval_trans Spec.eval_coeval_functor.
Set Warnings "-register-all".

Section EcfInv.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
Context (V_eq_dec    : forall x y : V,    {x = y} + {x <> y}).
Context (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}).
Context (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}).
Context (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}).
Context (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}).
Context (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}).
Context (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}).
Context (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}).
Context (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}).
Context (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}).
Context (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}).
Context (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}).
Context (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}).
Context (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}).

(* Inversion of ecf_eval: an ecfa_ok answer says that both sides saturated
   and built their type algebras, and that coeval_trans_checked answered
   ecta_ok with the same output o. This is the first step of both laws. *)
Lemma ecf_eval_ok_sides
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (dopts : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
    (reduction : Z) (fast : bool)
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
    (s1 : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
            Gen1 Sk1 Obj)
    (s2 : Spec.eval_coeval_functor.ecf_side V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
            Gen2 Sk2 Obj)
    o F :
  Spec.eval_coeval_functor.ecf_eval V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
    Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test dopts fuel
    reduction fast Q h s1 s2 = Spec.eval_coeval_functor.ecfa_ok o F ->
  exists T1 A1 T2 A2,
    Spec.eval_coeval_functor.ecf_side_of V_eq_dec Ty_eq_dec En2_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      (Spec.eval_coeval_functor.ecfs_sat s1)
      (Spec.eval_coeval_functor.ecfs_sat_fuel s1)
      (Spec.base_transform.tf_src h) = Spec.eval_coeval_functor.ecfr_ok T1 A1 /\
    Spec.eval_coeval_functor.ecf_side_of V_eq_dec Ty_eq_dec En2_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      (Spec.eval_coeval_functor.ecfs_sat s2)
      (Spec.eval_coeval_functor.ecfs_sat_fuel s2)
      (Spec.base_transform.tf_dst h) = Spec.eval_coeval_functor.ecfr_ok T2 A2 /\
    Spec.eval_coeval_trans.coeval_trans_checked V Ty Sym En1 Fk1 Att1
      En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec Cls java_tys obj_test
      dopts fuel reduction fast (Spec.eval_coeval_functor.ecfs_coeval s1)
      (Spec.eval_coeval_functor.ecfs_coeval s2)
      Q h T1 A1 T2 A2 = Spec.eval_coeval_trans.ecta_ok o.
Proof.
  intro H.
  unfold Spec.eval_coeval_functor.ecf_eval in H.
  destruct (Spec.eval_coeval_functor.ecf_side_of V_eq_dec Ty_eq_dec En2_eq_dec
              Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
              (Spec.eval_coeval_functor.ecfs_sat s1)
              (Spec.eval_coeval_functor.ecfs_sat_fuel s1)
              (Spec.base_transform.tf_src h)) as [T1 A1|w1] eqn:E1;
    [ | cbn in H; discriminate ].
  cbn in H.
  destruct (Spec.eval_coeval_functor.ecf_side_of V_eq_dec Ty_eq_dec En2_eq_dec
              Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
              (Spec.eval_coeval_functor.ecfs_sat s2)
              (Spec.eval_coeval_functor.ecfs_sat_fuel s2)
              (Spec.base_transform.tf_dst h)) as [T2 A2|w2] eqn:E2;
    [ | cbn in H; discriminate ].
  cbn in H.
  destruct (Spec.eval_coeval_trans.coeval_trans_checked V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
              Gen2_eq_dec Sk2_eq_dec Obj_eq_dec Cls java_tys obj_test
              dopts fuel reduction fast (Spec.eval_coeval_functor.ecfs_coeval s1)
              (Spec.eval_coeval_functor.ecfs_coeval s2)
              Q h T1 A1 T2 A2) as [o'|a1|a2|a3|a4|a5|a6|a7|a8|a9|a10] eqn:EC;
    try (cbn in H; discriminate).
  (* the ok branch: the two equation listings must succeed; then o' = o *)
  destruct (Spec.eval_coeval_trans.coeval_inst_eqs (Fk2 := Fk2) V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec
              Sk1_eq_dec Obj_eq_dec (Spec.rel_query.q_src Q)
              (Spec.eval_coeval.cv_out_pres (Spec.eval_coeval_trans.ecto_src o'))
              (Spec.eval_coeval.cv_out_tables (Spec.eval_coeval_trans.ecto_src o'))
              (Spec.eval_coeval.cv_out_simp (Spec.eval_coeval_trans.ecto_src o')))
    as [w3|eqs1] eqn:E3; try (cbn in H; discriminate).
  destruct (Spec.eval_coeval_trans.coeval_inst_eqs (Fk2 := Fk2) V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec
              Sk2_eq_dec Obj_eq_dec (Spec.rel_query.q_src Q)
              (Spec.eval_coeval.cv_out_pres (Spec.eval_coeval_trans.ecto_dst o'))
              (Spec.eval_coeval.cv_out_tables (Spec.eval_coeval_trans.ecto_dst o'))
              (Spec.eval_coeval.cv_out_simp (Spec.eval_coeval_trans.ecto_dst o')))
    as [w4|eqs2] eqn:E4; try (cbn in H; discriminate).
  injection H as Ho _.
  subst o'.
  exists T1, A1, T2, A2.
  split; [reflexivity|].
  split; [reflexivity|].
  exact EC.
Qed.

End EcfInv.

(* ------------------------------------------------------------------ *)
(* Identity law.                                                       *)
(* ------------------------------------------------------------------ *)

Import Spec.eval_coeval_trans.
Import Spec.eval_coeval_functor.

Ltac dsto H E :=
  cbv beta iota zeta in H;
  match type of H with
  | context [match ?x with _ => _ end] =>
      lazymatch x with
      | context [match _ with _ => _ end] => fail
      | _ => destruct x eqn:E
      end
  end; try discriminate H.

Ltac dst H E :=
  cbv beta iota zeta in H;
  first [ discriminate H
  | match type of H with
    | context [match ?x with _ => _ end] =>
        lazymatch x with
        | context [match _ with _ => _ end] => fail
        | _ => destruct x eqn:E
        end
    end ].
Ltac dstr H := repeat (let E := fresh "E" in dst H E).

Section Loops.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
Context (V_eq_dec    : forall x y : V,    {x = y} + {x <> y}).
Context (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}).
Context (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}).
Context (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}).
Context (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}).
Context (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}).
Context (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}).
Context (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}).
Context (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}).
Context (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}).
Context (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}).
Context (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}).
Context (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}).
Context (java_tys : list (Ty * Cls)).
Context (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict).

Lemma gloop_map h T1 T2 F0 l gs
    (k : Spec.eval_coeval_pres.ce_gen V En2 -> Spec.eval_coeval_pres.ce_gen V En2) :
  (forall g g', coeval_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec h T1 T2 g
      = Spec.eval_trans.etr_ok g' -> g' = k g) ->
  ect_gens_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Cls java_tys obj_test h T1 T2 F0 l = inl gs ->
  gs = map (fun p => (fst p, k (fst p))) l.
Proof.
  intro Hk. revert gs. induction l as [|[g e] l IH]; intros gs H.
  - cbn [ect_gens_loop] in H. injection H as <-. reflexivity.
  - cbn [ect_gens_loop] in H.
    destruct (coeval_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec h T1 T2 g)
      as [g'|w] eqn:E; [|discriminate].
    dsto H E1. dsto H E2. cbv beta iota zeta in H.
    injection H as <-. cbn. rewrite (Hk g g' E), (IH _ eq_refl). reflexivity.
Qed.

Lemma sloop_map h T1 T2 A2 F0 l ss
    (k : Spec.eval_coeval_pres.ce_sk V En2 Sk1 Att2 ->
         Spec.base_term.term V Ty Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
           (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) Obj) :
  (forall s u, coeval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec h T1 T2 A2 s = Spec.eval_trans.etr_ok u -> u = k s) ->
  ect_sks_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Cls java_tys obj_test h T1 T2 A2 F0 l = inl ss ->
  ss = map (fun p => (fst p, k (fst p))) l.
Proof.
  intro Hk. revert ss. induction l as [|[s e] l IH]; intros ss H.
  - cbn [ect_sks_loop] in H. injection H as <-. reflexivity.
  - cbn [ect_sks_loop] in H.
    destruct (coeval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec h T1 T2 A2 s)
      as [u|w] eqn:E; [|discriminate].
    dsto H E1. dsto H E2. cbv beta iota zeta in H.
    injection H as <-. cbn. rewrite (Hk s u E), (IH _ eq_refl). reflexivity.
Qed.

Lemma gloop_inr h T1 T2 F0 l a :
  ect_gens_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Cls java_tys obj_test h T1 T2 F0 l = inr a ->
  forall o, a <> ecta_ok o.
Proof.
  revert a. induction l as [|[g e] l IH]; intros a H.
  - cbn [ect_gens_loop] in H. discriminate.
  - cbn [ect_gens_loop] in H.
    dstr H. all: injection H as <-.
    all: intros o Ho; first [discriminate Ho | exact (IH _ eq_refl _ Ho)
      | exact (IH _ ltac:(eassumption) _ Ho)].
Qed.

Lemma sloop_inr h T1 T2 A2 F0 l a :
  ect_sks_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Cls java_tys obj_test h T1 T2 A2 F0 l = inr a ->
  forall o, a <> ecta_ok o.
Proof.
  revert a. induction l as [|[g e] l IH]; intros a H.
  - cbn [ect_sks_loop] in H. discriminate.
  - cbn [ect_sks_loop] in H.
    dstr H. all: injection H as <-.
    all: intros o Ho; first [discriminate Ho | exact (IH _ eq_refl _ Ho)
      | exact (IH _ ltac:(eassumption) _ Ho)].
Qed.

End Loops.

Lemma coeval_trans_gen_id {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  Fk2_eq_dec Gen_eq_dec (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  En2_eq_dec d fuel
  (J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj) T g g' :
  saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel J = run_ok T ->
  coeval_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Gen Sk Obj
    Fk2_eq_dec Gen_eq_dec Gen_eq_dec (Spec.base_transform_id_comp.tf_id J) T T g
    = Spec.eval_trans.etr_ok g' ->
  g' = g.
Proof.
  intros HS H. destruct g as [[v j] t]. unfold coeval_trans_gen, ect_h_repr,
    Spec.eval_trans.et_repr in H.
  destruct (sat_repr T j) as [a|] eqn:R; cbn [Spec.eval_trans.et_bind] in H;
    [|discriminate].
  destruct (Spec.eval_trans.et_trans0 V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk
              Gen Sk Obj Gen_eq_dec (Spec.base_transform_id_comp.tf_id J) a)
    as [b|w] eqn:E; cbn [Spec.eval_trans.et_bind] in H; [|discriminate].
  destruct (talg_nf Fk2_eq_dec Gen_eq_dec T b) as [x'|] eqn:N;
    cbn [Spec.eval_trans.et_bind] in H; [|discriminate].
  injection H as <-.
  apply (Proofs.eval_functor.et_trans0_apply Gen_eq_dec Sk_eq_dec) in E.
  apply Proofs.tf_apply_id_comp.tf_apply_id_proof in E. subst b.
  rewrite (Proofs.eval_functor.sat_inst_repr_nf _ _ _ _ _ J T j a HS R) in N.
  injection N as <-. reflexivity.
Qed.

Lemma coeval_trans_sk_id {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  Fk2_eq_dec Att2_eq_dec Gen_eq_dec (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  En2_eq_dec d fuel
  (J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj) T
  (A : talg V Ty Sym Sk Att2 Obj) s u :
  saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel J = run_ok T ->
  coeval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Gen Sk Obj
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec
    (Spec.base_transform_id_comp.tf_id J) T T A s
    = Spec.eval_trans.etr_ok u ->
  u = t_sk s.
Proof.
  intros HS H. destruct s as [[[v j] t]|y].
  - unfold coeval_trans_sk, ect_h_repr, Spec.eval_trans.et_repr in H.
    destruct (sat_repr T j) as [a|] eqn:R; cbn [Spec.eval_trans.et_bind] in H;
      [|discriminate].
    destruct (Spec.eval_trans.et_trans0 V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk
                Gen Sk Obj Gen_eq_dec (Spec.base_transform_id_comp.tf_id J) a)
      as [b|w] eqn:E; cbn [Spec.eval_trans.et_bind] in H; [|discriminate].
    destruct (talg_nf Fk2_eq_dec Gen_eq_dec T b) as [x'|] eqn:N;
      cbn [Spec.eval_trans.et_bind] in H; [|discriminate].
    injection H as <-.
    apply (Proofs.eval_functor.et_trans0_apply Gen_eq_dec Sk_eq_dec) in E.
    apply Proofs.tf_apply_id_comp.tf_apply_id_proof in E. subst b.
    rewrite (Proofs.eval_functor.sat_inst_repr_nf _ _ _ _ _ J T j a HS R) in N.
    injection N as <-. reflexivity.
  - unfold coeval_trans_sk in H.
    destruct y as [s|[x a]].
    + cbn [Spec.eval_inst.ev_reprT Spec.eval_trans.et_of_src
           Spec.eval_trans.et_bind] in H.
      destruct (tf_apply Gen_eq_dec Sk_eq_dec (Spec.base_transform_id_comp.tf_id J)
                  (t_sk s)) as [w|m] eqn:E; [|discriminate].
      apply Proofs.tf_apply_id_comp.tf_apply_id_proof in E. subst w.
      cbn [Spec.eval_inst.ev_intoY Spec.eval_inst.ev_of_option
           Spec.eval_trans.et_of_dst] in H.
      destruct (talg_sk_value Att2_eq_dec Sk_eq_dec A s) as [v|] eqn:SV;
        cbn [Spec.eval_trans.et_of_dst Spec.eval_trans.et_bind] in H;
        [|discriminate].
      injection H as <-. unfold talg_sk_value in SV.
      destruct (talg_gen_mem _ _ _ _); [|discriminate].
      injection SV as <-. reflexivity.
    + cbn [Spec.eval_inst.ev_reprT] in H.
      unfold Spec.eval_inst.ev_repr, Spec.eval_inst.ev_bind,
        Spec.eval_inst.ev_of_option, Spec.eval_trans.et_of_src,
        Spec.eval_trans.et_bind in H.
      destruct (sat_repr T x) as [r|] eqn:R; cbv beta iota in H; [|discriminate].
      destruct (tf_apply Gen_eq_dec Sk_eq_dec (Spec.base_transform_id_comp.tf_id J)
                  (t_att a r)) as [w|m] eqn:E; [|discriminate].
      apply Proofs.tf_apply_id_comp.tf_apply_id_proof in E. subst w.
      cbn [Spec.eval_inst.ev_intoY] in H.
      unfold Spec.eval_inst.ev_bind, Spec.eval_inst.ev_of_option,
        Spec.eval_trans.et_of_dst, Spec.eval_trans.et_bind in H.
      rewrite (Proofs.eval_functor.sat_inst_repr_nf _ _ _ _ _ J T x r HS R) in H.
      destruct (talg_att_value Att2_eq_dec Sk_eq_dec A x a) as [v|] eqn:AV;
        cbv beta iota in H; [|discriminate].
      injection H as <-. unfold talg_att_value in AV.
      destruct (talg_gen_mem _ _ _ _); [|discriminate].
      injection AV as <-. reflexivity.
Qed.

Section LoopsId.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
Context (V_eq_dec    : forall x y : V,    {x = y} + {x <> y}).
Context (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}).
Context (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}).
Context (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}).
Context (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}).
Context (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}).
Context (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}).
Context (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}).
Context (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).
Context (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}).
Context (java_tys : list (Ty * Cls)).
Context (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict).

Lemma gloop_id d fuel J T F0 l gs :
  saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel J = run_ok T ->
  ect_gens_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Gen_eq_dec Sk_eq_dec
    Cls java_tys obj_test (Spec.base_transform_id_comp.tf_id J) T T F0 l = inl gs ->
  gs = map (fun p => (fst p, fst p)) l.
Proof.
  intros HS H.
  refine (gloop_map V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Gen_eq_dec
    Sk_eq_dec java_tys obj_test _ _ _ _ _ _ (fun g => g) _ H).
  intros g g' Hq.
  exact (coeval_trans_gen_id Fk2_eq_dec Gen_eq_dec Sk_eq_dec En2_eq_dec _ _
           J T _ _ HS Hq).
Qed.

Lemma sloop_id d fuel J T A F0 l ss :
  saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel J = run_ok T ->
  ect_sks_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec
    Sk_eq_dec Cls java_tys obj_test (Spec.base_transform_id_comp.tf_id J) T T A
    F0 l = inl ss ->
  ss = map (fun p => (fst p, t_sk (fst p))) l.
Proof.
  intros HS H.
  refine (sloop_map V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec
    Sk_eq_dec java_tys obj_test _ _ _ _ _ _ _ (fun s => t_sk s) _ H).
  intros s u Hq.
  exact (coeval_trans_sk_id Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec En2_eq_dec
           _ _ J T A _ _ HS Hq).
Qed.

End LoopsId.

Lemma ecf_side_of_sat
  {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
  d n J T A :
  ecf_side_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec d n J = ecfr_ok T A ->
  saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d n J = run_ok T.
Proof.
  unfold ecf_side_of.
  destruct (saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d n J) as [T0|w];
    [|discriminate].
  destruct (talg_of _ _ _ _ _ _ _ _ _ _ _ T0) as [A0|w]; [|discriminate].
  intro H. injection H as <- _. reflexivity.
Qed.

Theorem eval_coeval_functor_id_proof : eval_coeval_functor_id.
Proof.
  unfold eval_coeval_functor_id.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test dopts fuel reduction fast Q J s o F H.
  unfold ecf_eval in H.
  change (Spec.base_transform.tf_src (tf_id J)) with J in H.
  change (Spec.base_transform.tf_dst (tf_id J)) with J in H.
  destruct (ecf_side_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec (ecfs_sat s)
              (ecfs_sat_fuel s) J) as [T A|w] eqn:ES; [|discriminate].
  pose proof (ecf_side_of_sat _ _ _ _ _ _ _ _ _ _ _ _ _ _ ES) as HS.
  dst H EC.
  unfold coeval_trans_checked in EC.
  change (Spec.base_transform.tf_src (tf_id J)) with J in EC.
  change (Spec.base_transform.tf_dst (tf_id J)) with J in EC.
  dstr EC.
  all: try (exfalso; eapply gloop_inr; [eassumption | exact EC]).
  all: try (exfalso; eapply sloop_inr; [eassumption | exact EC]).
  all: (inversion EC; subst; clear EC).
  all: cbn [ecto_src ecto_dst] in H.
  all: dstr H.
  all: injection H as <- <-.
  all: pose proof (gloop_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HS E2) as Hl.
  all: pose proof (sloop_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HS E3) as Hk.
  all: subst l l0.
  all: (match goal with
        | |- tf_same _ _ ?F (tf_id ?P) =>
            enough (EF : F = tf_id P) by
              (rewrite EF; apply Proofs.eval_functor.tf_same_refl)
        end;
        unfold ecf_tf, coeval_trans_tf, tf_id; cbn;
        rewrite map_map; reflexivity).
Qed.


(* ------------------------------------------------------------------ *)
(* Composite law: helpers.                                             *)
(* ------------------------------------------------------------------ *)

(* An entry (s, Sk k) that passes the shape check names a labelled null
   k of the check's target. *)
Lemma fbs_none {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
  java_tys (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
  Vd Tyd Ed Symd Fkd Attd S1d G2d
  (S2d : forall x y : Sk2, {x = y} + {x <> y})
  (T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  s k :
  Spec.base_transform_shape.first_bad_sk_entry java_tys obj_test Vd Tyd Ed
    Symd Fkd Attd S1d G2d S2d T [(s, t_sk k)] = None ->
  exists ty, assoc_lookup S2d k (inst_sks (Spec.base_transform.tf_dst T))
    = Some ty.
Proof.
  cbn [Spec.base_transform_shape.first_bad_sk_entry]. intro H.
  destruct (assoc_lookup S1d s _) as [ty0|]; [|discriminate H].
  destruct (Spec.base_transform_shape.tsh_type _ _ _ _ _ _ _ _ _ _ _ _)
    as [so|w r] eqn:E2; [|discriminate H].
  unfold Spec.base_transform_shape.tsh_type in E2.
  cbn [term_type td_sks Spec.base_transform_shape.tsh_decls] in E2.
  destruct (assoc_lookup S2d k (inst_sks (Spec.base_transform.tf_dst T)))
    as [ty|] eqn:EL; [|discriminate E2].
  exists ty. reflexivity.
Qed.

Section Loops2.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
Context (V_eq_dec    : forall x y : V,    {x = y} + {x <> y}).
Context (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}).
Context (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}).
Context (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}).
Context (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}).
Context (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}).
Context (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}).
Context (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}).
Context (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}).
Context (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}).
Context (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}).
Context (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}).
Context (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}).
Context (java_tys : list (Ty * Cls)).
Context (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict).

Lemma gloop_lookup h T1 T2 F0 l gs g :
  ect_gens_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Cls java_tys obj_test h T1 T2 F0 l = inl gs ->
  has_key l g ->
  exists g',
    assoc_lookup (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec) g gs
      = Some g' /\
    coeval_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec h T1 T2 g
      = Spec.eval_trans.etr_ok g' /\
    Spec.base_transform_shape.first_bad_gen_entry java_tys obj_test V_eq_dec
      Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk2_eq_dec
         Att2_eq_dec) F0 [(g, t_gen g')] = None.
Proof.
  revert gs. induction l as [|[g0 e] l IH]; intros gs H [x Hin].
  - destruct Hin.
  - cbn [ect_gens_loop] in H.
    destruct (coeval_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec h T1 T2 g0)
      as [g0'|w] eqn:E; [|discriminate].
    dsto H E1. dsto H E2. cbv beta iota zeta in H.
    injection H as <-. cbn [assoc_lookup].
    destruct (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec g g0)
      as [->|ne].
    + exists g0'. split; [reflexivity|]. split; [exact E|exact E1].
    + destruct Hin as [Heq|Hin]; [injection Heq as -> _; contradiction|].
      exact (IH _ eq_refl (ex_intro _ x Hin)).
Qed.

Lemma sloop_lookup h T1 T2 A2 F0 l ss s :
  ect_sks_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Cls java_tys obj_test h T1 T2 A2 F0 l = inl ss ->
  has_key l s ->
  exists u,
    assoc_lookup (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                    Sk1_eq_dec Att2_eq_dec) s ss = Some u /\
    coeval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec h T1 T2 A2 s = Spec.eval_trans.etr_ok u /\
    Spec.base_transform_shape.first_bad_sk_entry java_tys obj_test V_eq_dec
      Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk1_eq_dec
         Att2_eq_dec)
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk2_eq_dec
         Att2_eq_dec) F0 [(s, u)] = None.
Proof.
  revert ss. induction l as [|[s0 e] l IH]; intros ss H [x Hin].
  - destruct Hin.
  - cbn [ect_sks_loop] in H.
    destruct (coeval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec h T1 T2 A2 s0)
      as [u0|w] eqn:E; [|discriminate].
    dsto H E1. dsto H E2. cbv beta iota zeta in H.
    injection H as <-. cbn [assoc_lookup].
    destruct (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                Sk1_eq_dec Att2_eq_dec s s0) as [->|ne].
    + exists u0. split; [reflexivity|]. split; [exact E|exact E1].
    + destruct Hin as [Heq|Hin]; [injection Heq as -> _; contradiction|].
      exact (IH _ eq_refl (ex_intro _ x Hin)).
Qed.

(* The image of a null inr y: J1's reprT, then h, then J2's intoY,
   retagged. *)
Lemma cts_inr_inv h T1 T2 A2 y u :
  coeval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
    Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec h T1 T2 A2 (inr y) = Spec.eval_trans.etr_ok u ->
  exists a b w,
    Spec.eval_inst.ev_reprT V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen1 Sk1 Obj
      T1 (t_sk y) = Spec.eval_inst.ev_ok a /\
    tf_apply Gen1_eq_dec Sk1_eq_dec h a = inl b /\
    Spec.eval_inst.ev_intoY V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen2 Sk2 Obj
      Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec T2 A2 b
      = Spec.eval_inst.ev_ok w /\
    u = Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2 Sk2 Obj w.
Proof.
  unfold coeval_trans_sk. intro H.
  apply Proofs.eval_functor.et_bind_ok in H as (a & Ha & H).
  apply Proofs.eval_functor.et_of_src_ok in Ha.
  destruct (tf_apply Gen1_eq_dec Sk1_eq_dec h a) as [b|m] eqn:Eb;
    [|discriminate].
  apply Proofs.eval_functor.et_bind_ok in H as (w & Hw & H).
  apply Proofs.eval_functor.et_of_dst_ok in Hw.
  injection H as <-. exists a, b, w.
  split; [exact Ha|]. split; [exact Eb|]. split; [exact Hw|reflexivity].
Qed.


Lemma ctg_inv h T1 T2 v j t g' :
  coeval_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
    Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec h T1 T2 (v, j, t)
    = Spec.eval_trans.etr_ok g' ->
  exists j',
    Spec.eval_trans.et_repr V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1
      Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec h T1 T2 j
      = Spec.eval_trans.etr_ok j' /\ g' = (v, j', t).
Proof.
  unfold coeval_trans_gen, ect_h_repr. intro H.
  apply Proofs.eval_functor.et_bind_ok in H as (j' & Hj & H).
  injection H as <-. exists j'. split; [exact Hj|reflexivity].
Qed.

Lemma cts_inl_inv h T1 T2 A2 v j t u :
  coeval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
    Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec h T1 T2 A2 (inl (v, j, t)) = Spec.eval_trans.etr_ok u ->
  exists j',
    Spec.eval_trans.et_repr V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1
      Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec h T1 T2 j
      = Spec.eval_trans.etr_ok j' /\ u = t_sk (inl (v, j', t)).
Proof.
  unfold coeval_trans_sk, ect_h_repr. intro H.
  apply Proofs.eval_functor.et_bind_ok in H as (j' & Hj & H).
  injection H as <-. exists j'. split; [exact Hj|reflexivity].
Qed.

End Loops2.

(* The nulls of coeval_Q(J) start with J's type algebra's generators,
   tagged inr. *)
Lemma coeval_tables_sks
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  TEd IMd OKd OVd NMd RTd OXd Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d
  Skd Objd o d fuel order reduction require fast XJ XQ JS
  (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) JA Q
  (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2 Att2
           Sk Obj) y ty :
  Spec.eval_coeval.coeval_tables (TE := TE) (IM := IM) (OK := OK) (OV := OV)
    (NM := NM) (RT := RT) (OX := OX)
    TEd IMd OKd OVd NMd RTd OXd Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d
    Skd Objd o d fuel order reduction require fast XJ XQ JS JT JA Q
    = Spec.eval_coeval.cv_ok out ->
  In (y, ty) (talg_sks JA) ->
  In (inr y, ty) (inst_sks (Spec.eval_coeval.cv_out_pres out)).
Proof.
  intros H Hin. unfold Spec.eval_coeval.coeval_tables in H.
  dst H EC. all: dstr H.
  all: injection H as <-; cbn [Spec.eval_coeval.cv_out_pres].
  all: unfold Spec.eval_coeval_check.coeval_checked in EC; dstr EC.
  all: injection EC as EC; unfold Spec.eval_coeval_pres.coeval_pres in EC;
    dstr EC.
  all: injection EC as <-; cbn [inst_sks]; apply in_or_app; left.
  all: unfold Spec.eval_coeval_pres.ce_talg_sks.
  all: exact (in_map (fun p => (inr (fst p), snd p)) _ (y, ty) Hin).
Qed.


Section EcfInv2.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
Context (V_eq_dec    : forall x y : V,    {x = y} + {x <> y}).
Context (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}).
Context (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}).
Context (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}).
Context (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}).
Context (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}).
Context (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}).
Context (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}).
Context (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}).
Context (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}).
Context (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}).
Context (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}).
Context (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}).
Context (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}).
Context (java_tys : list (Ty * Cls)).
Context (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict).

Lemma ecf_eval_inv dopts fuel reduction fast Q h s1 s2 o F :
  ecf_eval V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec java_tys obj_test dopts fuel reduction fast Q h s1 s2
    = ecfa_ok o F ->
  exists T1 A1 T2 A2 o1 o2 gs ss eqs1 eqs2,
    ecf_side_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      (ecfs_sat s1) (ecfs_sat_fuel s1) (Spec.base_transform.tf_src h)
      = ecfr_ok T1 A1 /\
    ecf_side_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      (ecfs_sat s2) (ecfs_sat_fuel s2) (Spec.base_transform.tf_dst h)
      = ecfr_ok T2 A2 /\
    Spec.eval_coeval.coeval_tables
      ect_unit_eq_dec ect_unit_eq_dec ect_unit_eq_dec ect_unit_eq_dec
      ect_unit_eq_dec ect_unit_eq_dec ect_unit_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk1_eq_dec Obj_eq_dec
      dopts (ecs_dec (ecfs_coeval s1)) fuel (ecs_order (ecfs_coeval s1))
      reduction (ecs_require (ecfs_coeval s1)) fast
      (Spec.sigma_check.rx_other tt) (Spec.sigma_check.rx_other tt)
      (inst_sch (Spec.base_transform.tf_src h)) T1 A1 Q
      = Spec.eval_coeval.cv_ok o1 /\
    Spec.eval_coeval.coeval_tables
      ect_unit_eq_dec ect_unit_eq_dec ect_unit_eq_dec ect_unit_eq_dec
      ect_unit_eq_dec ect_unit_eq_dec ect_unit_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk2_eq_dec Obj_eq_dec
      dopts (ecs_dec (ecfs_coeval s2)) fuel (ecs_order (ecfs_coeval s2))
      reduction (ecs_require (ecfs_coeval s2)) fast
      (Spec.sigma_check.rx_other tt) (Spec.sigma_check.rx_other tt)
      (inst_sch (Spec.base_transform.tf_dst h)) T2 A2 Q
      = Spec.eval_coeval.cv_ok o2 /\
    ect_gens_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Cls java_tys obj_test h T1 T2
      (Spec.base_transform.Build_transform (Spec.eval_coeval.cv_out_pres o1)
         (Spec.eval_coeval.cv_out_pres o2) [] [])
      (inst_gens (Spec.eval_coeval.cv_out_pres o1)) = inl gs /\
    ect_sks_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Cls java_tys obj_test h T1 T2 A2
      (Spec.base_transform.Build_transform (Spec.eval_coeval.cv_out_pres o1)
         (Spec.eval_coeval.cv_out_pres o2) [] [])
      (inst_sks (Spec.eval_coeval.cv_out_pres o1)) = inl ss /\
    coeval_inst_eqs (Fk2 := Fk2) V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk1_eq_dec Obj_eq_dec
      (Spec.rel_query.q_src Q) (Spec.eval_coeval.cv_out_pres o1)
      (Spec.eval_coeval.cv_out_tables o1) (Spec.eval_coeval.cv_out_simp o1)
      = Spec.eval_inst.ev_ok eqs1 /\
    coeval_inst_eqs (Fk2 := Fk2) V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk2_eq_dec Obj_eq_dec
      (Spec.rel_query.q_src Q) (Spec.eval_coeval.cv_out_pres o2)
      (Spec.eval_coeval.cv_out_tables o2) (Spec.eval_coeval.cv_out_simp o2)
      = Spec.eval_inst.ev_ok eqs2 /\
    o = mk_coeval_trans_out o1 o2 gs ss /\
    F = ecf_tf o eqs1 eqs2.
Proof.
  intro H. unfold ecf_eval in H.
  destruct (ecf_side_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      (ecfs_sat s1) (ecfs_sat_fuel s1) (Spec.base_transform.tf_src h))
    as [T1 A1|w] eqn:ES1; [|discriminate].
  destruct (ecf_side_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      (ecfs_sat s2) (ecfs_sat_fuel s2) (Spec.base_transform.tf_dst h))
    as [T2 A2|w] eqn:ES2; [|discriminate].
  dst H EC.
  unfold coeval_trans_checked in EC.
  dstr EC.
  all: try (exfalso; eapply gloop_inr; [eassumption | exact EC]).
  all: try (exfalso; eapply sloop_inr; [eassumption | exact EC]).
  all: (inversion EC; subst; clear EC).
  all: cbn [ecto_src ecto_dst] in H.
  all: dstr H.
  all: injection H as <- <-.
  all: do 10 eexists.
  all: repeat split; first [eassumption | reflexivity].
Qed.

End EcfInv2.


Lemma ce_up_sym {V Ty Sym Fk1 Att1 En2 Att2 Sk Obj : Type} f
  (args : list (talg_term V Ty Sym Sk Att2 Obj)) :
  Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2 Sk Obj (t_sym f args)
  = t_sym f (map (Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2 Sk Obj)
               args).
Proof.
  unfold Spec.eval_coeval_pres.ce_up. simpl. f_equal.
Qed.

Section ReprComp.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}.

(* The composite law for one row id (eval_functor.v et_cell_comp on
   the row cell). Here En1 Fk1 Att1 is the transforms' schema. *)
Lemma et_repr_comp En1d Fk1d G1d S1d G2d S2d G3d P2d d2 fuel2
  (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
  (g : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Gen3 Sk3 Obj)
  (c : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen3 Sk3 Obj)
  T1 T2 T3 x xh xg xc :
  Spec.base_transform_id_comp.tf_comp G1d S1d G2d S2d P2d h g = inl c ->
  saturate_inst En1d Fk1d G2d d2 fuel2 (Spec.base_transform.tf_src g)
    = run_ok T2 ->
  ecf_respects_rows Fk1d G2d S2d G3d T2 T3 g ->
  Spec.eval_trans.et_repr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen1 Sk1 Gen2 Sk2 Obj Fk1d G1d G2d h T1 T2 x = Spec.eval_trans.etr_ok xh ->
  Spec.eval_trans.et_repr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen2 Sk2 Gen3 Sk3 Obj Fk1d G2d G3d g T2 T3 xh = Spec.eval_trans.etr_ok xg ->
  Spec.eval_trans.et_repr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen1 Sk1 Gen3 Sk3 Obj Fk1d G1d G3d c T1 T3 x = Spec.eval_trans.etr_ok xc ->
  xg = xc.
Proof.
  intros Hc HS2 Hresp Hh Hg Hcc.
  pose proof (Proofs.eval_functor.et_cell_comp (En2 := En2) (Fk2 := Fk2)
    (Att2 := Att2) En1d Fk1d G1d S1d G2d S2d G3d P2d d2 fuel2 h g c T1 T2 T3
    (inl x) (inl xh) (inl xg) (inl xc) Hc HS2 Hresp) as E.
  assert (X : @inl nat (term V Ty Sym Fk1 Att1 Gen3 Sk3 Obj) xg = inl xc).
  { apply E.
    - cbn [Spec.eval_trans.et_cell]. rewrite Hh. reflexivity.
    - cbn [Spec.eval_trans.et_cell]. rewrite Hg. reflexivity.
    - cbn [Spec.eval_trans.et_cell]. rewrite Hcc. reflexivity. }
  injection X as X. exact X.
Qed.

End ReprComp.


(* g read on values, for co-eval: the value of b in J2, sent through
   coeval_Q(g)'s null images, is the value of g(b) in J3. *)
Lemma ce_sk_img_comp
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Gen3 Sk3 Obj : Type}
  (Vd : forall x y : V, {x = y} + {x <> y})
  (En2d : forall x y : En2, {x = y} + {x <> y})
  (Fk2d : forall x y : Fk2, {x = y} + {x <> y})
  (Att2d : forall x y : Att2, {x = y} + {x <> y})
  (G2d : forall x y : Gen2, {x = y} + {x <> y})
  (S2d : forall x y : Sk2, {x = y} + {x <> y})
  (G3d : forall x y : Gen3, {x = y} + {x <> y})
  (S3d : forall x y : Sk3, {x = y} + {x <> y}) d2 fuel2
  (g : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Gen3 Sk3 Obj)
  T2 T3 A2 A3
  (Fg : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
          (Spec.eval_coeval_pres.ce_gen V En2)
          (Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2)
          (Spec.eval_coeval_pres.ce_gen V En2)
          (Spec.eval_coeval_pres.ce_sk V En2 Sk3 Att2) Obj) :
  saturate_inst En2d Fk2d G2d d2 fuel2 (Spec.base_transform.tf_src g)
    = run_ok T2 ->
  ecf_respects_rows Fk2d G2d S2d G3d T2 T3 g ->
  (forall y ty, In (y, ty) (talg_sks A2) ->
    exists a b v,
      Spec.eval_inst.ev_reprT V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen2 Sk2 Obj
        T2 (t_sk y) = Spec.eval_inst.ev_ok a /\
      tf_apply G2d S2d g a = inl b /\
      Spec.eval_inst.ev_intoY V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen3 Sk3 Obj
        Fk2d Att2d G3d S3d T3 A3 b = Spec.eval_inst.ev_ok v /\
      tf_sk_img (Spec.eval_coeval_pres.ce_sk_eq_dec Vd En2d S2d Att2d) Fg
        (inr y)
        = Some (Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2 Sk3 Obj
                  v)) ->
  forall b v b' v',
  Spec.eval_inst.ev_intoY V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen2 Sk2 Obj
    Fk2d Att2d G2d S2d T2 A2 b = Spec.eval_inst.ev_ok v ->
  tf_apply G2d S2d g b = inl b' ->
  Spec.eval_inst.ev_intoY V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen3 Sk3 Obj
    Fk2d Att2d G3d S3d T3 A3 b' = Spec.eval_inst.ev_ok v' ->
  tf_apply (Spec.eval_coeval_pres.ce_gen_eq_dec Vd En2d)
    (Spec.eval_coeval_pres.ce_sk_eq_dec Vd En2d S2d Att2d) Fg
    (Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2 Sk2 Obj v)
  = inl (Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2 Sk3 Obj v').
Proof.
  intros HS2 Hresp Hlk b.
  induction b as [x|f args HF|a arg IH|k arg IH|gg|s|o ty]
    using Proofs.tf_apply_id_comp.tm_ind; intros v b' v' H1 H2 H3.
  - cbn in H1, H2. injection H1 as <-. injection H2 as <-.
    cbn in H3. injection H3 as <-. reflexivity.
  - rewrite Proofs.eval_functor.eiy_sym in H1.
    apply Proofs.eval_functor.ev_bind_ok in H1 as (vs & H1 & E1).
    injection E1 as <-.
    apply Proofs.base_transform_id_comp.tfa_sym_inv in H2 as (bs & H2 & ->).
    rewrite Proofs.eval_functor.eiy_sym in H3.
    apply Proofs.eval_functor.ev_bind_ok in H3 as (vs' & H3 & E3).
    injection E3 as <-.
    rewrite !ce_up_sym. apply Proofs.base_transform_id_comp.tfa_sym_cong.
    revert vs bs vs' H1 H2 H3.
    induction HF as [|x xs Px HF IHl]; intros vs bs vs' H1 H2 H3.
    + cbn in H1. injection H1 as <-.
      apply Proofs.base_transform_id_comp.tfa_list_nil_inv in H2. subst bs.
      cbn in H3. injection H3 as <-. reflexivity.
    + cbn [Proofs.eval_functor.eiy_list] in H1.
      apply Proofs.eval_functor.ev_bind_ok in H1 as (u & U1 & H1).
      cbv beta in H1.
      apply Proofs.eval_functor.ev_bind_ok in H1 as (us & Us & E).
      injection E as <-.
      apply Proofs.base_transform_id_comp.tfa_list_cons_inv in H2
        as (y & ys & -> & Y2 & Ys2).
      cbn [Proofs.eval_functor.eiy_list] in H3.
      apply Proofs.eval_functor.ev_bind_ok in H3 as (u' & U3 & H3).
      cbv beta in H3.
      apply Proofs.eval_functor.ev_bind_ok in H3 as (us' & Us' & E).
      injection E as <-.
      cbn [map]. apply Proofs.base_transform_id_comp.tfa_list_cons_cong.
      * exact (Px _ _ _ U1 Y2 U3).
      * exact (IHl _ _ _ Us Ys2 Us').
  - cbn [Spec.eval_inst.ev_intoY] in H1.
    apply Proofs.eval_functor.ev_bind_ok in H1 as (x & N2 & H1).
    apply Proofs.eval_functor.ev_of_option_ok in N2.
    apply Proofs.eval_functor.ev_of_option_ok in H1.
    apply (proj1 (Proofs.base_talg.talg_att_value_spec_proof
                    _ _ _ _ _ _ _ _ _ _ _ _)) in H1 as (-> & ty & Hin).
    apply Proofs.base_transform_id_comp.tfa_att_inv in H2 as (arg' & G2 & ->).
    cbn [Spec.eval_inst.ev_intoY] in H3.
    apply Proofs.eval_functor.ev_bind_ok in H3 as (x3 & N3 & H3).
    apply Proofs.eval_functor.ev_of_option_ok in N3.
    apply Proofs.eval_functor.ev_of_option_ok in H3.
    destruct (Hlk _ _ Hin) as (a1 & b1 & v1 & Ra & Ta & Ia & L).
    cbn [Spec.eval_inst.ev_reprT] in Ra. unfold Spec.eval_inst.ev_repr in Ra.
    apply Proofs.eval_functor.ev_bind_ok in Ra as (r & R & Ra).
    apply Proofs.eval_functor.ev_of_option_ok in R.
    cbv beta in Ra. injection Ra as <-.
    apply Proofs.base_transform_id_comp.tfa_att_inv in Ta as (r' & Tr & ->).
    cbn [Spec.eval_inst.ev_intoY] in Ia.
    apply Proofs.eval_functor.ev_bind_ok in Ia as (x3' & N3' & Ia).
    apply Proofs.eval_functor.ev_of_option_ok in N3'.
    apply Proofs.eval_functor.ev_of_option_ok in Ia.
    pose proof (Proofs.eval_functor.sat_inst_repr_nf
                  _ _ _ _ _ _ _ _ _ HS2 R) as NR.
    pose proof (Hresp _ _ _ _ _ N2 NR G2 Tr) as E.
    rewrite N3, N3' in E. injection E as <-.
    rewrite Ia in H3. injection H3 as <-.
    exact (Proofs.base_transform_id_comp.tfa_sk_of _ _ _ _ _ L).
  - cbn [Spec.eval_inst.ev_intoY] in H1. discriminate H1.
  - cbn [Spec.eval_inst.ev_intoY] in H1. discriminate H1.
  - cbn [Spec.eval_inst.ev_intoY] in H1.
    apply Proofs.eval_functor.ev_of_option_ok in H1.
    unfold talg_sk_value in H1.
    destruct (talg_gen_mem _ _ _ _) eqn:M; [|discriminate].
    injection H1 as <-.
    apply Proofs.base_talg.talg_gen_mem_iff in M as (ty & Hin).
    destruct (Hlk _ _ Hin) as (a1 & b1 & v1 & Ra & Ta & Ia & L).
    cbn [Spec.eval_inst.ev_reprT] in Ra. injection Ra as <-.
    rewrite H2 in Ta. injection Ta as <-.
    rewrite H3 in Ia. injection Ia as <-.
    exact (Proofs.base_transform_id_comp.tfa_sk_of _ _ _ _ _ L).
  - cbn in H1, H2. injection H1 as <-. injection H2 as <-.
    cbn in H3. injection H3 as <-. reflexivity.
Qed.

Print Assumptions eval_coeval_functor_id_proof.

(* ------------------------------------------------------------------ *)
(* Composite law.                                                      *)
(* ------------------------------------------------------------------ *)

Ltac lk L H1 H2 X := pose proof H1 as X; eapply L in X; [|exact H2].

Theorem eval_coeval_functor_comp_proof : eval_coeval_functor_comp.
Proof.
  unfold eval_coeval_functor_comp.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec P2_eq_dec PC2_eq_dec
    java_tys obj_test dopts fuel reduction fast Q h g c s1 s2 s3 T2 T3
    oh og oc Fh Fg Fc Hc HT2 HT3 Hresp Hh Hg Hcc.
  pose proof (Proofs.base_transform_id_comp.tf_comp_needs_match_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc) as Hm.
  pose proof (Proofs.base_transform_id_comp.tf_comp_images_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc)
    as (Hsrc & Hdst & _ & _).
  apply ecf_eval_inv in Hh as (T1 & A1 & T2h & A2 & o1h & o2h & gsh & ssh &
    eq1h & eq2h & ES1h & ES2h & CT1h & CT2h & GLh & SLh & EQ1h & EQ2h & -> & ->).
  apply ecf_eval_inv in Hg as (T2g & A2g & T3g & A3 & o1g & o2g & gsg & ssg &
    eq1g & eq2g & ES1g & ES2g & CT1g & CT2g & GLg & SLg & EQ1g & EQ2g & -> & ->).
  apply ecf_eval_inv in Hcc as (T1c & A1c & T3c & A3c & o1c & o2c & gsc & ssc &
    eq1c & eq2c & ES1c & ES2c & CT1c & CT2c & GLc & SLc & EQ1c & EQ2c & -> & ->).
  (* the shared sides *)
  pose proof (ecf_side_of_sat _ _ _ _ _ _ _ _ _ _ _ _ _ _ ES1g) as S.
  rewrite HT2 in S. injection S as S. subst T2g.
  pose proof (ecf_side_of_sat _ _ _ _ _ _ _ _ _ _ _ _ _ _ ES2g) as S.
  rewrite HT3 in S. injection S as S. subst T3g.
  rewrite Hm in ES2h, CT2h. rewrite ES1g in ES2h.
  injection ES2h as E1 E2. subst T2h A2g.
  rewrite CT1g in CT2h. injection CT2h as E. subst o2h.
  rewrite EQ1g in EQ2h. injection EQ2h as E. subst eq2h.
  rewrite Hsrc in ES1c, CT1c. rewrite ES1h in ES1c.
  injection ES1c as E1 E2. subst T1c A1c.
  rewrite CT1h in CT1c. injection CT1c as E. subst o1c.
  rewrite EQ1h in EQ1c. injection EQ1c as E. subst eq1c.
  rewrite Hdst in ES2c, CT2c. rewrite ES2g in ES2c.
  injection ES2c as E1 E2. subst T3c A3c.
  rewrite CT2g in CT2c. injection CT2c as E. subst o2c.
  rewrite EQ2g in EQ2c. injection EQ2c as E. subst eq2c.
  apply Proofs.eval_functor.comp_from_images; [reflexivity|reflexivity|reflexivity| |].
  - (* generators *)
    intros gg Hgg.
    unfold ecf_tf, coeval_trans_tf in Hgg.
    cbn [Spec.base_transform.tf_src inst_gens ecto_src] in Hgg.
    destruct gg as [[v j] t].
    lk @gloop_lookup GLh Hgg X. destruct X as (gh & Lh & Gh & FBh).
    lk @gloop_lookup GLc Hgg X. destruct X as (gc & Lc & Gc & _).
    apply ctg_inv in Gh as (jh & Rh & ->).
    apply ctg_inv in Gc as (jc & Rc & ->).
    eapply Proofs.eval_functor.fbg_none in FBh; [|left; reflexivity].
    destruct FBh as [en Een].
    cbn [Spec.base_transform.tf_dst] in Een.
    assert (Hk : has_key (inst_gens (Spec.eval_coeval.cv_out_pres o1g))
                   (v, jh, t))
      by (exists en; exact (Proofs.eval_functor.assoc_some_in _ _ _ _ Een)).
    lk @gloop_lookup GLg Hk X. destruct X as (gg & Lg & Gg & _).
    apply ctg_inv in Gg as (jg & Rg & ->).
    pose proof (et_repr_comp _ _ _ _ _ _ _ _ _ _ h g c _ _ _ _ _ _ _
                  Hc HT2 Hresp Rh Rg Rc) as Ej.
    subst jc.
    exists (t_gen (v, jh, t)), (t_gen (v, jg, t)).
    unfold ecf_tf, coeval_trans_tf, tf_gen_img.
    cbn [Spec.base_transform.tf_gens ecto_gens].
    split; [|split].
    + rewrite Proofs.eval_functor.assoc_map_snd, Lh. reflexivity.
    + apply Proofs.base_transform_id_comp.tfa_gen_of. unfold tf_gen_img.
      cbn [Spec.base_transform.tf_gens ecto_gens].
      rewrite Proofs.eval_functor.assoc_map_snd, Lg. reflexivity.
    + rewrite Proofs.eval_functor.assoc_map_snd, Lc. reflexivity.
  - (* labelled nulls *)
    intros s Hs.
    unfold ecf_tf, coeval_trans_tf in Hs.
    cbn [Spec.base_transform.tf_src inst_sks ecto_src] in Hs.
    lk @sloop_lookup SLh Hs X. destruct X as (uh & Lh & Kh & FBh).
    lk @sloop_lookup SLc Hs X. destruct X as (uc & Lc & Kc & _).
    destruct s as [[[v j] t]|y].
    + apply cts_inl_inv in Kh as (jh & Rh & ->).
      apply cts_inl_inv in Kc as (jc & Rc & ->).
      apply fbs_none in FBh as [ty Ety].
      cbn [Spec.base_transform.tf_dst] in Ety.
      assert (Hk : has_key (inst_sks (Spec.eval_coeval.cv_out_pres o1g))
                     (inl (v, jh, t)))
        by (exists ty; exact (Proofs.eval_functor.assoc_some_in _ _ _ _ Ety)).
      lk @sloop_lookup SLg Hk X. destruct X as (ug & Lg & Kg & _).
      apply cts_inl_inv in Kg as (jg & Rg & ->).
      pose proof (et_repr_comp _ _ _ _ _ _ _ _ _ _ h g c _ _ _ _ _ _ _
                    Hc HT2 Hresp Rh Rg Rc) as Ej.
      subst jc.
      exists (t_sk (inl (v, jh, t))), (t_sk (inl (v, jg, t))).
      unfold ecf_tf, coeval_trans_tf, tf_sk_img.
      cbn [Spec.base_transform.tf_sks ecto_sks].
      split; [exact Lh|split; [|exact Lc]].
      apply Proofs.base_transform_id_comp.tfa_sk_of. unfold tf_sk_img.
      cbn [Spec.base_transform.tf_sks ecto_sks]. exact Lg.
    + apply cts_inr_inv in Kh as (a & b & w & Ra & Ab & Iw & ->).
      apply cts_inr_inv in Kc as (a' & bc & wc & Ra' & Ac & Iwc & ->).
      rewrite Ra in Ra'. injection Ra' as <-.
      destruct (Proofs.tf_apply_id_comp.tf_apply_comp_proof
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ac)
        as (b' & Ab' & Agb).
      rewrite Ab in Ab'. injection Ab' as <-.
      exists (Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2 Sk2 Obj w),
             (Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2 Sk3 Obj wc).
      split; [|split].
      * unfold ecf_tf, coeval_trans_tf, tf_sk_img.
        cbn [Spec.base_transform.tf_sks ecto_sks]. exact Lh.
      * refine (ce_sk_img_comp _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _ HT2 Hresp _
                  b w bc wc Iw Agb Iwc).
        intros y0 ty0 Hin.
        lk @coeval_tables_sks CT1g Hin Y.
        assert (Hk : has_key (inst_sks (Spec.eval_coeval.cv_out_pres o1g))
                       (inr y0)) by (exists ty0; exact Y).
        lk @sloop_lookup SLg Hk X. destruct X as (u & Lu & Ku & _).
        apply cts_inr_inv in Ku as (a0 & b0 & v0 & R0 & T0 & I0 & ->).
        exists a0, b0, v0.
        split; [exact R0|]. split; [exact T0|]. split; [exact I0|].
        unfold ecf_tf, coeval_trans_tf, tf_sk_img.
        cbn [Spec.base_transform.tf_sks ecto_sks]. exact Lu.
      * unfold ecf_tf, coeval_trans_tf, tf_sk_img.
        cbn [Spec.base_transform.tf_sks ecto_sks]. exact Lc.
Qed.

Print Assumptions eval_coeval_functor_comp_proof.
