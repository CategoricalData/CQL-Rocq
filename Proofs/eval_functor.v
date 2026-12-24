(* Proofs/eval_functor.v: proofs of Spec/eval_functor.v.
   eval_functor_id_proof: eval_functor_id and
   eval_functor_comp_proof: eval_functor_comp, both closed under the
   global context. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_transform Spec.base_transform_shape Spec.base_transform_id_comp
  Spec.rel_query Spec.eval_inst Spec.eval_trans Spec.tf_apply_id_comp
  Spec.eval_functor.
From CqlCoq Require Proofs.base_saturate Proofs.base_saturate_roundtrip
  Proofs.tf_apply_id_comp Proofs.base_transform_id_comp Proofs.base_talg.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* A side that answers efr_ok has saturated its instance to exactly T:
   this is the saturation equation sat_roundtrip (Proofs/base_saturate_roundtrip.v)
   needs, for either decider. *)
Lemma ef_side_of_sat
  {V Ty En Sym Fk Att Gen Sk Obj : Type}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec
  (s : ef_side V Ty En Sym Fk Att Gen Sk Obj) I T A q :
  ef_side_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec s I = efr_ok T A q ->
  saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec (efd_sat s) (efd_sat_fuel s) I
    = run_ok T.
Proof.
  unfold ef_side_of.
  destruct (saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec (efd_sat s)
              (efd_sat_fuel s) I) as [T0|w]; [|discriminate].
  destruct (talg_of _ _ _ _ _ _ _ _ _ _ _ T0) as [A0|w]; [|discriminate].
  destruct (efd_q s (efd_q_fuel s) _) as [q0|w]; [|discriminate].
  intro H. injection H as <- _ _. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Generic helpers.                                                    *)
(* ------------------------------------------------------------------ *)

(* A row's representative lands back in that row. *)
Lemma sat_inst_repr_nf {V Ty En Sym Fk Att Gen Sk Obj : Type}
  En_eq_dec Fk_eq_dec Gen_eq_dec d fuel
  (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) T x a :
  saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel I = run_ok T ->
  sat_repr T x = Some a ->
  talg_nf Fk_eq_dec Gen_eq_dec T a = Some x.
Proof.
  unfold saturate_inst, sat_repr. intros HS HR.
  destruct (key_lookup Nat.eq_dec x (sat_rows T)) as [[e t]|] eqn:E;
    [|discriminate].
  injection HR as <-.
  apply Proofs.base_saturate.key_lookup_in in E.
  exact (Proofs.base_saturate_roundtrip.sat_roundtrip _ _ _ _ _ _ _ _ HS _ _ _ E).
Qed.

Lemma tf_same_refl {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
  G1d S1d (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) :
  tf_same G1d S1d T T.
Proof.
  unfold tf_same. repeat split; intros; reflexivity.
Qed.

Section EtMap.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}.
Local Abbreviation run X :=
  (eval_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj X).

Lemma et_map_ok_map {A B : Type} (f : A -> run B) (k : A -> B) l l' :
  (forall a b, In a l -> f a = etr_ok b -> b = k a) ->
  et_map f l = etr_ok l' -> l' = map k l.
Proof.
  revert l'; induction l as [|a l IH]; intros l' Hf H; simpl in H.
  - injection H as <-. reflexivity.
  - destruct (f a) as [b|w] eqn:Ea; [|discriminate].
    destruct (et_map f l) as [bs|w] eqn:El; [|discriminate].
    injection H as <-. simpl.
    rewrite (Hf a b (or_introl eq_refl) Ea).
    rewrite (IH bs (fun a' b' Hi => Hf a' b' (or_intror Hi)) eq_refl).
    reflexivity.
Qed.

Lemma et_map_in {A B : Type} (f : A -> run B) l l' b :
  et_map f l = etr_ok l' -> In b l' -> exists a, In a l /\ f a = etr_ok b.
Proof.
  revert l'; induction l as [|a l IH]; intros l' H Hb; simpl in H.
  - injection H as <-. destruct Hb.
  - destruct (f a) as [b'|w] eqn:Ea; [|discriminate].
    destruct (et_map f l) as [bs|w] eqn:El; [|discriminate].
    injection H as <-. destruct Hb as [<-|Hb].
    + exists a. split; [left; reflexivity|exact Ea].
    + destruct (IH bs eq_refl Hb) as (a' & Ha' & Ea').
      exists a'. split; [right; exact Ha'|exact Ea'].
Qed.

End EtMap.

Lemma et_trans0_apply
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  Gen1_eq_dec Sk1_eq_dec
  (h : transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj) a b :
  et_trans0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    Gen1_eq_dec h a = etr_ok b ->
  tf_apply Gen1_eq_dec Sk1_eq_dec h a = inl b.
Proof.
  revert b; induction a as [v|f args|aa arg IH|k arg IH|g|s|o ty];
    intros b H; simpl in H; try discriminate H.
  - destruct (et_trans0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2
                Obj Gen1_eq_dec h arg) as [a'|w] eqn:E;
      simpl in H; [|discriminate].
    injection H as <-.
    rewrite Proofs.base_transform_id_comp.tfa_eq_fk, (IH a' eq_refl). reflexivity.
  - destruct (tf_gen_img Gen1_eq_dec h g) as [u|] eqn:E; [|discriminate].
    injection H as <-. apply Proofs.base_transform_id_comp.tfa_gen_of. exact E.
Qed.

Ltac go H :=
  repeat (first
    [ discriminate H
    | progress cbn [et_bind et_of_src et_of_dst ev_bind ev_of_option ev_repr
                    fst snd] in H
    | progress unfold et_bind, et_of_src, et_of_dst, ev_bind, ev_of_option in H
    | match type of H with
      | context [match ?x with _ => _ end] =>
          lazymatch x with
          | context [match _ with _ => _ end] => fail
          | _ => let E := fresh "E" in destruct x eqn:E
          end
      end ]).

(* ------------------------------------------------------------------ *)
(* Inverting eval_trans_checked and eval_trans.                        *)
(* ------------------------------------------------------------------ *)

Section Inv.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.
Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
Variable Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> obj_verdict.

Lemma etc_inv Q h T1 A1 q1 T2 A2 q2 o :
  eval_trans_checked V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec Cls java_tys obj_test Q h T1 A1 q1 T2 A2 q2
  = eta_ok o ->
  eval_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Q h T1 A1 q1 T2 A2 q2 = etr_ok o /\
  first_bad_gen_entry java_tys obj_test
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    (et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec)
    (et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec)
    (talg_gen_eq_dec Att1_eq_dec Sk2_eq_dec)
    (eval_trans_tf V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
       Q o [])
    (tf_gens (eval_trans_tf V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
                Gen2 Sk2 Obj Q o []))
  = None.
Proof.
  unfold eval_trans_checked. intro H.
  destruct (eval_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Q h T1 A1 q1 T2 A2 q2) as [o'|w] eqn:E; [|discriminate].
  go H; injection H as <-; (split; [reflexivity|assumption]).
Qed.

Lemma et_inv Q h T1 A1 q1 T2 A2 q2 o :
  eval_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Q h T1 A1 q1 T2 A2 q2 = etr_ok o ->
  eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Q T1 A1 q1 = ev_ok (eto_src o) /\
  eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Q T2 A2 q2 = ev_ok (eto_dst o) /\
  et_map (eval_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2
            Sk2 Obj Fk1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec h T1 T2)
    (concat (map (fun p => snd (snd p)) (evo_ens (eto_src o))))
  = etr_ok (eto_gens o) /\
  et_map (eval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2
            Sk2 Obj Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec
            Gen2_eq_dec Sk2_eq_dec h T1 T2 A2)
    (talg_sks (evo_talg (eto_src o)))
  = etr_ok (eto_sks o).
Proof.
  unfold eval_trans. intro H. go H; injection H as <-; cbn;
  repeat split; assumption.
Qed.

End Inv.

(* ------------------------------------------------------------------ *)
(* The identity side: every cell, row and null is sent to itself.      *)
(* ------------------------------------------------------------------ *)

Lemma et_cell_id {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  En1_eq_dec Fk1_eq_dec Gen_eq_dec Sk_eq_dec d fuel
  (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) T c c' :
  saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec d fuel I = run_ok T ->
  et_cell V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Gen Sk Obj
    Fk1_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec (tf_id I) T T c = etr_ok c' ->
  c' = c.
Proof.
  intros HS H. destruct c as [x|t]; unfold et_cell, et_repr in H.
  - destruct (sat_repr T x) as [a|] eqn:R; [|discriminate].
    destruct (et_trans0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Gen Sk Obj
                Gen_eq_dec (tf_id I) a) as [b|w] eqn:E;
      cbn [et_bind] in H; [|discriminate].
    destruct (talg_nf Fk1_eq_dec Gen_eq_dec T b) as [x'|] eqn:N;
      cbn [et_bind] in H; [|discriminate].
    injection H as <-.
    apply (et_trans0_apply _ Sk_eq_dec) in E.
    apply Proofs.tf_apply_id_comp.tf_apply_id_proof in E. subst b.
    rewrite (sat_inst_repr_nf _ _ _ _ _ I T x a HS R) in N.
    injection N as <-. reflexivity.
  - destruct (tf_apply Gen_eq_dec Sk_eq_dec (tf_id I) t) as [u|m] eqn:E;
      [|discriminate].
    injection H as <-.
    apply Proofs.tf_apply_id_comp.tf_apply_id_proof in E. subst. reflexivity.
Qed.

Lemma eval_trans_gen_id {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  En1_eq_dec Fk1_eq_dec Gen_eq_dec Sk_eq_dec d fuel
  (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) T r p :
  saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec d fuel I = run_ok T ->
  eval_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Gen Sk Obj
    Fk1_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec (tf_id I) T T r = etr_ok p ->
  p = (r, r).
Proof.
  intros HS H. unfold eval_trans_gen in H.
  destruct (et_map _ (rev (er_cells r))) as [cs|w] eqn:E;
    cbn [et_bind] in H; [|discriminate].
  injection H as <-.
  assert (Hc : cs = map (fun q => q) (rev (er_cells r))).
  { eapply et_map_ok_map; [|exact E].
    intros [v c] b _ Hb. cbn [fst snd] in Hb.
    destruct (et_cell V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Gen Sk Obj
                Fk1_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec (tf_id I) T T c)
      as [c'|w] eqn:Ec; cbn [et_bind] in Hb; [|discriminate].
    injection Hb as <-.
    rewrite (et_cell_id _ _ _ _ _ _ I T c c' HS Ec). reflexivity. }
  rewrite Hc, map_id, rev_involutive. destruct r; reflexivity.
Qed.

Lemma eval_trans_sk_id {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec d fuel
  (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) T
  (A : talg V Ty Sym Sk Att1 Obj) p b :
  saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec d fuel I = run_ok T ->
  eval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Gen Sk Obj
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec
    (tf_id I) T T A p = etr_ok b ->
  b = (fst p, t_sk (fst p)).
Proof.
  intros HS H. destruct p as [y ty]. unfold eval_trans_sk in H.
  cbn [fst snd] in H |- *.
  destruct y as [s|[x a]].
  - cbn [ev_reprT et_of_src et_bind] in H.
    destruct (tf_apply Gen_eq_dec Sk_eq_dec (tf_id I) (t_sk s)) as [u|m] eqn:E;
      [|discriminate].
    apply Proofs.tf_apply_id_comp.tf_apply_id_proof in E. subst u.
    cbn [ev_intoY ev_of_option et_of_dst] in H.
    destruct (talg_sk_value Att1_eq_dec Sk_eq_dec A s) as [v|] eqn:SV;
      cbn [et_of_dst et_bind] in H; [|discriminate].
    injection H as <-. unfold talg_sk_value in SV.
    destruct (talg_gen_mem _ _ _ _); [|discriminate].
    injection SV as <-. reflexivity.
  - cbn [ev_reprT] in H.
    unfold ev_repr, ev_bind, ev_of_option, et_of_src, et_bind in H.
    destruct (sat_repr T x) as [r|] eqn:R; cbv beta iota in H; [|discriminate].
    destruct (tf_apply Gen_eq_dec Sk_eq_dec (tf_id I) (t_att a r)) as [u|m] eqn:E;
      [|discriminate].
    apply Proofs.tf_apply_id_comp.tf_apply_id_proof in E. subst u.
    cbn [ev_intoY] in H. unfold ev_bind, ev_of_option, et_of_dst, et_bind in H.
    rewrite (sat_inst_repr_nf _ _ _ _ _ I T x r HS R) in H.
    destruct (talg_att_value Att1_eq_dec Sk_eq_dec A x a) as [v|] eqn:AV;
      cbv beta iota in H; [|discriminate].
    injection H as <-. unfold talg_att_value in AV.
    destruct (talg_gen_mem _ _ _ _); [|discriminate].
    injection AV as <-. reflexivity.
Qed.

Lemma gens_shape {R E X C : Type} (tg : R -> C) (ens : list (E * (X * list R))) :
  map (fun p => (fst p, tg (snd p)))
    (map (fun r => (r, r)) (concat (map (fun p => snd (snd p)) ens)))
  = map (fun p => (fst p, tg (fst p)))
      (concat (map (fun p => map (fun r => (r, fst p)) (snd (snd p))) ens)).
Proof.
  induction ens as [|[e [xs rs]] ens IH]; simpl; [reflexivity|].
  rewrite !map_app, IH, !map_map. reflexivity.
Qed.

Ltac dest H E :=
  match type of H with
  | context [match ?x with _ => _ end] =>
      lazymatch x with
      | context [match _ with _ => _ end] => fail
      | _ => destruct x eqn:E
      end
  end; try discriminate H.

(* ------------------------------------------------------------------ *)
(* Identity law.                                                       *)
(* ------------------------------------------------------------------ *)

Theorem eval_functor_id_proof : eval_functor_id.
Proof.
  unfold eval_functor_id.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test Q I s o F H.
  unfold ef_eval in H.
  change (tf_src (tf_id I)) with I in H.
  change (tf_dst (tf_id I)) with I in H.
  destruct (ef_side_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec s I)
    as [T A q|w] eqn:ES; [|discriminate].
  pose proof (ef_side_of_sat _ _ _ _ _ _ _ _ _ s I T A q ES) as HS.
  dest H EC. rename o0 into o'.
  apply etc_inv in EC. destruct EC as [ET _].
  apply et_inv in ET. destruct ET as (Hs & Hd & Hg & Hk).
  dest H E1. dest H E2. injection H as <- <-.
  rewrite Hs in Hd. injection Hd as Hsd.
  rewrite <- Hsd, E1 in E2. injection E2 as <-.
  assert (HG : eto_gens o' = map (fun r => (r, r))
                 (concat (map (fun p => snd (snd p)) (evo_ens (eto_src o'))))).
  { eapply et_map_ok_map; [|exact Hg]. intros r p _ Hp.
    exact (eval_trans_gen_id _ _ _ _ _ _ I T r p HS Hp). }
  assert (HK : eto_sks o' = map (fun p => (fst p, t_sk (fst p)))
                              (talg_sks (evo_talg (eto_src o')))).
  { eapply et_map_ok_map; [|exact Hk]. intros p b _ Hb.
    exact (eval_trans_sk_id _ _ _ _ _ _ _ I T _ p b HS Hb). }
  unfold ef_tf, eval_trans_tf. cbn [tf_src tf_dst tf_gens tf_sks].
  rewrite <- Hsd.
  match goal with
  | |- tf_same _ _ ?F (tf_id ?P) =>
      enough (EF : F = tf_id P) by (rewrite EF; apply tf_same_refl)
  end.
  unfold tf_id. f_equal.
  - rewrite HG. unfold eval_inst_pres, eval_inst_gens. cbn [inst_gens].
    apply gens_shape.
  - rewrite HK. unfold eval_inst_pres. cbn [inst_sks]. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Composite law: generic helpers.                                     *)
(* ------------------------------------------------------------------ *)

Section Binds.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}.
Local Abbreviation run X :=
  (eval_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj X).

Lemma et_bind_ok {A B : Type} (r : run A) (f : A -> run B) b :
  et_bind r f = etr_ok b -> exists a, r = etr_ok a /\ f a = etr_ok b.
Proof.
  destruct r as [a|w]; cbn; intro H; [|discriminate].
  exists a. split; [reflexivity|exact H].
Qed.

Lemma et_of_src_ok {A : Type}
  (r : eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj A) a :
  (et_of_src r : run A) = etr_ok a -> r = ev_ok a.
Proof.
  destruct r as [a'|w]; cbn; intro H; [|discriminate].
  injection H as <-. reflexivity.
Qed.

Lemma et_of_dst_ok {A : Type}
  (r : eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj A) a :
  (et_of_dst r : run A) = etr_ok a -> r = ev_ok a.
Proof.
  destruct r as [a'|w]; cbn; intro H; [|discriminate].
  injection H as <-. reflexivity.
Qed.

End Binds.

Lemma ev_bind_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
  (r : eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
  (f : A -> eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B) b :
  ev_bind r f = ev_ok b -> exists a, r = ev_ok a /\ f a = ev_ok b.
Proof.
  destruct r as [a|w]; cbn; intro H; [|discriminate].
  exists a. split; [reflexivity|exact H].
Qed.

Lemma ev_of_option_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A : Type}
  (o : option A) (w : eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) a :
  ev_of_option o w = ev_ok a -> o = Some a.
Proof.
  destruct o as [a'|]; cbn; intro H; [|discriminate].
  injection H as <-. reflexivity.
Qed.

Lemma eval_inst_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  Vd E1d F1d A1d E2d F2d A2d Gd Sd Q T A q o :
  eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d E2d F2d A2d Gd Sd Q T A q = ev_ok o ->
  evo_talg o = A.
Proof.
  unfold eval_inst. intro H.
  apply ev_bind_ok in H as (ens & _ & H). cbv beta zeta in H.
  apply ev_bind_ok in H as (fks & _ & H). cbv beta in H.
  apply ev_bind_ok in H as (atts & _ & H). cbv beta in H.
  injection H as <-. reflexivity.
Qed.

Lemma assoc_some_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  k (l : list (K * X)) v :
  assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (dec k k') as [<-|_]; intro H.
  - injection H as <-. left. reflexivity.
  - right. exact (IH H).
Qed.

Lemma assoc_map_snd {K X Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (f : X -> Y) k (l : list (K * X)) :
  assoc_lookup dec k (map (fun p => (fst p, f (snd p))) l)
  = option_map f (assoc_lookup dec k l).
Proof.
  induction l as [|[k' v'] l IH]; cbn; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

Section EtMap2.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}.
Local Abbreviation run X :=
  (eval_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj X).

Lemma et_map_assoc {A K B : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (f : A -> run (K * B)) (key : A -> K) l l' a :
  (forall a b, In a l -> f a = etr_ok b -> fst b = key a) ->
  et_map f l = etr_ok l' -> In a l ->
  exists a0 y, key a0 = key a /\ In a0 l /\ f a0 = etr_ok (key a, y) /\
    assoc_lookup dec (key a) l' = Some y.
Proof.
  revert l'; induction l as [|a1 l IH]; intros l' Hf H Ha; cbn in H.
  - destruct Ha.
  - destruct (f a1) as [[k1 y1]|w] eqn:E1; [|discriminate].
    destruct (et_map f l) as [bs|w] eqn:El; [|discriminate].
    injection H as <-.
    pose proof (Hf a1 (k1, y1) (or_introl eq_refl) E1) as Hk1. cbn in Hk1.
    cbn. destruct (dec (key a) k1) as [e|n].
    + exists a1, y1. subst k1. split; [exact (eq_sym e)|].
      split; [left; reflexivity|]. rewrite e. split; [exact E1|reflexivity].
    + destruct Ha as [<-|Ha].
      * exfalso. apply n. symmetry. exact Hk1.
      * destruct (IH bs (fun a' b' Hi => Hf a' b' (or_intror Hi)) eq_refl Ha)
          as (a0 & y & K0 & I0 & F0 & L0).
        exists a0, y. split; [exact K0|]. split; [right; exact I0|].
        split; [exact F0|exact L0].
Qed.

End EtMap2.

Lemma et_map_compose
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
  {A B C : Type}
  (fh : A -> eval_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj B)
  (fg : B -> eval_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Gen3 Sk3 Obj C)
  (fc : A -> eval_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen3 Sk3 Obj C)
  l m n n' :
  (forall a b x y, In a l -> fh a = etr_ok b -> fg b = etr_ok x ->
     fc a = etr_ok y -> x = y) ->
  et_map fh l = etr_ok m -> et_map fg m = etr_ok n -> et_map fc l = etr_ok n' ->
  n = n'.
Proof.
  revert m n n'; induction l as [|a l IH]; intros m n n' Hp H1 H2 H3;
    cbn in H1, H3.
  - injection H1 as <-. injection H3 as <-. cbn in H2. injection H2 as <-.
    reflexivity.
  - destruct (fh a) as [b|w] eqn:Eh; [|discriminate].
    destruct (et_map fh l) as [bs|w] eqn:Lh; [|discriminate].
    injection H1 as <-.
    destruct (fc a) as [y|w] eqn:Ec; [|discriminate].
    destruct (et_map fc l) as [ys|w] eqn:Lc; [|discriminate].
    injection H3 as <-. cbn in H2.
    destruct (fg b) as [x|w] eqn:Eg; [|discriminate].
    destruct (et_map fg bs) as [xs|w] eqn:Lg; [|discriminate].
    injection H2 as <-.
    rewrite (Hp a b x y (or_introl eq_refl) Eh Eg Ec).
    rewrite (IH bs xs ys (fun a' b' x' y' Hi => Hp a' b' x' y' (or_intror Hi))
               eq_refl Lg eq_refl).
    reflexivity.
Qed.

Lemma tc_gens_ok {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
  (G1 : forall x y : Gen1, {x = y} + {x <> y})
  (G2 : forall x y : Gen2, {x = y} + {x <> y})
  (S2 : forall x y : Sk2, {x = y} + {x <> y})
  (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
  (gs : list (Gen1 * En)) :
  (forall g, has_key gs g -> exists v w,
     tf_gen_img G1 t g = Some v /\ tf_apply G2 S2 u v = inl w) ->
  exists out, tc_gens G1 G2 S2 t u gs = inl out.
Proof.
  induction gs as [|[g0 e0] rest IH]; intro Hk; cbn [tc_gens].
  - exists []. reflexivity.
  - destruct (Hk g0 (ex_intro _ e0 (or_introl eq_refl))) as (v & w & Hv & Hw).
    rewrite Hv, Hw.
    destruct IH as [l Hl].
    { intros g [e Hg]. apply Hk. exists e. right. exact Hg. }
    rewrite Hl. exists ((g0, w) :: l). reflexivity.
Qed.

Lemma tc_sks_ok {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
  (S1 : forall x y : Sk1, {x = y} + {x <> y})
  (G2 : forall x y : Gen2, {x = y} + {x <> y})
  (S2 : forall x y : Sk2, {x = y} + {x <> y})
  (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
  (ss : list (Sk1 * Ty)) :
  (forall s, has_key ss s -> exists v w,
     tf_sk_img S1 t s = Some v /\ tf_apply G2 S2 u v = inl w) ->
  exists out, tc_sks S1 G2 S2 t u ss = inl out.
Proof.
  induction ss as [|[s0 e0] rest IH]; intro Hk; cbn [tc_sks].
  - exists []. reflexivity.
  - destruct (Hk s0 (ex_intro _ e0 (or_introl eq_refl))) as (v & w & Hv & Hw).
    rewrite Hv, Hw.
    destruct IH as [l Hl].
    { intros s [e Hs]. apply Hk. exists e. right. exact Hs. }
    rewrite Hl. exists ((s0, w) :: l). reflexivity.
Qed.

Lemma eval_inst_gens_rows {R E X : Type} (ens : list (E * (X * list R))) r :
  has_key (concat (map (fun p => map (fun r => (r, fst p)) (snd (snd p))) ens)) r ->
  In r (concat (map (fun p => snd (snd p)) ens)).
Proof.
  intros [e He]. induction ens as [|[e0 [xs rs]] ens IH]; cbn in He |- *.
  - destruct He.
  - apply in_app_iff in He as [He|He]; apply in_app_iff.
    + left. apply in_map_iff in He as (r' & Er & Hr). injection Er as -> _.
      exact Hr.
    + right. exact (IH He).
Qed.

Lemma eval_inst_rows_gens {R E X : Type} (ens : list (E * (X * list R))) r :
  In r (concat (map (fun p => snd (snd p)) ens)) ->
  has_key (concat (map (fun p => map (fun r => (r, fst p)) (snd (snd p))) ens)) r.
Proof.
  intro Hr. induction ens as [|[e0 [xs rs]] ens IH]; cbn in Hr |- *.
  - destruct Hr.
  - apply in_app_iff in Hr as [Hr|Hr].
    + exists e0. apply in_app_iff. left. apply in_map_iff. exists r.
      split; [reflexivity|exact Hr].
    + destruct (IH Hr) as [e He]. exists e. apply in_app_iff. right. exact He.
Qed.

(* The shape check of eval_Q(h) puts every image row in eval_Q(I2). *)
Lemma fbg_none {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
  java_tys (obj_test : Cls -> Obj -> obj_verdict) Vd Tyd Ed Symd Fkd Attd G1d
  (G2d : forall x y : Gen2, {x = y} + {x <> y}) S2d
  (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) l g x :
  first_bad_gen_entry java_tys obj_test Vd Tyd Ed Symd Fkd Attd G1d G2d S2d T l
    = None ->
  In (g, t_gen x) l -> exists en, assoc_lookup G2d x (inst_gens (tf_dst T)) = Some en.
Proof.
  induction l as [|[g' u] l IH]; cbn [first_bad_gen_entry]; intros H Hin;
    [destruct Hin|].
  dest H EA. dest H ET. dest H EB.
  destruct Hin as [Heq|Hin].
  - injection Heq as -> ->. unfold tsh_type in ET.
    cbn [term_type td_gens tsh_decls] in ET.
    destruct (assoc_lookup G2d x (inst_gens (tf_dst T))) as [en'|] eqn:EL;
      [|discriminate ET].
    exists en'. reflexivity.
  - exact (IH H Hin).
Qed.

Section CompCell.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}.

Lemma et_cell_comp En1d Fk1d G1d S1d G2d S2d G3d P2d d2 fuel2
  (h : transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
  (g : transform V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Gen3 Sk3 Obj)
  (c : transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen3 Sk3 Obj) T1 T2 T3 x xh xg xc :
  tf_comp G1d S1d G2d S2d P2d h g = inl c ->
  saturate_inst En1d Fk1d G2d d2 fuel2 (tf_src g) = run_ok T2 ->
  ef_respects_rows Fk1d G2d S2d G3d T2 T3 g ->
  et_cell V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    Fk1d G1d S1d G2d h T1 T2 x = etr_ok xh ->
  et_cell V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Gen3 Sk3 Obj
    Fk1d G2d S2d G3d g T2 T3 xh = etr_ok xg ->
  et_cell V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen3 Sk3 Obj
    Fk1d G1d S1d G3d c T1 T3 x = etr_ok xc ->
  xg = xc.
Proof.
  intros Hc HS2 Hresp Hh Hg Hcc.
  destruct x as [x|t]; unfold et_cell, et_repr in Hh, Hcc.
  - destruct (sat_repr T1 x) as [a|] eqn:R; [|discriminate].
    apply et_bind_ok in Hh as (x2 & Hh & Ex2). injection Ex2 as <-.
    apply et_bind_ok in Hh as (b & Hb & Hx2).
    destruct (talg_nf Fk1d G2d T2 b) as [x2'|] eqn:N2; [|discriminate].
    injection Hx2 as <-.
    apply et_bind_ok in Hcc as (x3 & Hcc & Ex3). injection Ex3 as <-.
    apply et_bind_ok in Hcc as (bc & Hbc & Hx3).
    destruct (talg_nf Fk1d G3d T3 bc) as [x3'|] eqn:N3c; [|discriminate].
    injection Hx3 as <-.
    unfold et_cell, et_repr in Hg.
    destruct (sat_repr T2 x2') as [a2|] eqn:R2; [|discriminate].
    apply et_bind_ok in Hg as (x4 & Hg & Ex4). injection Ex4 as <-.
    apply et_bind_ok in Hg as (b2 & Hb2 & Hx4).
    destruct (talg_nf Fk1d G3d T3 b2) as [x4'|] eqn:N3; [|discriminate].
    injection Hx4 as <-.
    apply (et_trans0_apply _ S1d) in Hb.
    apply (et_trans0_apply _ S1d) in Hbc.
    apply (et_trans0_apply _ S2d) in Hb2.
    destruct (Proofs.tf_apply_id_comp.tf_apply_comp_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hbc)
      as (b' & Hb' & Hgb').
    rewrite Hb in Hb'. injection Hb' as <-.
    pose proof (sat_inst_repr_nf _ _ _ _ _ _ _ _ _ HS2 R2) as N2'.
    pose proof (Hresp _ _ _ _ _ N2 N2' Hgb' Hb2) as E.
    congruence.
  - destruct (tf_apply G1d S1d h t) as [u|m] eqn:Eh; [|discriminate].
    injection Hh as <-.
    destruct (tf_apply G1d S1d c t) as [uc|m] eqn:Ec; [|discriminate].
    injection Hcc as <-.
    unfold et_cell in Hg.
    destruct (tf_apply G2d S2d g u) as [ug|m] eqn:Eg; [|discriminate].
    injection Hg as <-.
    destruct (Proofs.tf_apply_id_comp.tf_apply_comp_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ec)
      as (u' & H1 & H2).
    congruence.
Qed.

Lemma eval_trans_gen_comp En1d Fk1d G1d S1d G2d S2d G3d P2d d2 fuel2
  (h : transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
  (g : transform V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Gen3 Sk3 Obj)
  (c : transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen3 Sk3 Obj) T1 T2 T3 r ph pg pc :
  tf_comp G1d S1d G2d S2d P2d h g = inl c ->
  saturate_inst En1d Fk1d G2d d2 fuel2 (tf_src g) = run_ok T2 ->
  ef_respects_rows Fk1d G2d S2d G3d T2 T3 g ->
  eval_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    Fk1d G1d S1d G2d h T1 T2 r = etr_ok ph ->
  eval_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Gen3 Sk3 Obj
    Fk1d G2d S2d G3d g T2 T3 (snd ph) = etr_ok pg ->
  eval_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen3 Sk3 Obj
    Fk1d G1d S1d G3d c T1 T3 r = etr_ok pc ->
  snd pg = snd pc.
Proof.
  intros Hc HS2 Hresp Hh Hg Hcc. unfold eval_trans_gen in Hh, Hg, Hcc.
  apply et_bind_ok in Hh as (csh & Lh & Eh). injection Eh as <-.
  cbn [snd er_cells er_en] in Hg.
  apply et_bind_ok in Hg as (csg & Lg & Eg). injection Eg as <-.
  apply et_bind_ok in Hcc as (csc & Lc & Ec). injection Ec as <-.
  rewrite rev_involutive in Lg. cbn [snd er_en].
  f_equal. f_equal. eapply et_map_compose; [|exact Lh|exact Lg|exact Lc].
  intros [v x] b xg xc _ Fh Fg Fc. cbn [fst snd] in Fh, Fc.
  apply et_bind_ok in Fh as (ch & Ch & Fh). injection Fh as <-.
  cbn [fst snd] in Fg.
  apply et_bind_ok in Fg as (cg & Cg & Fg). injection Fg as <-.
  apply et_bind_ok in Fc as (cc & Cc & Fc). injection Fc as <-.
  rewrite (et_cell_comp _ _ _ _ _ _ _ _ _ _ h g c _ _ _ _ _ _ _ Hc HS2 Hresp
             Ch Cg Cc).
  reflexivity.
Qed.

End CompCell.

(* ------------------------------------------------------------------ *)
(* Composite law: images of labelled nulls.                            *)
(* ------------------------------------------------------------------ *)

Section Eiy.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
Variable Fk1d : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1d : forall x y : Att1, {x = y} + {x <> y}.
Variable Gd : forall x y : Gen, {x = y} + {x <> y}.
Variable Sd : forall x y : Sk, {x = y} + {x <> y}.

Fixpoint eiy_list (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (A : talg V Ty Sym Sk Att1 Obj) (l : list (term V Ty Sym Fk1 Att1 Gen Sk Obj))
  : eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      (list (talg_term V Ty Sym Sk Att1 Obj)) :=
  match l with
  | [] => ev_ok []
  | u :: us =>
      ev_bind (ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                 Fk1d Att1d Gd Sd T A u) (fun u' =>
      ev_bind (eiy_list T A us) (fun us' => ev_ok (u' :: us')))
  end.

Lemma eiy_sym T A f args :
  ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk1d Att1d Gd Sd T A
    (t_sym f args)
  = ev_bind (eiy_list T A args) (fun a => ev_ok (t_sym f a)).
Proof.
  simpl. f_equal. induction args as [|x xs IH]; simpl; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

End Eiy.

Lemma et_convert_sym {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj : Type} f
  (args : list (talg_term V Ty Sym Sk2 Att1 Obj)) :
  et_convert V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj (t_sym f args)
  = t_sym f (map (et_convert V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj) args).
Proof.
  simpl. f_equal.
Qed.

Lemma eval_trans_sk_inv
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  Fk1d Att1d G1d S1d G2d S2d
  (h : transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj) T1 T2 A2 p q :
  eval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    Fk1d Att1d G1d S1d G2d S2d h T1 T2 A2 p = etr_ok q ->
  exists a b v,
    ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj T1 (t_sk (fst p))
      = ev_ok a /\
    tf_apply G1d S1d h a = inl b /\
    ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
      Fk1d Att1d G2d S2d T2 A2 b = ev_ok v /\
    q = (fst p, et_convert V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj v).
Proof.
  unfold eval_trans_sk. cbv zeta. intro H.
  apply et_bind_ok in H as (a & Ha & H). apply et_of_src_ok in Ha.
  destruct (tf_apply G1d S1d h a) as [b|m] eqn:Eb; [|discriminate].
  apply et_bind_ok in H as (v & Hv & H). apply et_of_dst_ok in Hv.
  injection H as <-. exists a, b, v.
  split; [exact Ha|]. split; [exact Eb|]. split; [exact Hv|reflexivity].
Qed.

(* g read on values: the value of b in I2, sent through eval_Q(g)'s
   null images, is the value of g(b) in I3. *)
Lemma sk_img_comp
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Gen3 Sk3 Obj : Type}
  En1d Fk1d Att1d G2d S2d G3d S3d
  (RD2 : forall x y : eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj,
           {x = y} + {x <> y})
  (TD2 : forall x y : talg_gen Sk2 Att1, {x = y} + {x <> y}) d2 fuel2
  (g : transform V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Gen3 Sk3 Obj) T2 T3 A2 A3
  (Fg : transform V Ty En2 Sym Fk2 Att2
          (eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj) (talg_gen Sk2 Att1)
          (eval_row V Ty En2 Sym Fk1 Att1 Gen3 Sk3 Obj) (talg_gen Sk3 Att1) Obj) :
  saturate_inst En1d Fk1d G2d d2 fuel2 (tf_src g) = run_ok T2 ->
  ef_respects_rows Fk1d G2d S2d G3d T2 T3 g ->
  et_map (eval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Gen3 Sk3 Obj
            Fk1d Att1d G2d S2d G3d S3d g T2 T3 A3) (talg_sks A2)
    = etr_ok (tf_sks Fg) ->
  forall b v b' v',
  ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj Fk1d Att1d G2d S2d
    T2 A2 b = ev_ok v ->
  tf_apply G2d S2d g b = inl b' ->
  ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen3 Sk3 Obj Fk1d Att1d G3d S3d
    T3 A3 b' = ev_ok v' ->
  tf_apply RD2 TD2 Fg (et_convert V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj v)
  = inl (et_convert V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen3 Sk3 Obj v').
Proof.
  intros HS2 Hresp HK.
  assert (Hlk : forall y ty, In (y, ty) (talg_sks A2) ->
    exists a b v,
      ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj T2 (t_sk y)
        = ev_ok a /\
      tf_apply G2d S2d g a = inl b /\
      ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen3 Sk3 Obj
        Fk1d Att1d G3d S3d T3 A3 b = ev_ok v /\
      tf_sk_img TD2 Fg y
        = Some (et_convert V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen3 Sk3 Obj v)).
  { intros y ty Hin.
    assert (Hkey : forall a q, In a (talg_sks A2) ->
      eval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Gen3 Sk3 Obj
        Fk1d Att1d G2d S2d G3d S3d g T2 T3 A3 a = etr_ok q -> fst q = fst a).
    { intros a q _ Hq.
      destruct (eval_trans_sk_inv _ _ _ _ _ _ _ _ _ _ _ _ Hq)
        as (? & ? & ? & _ & _ & _ & ->).
      reflexivity. }
    destruct (et_map_assoc TD2 _ fst _ _ (y, ty) Hkey HK Hin)
      as (a0 & z & K0 & _ & F0 & L0).
    cbn [fst] in K0, F0, L0.
    destruct (eval_trans_sk_inv _ _ _ _ _ _ _ _ _ _ _ _ F0)
      as (a & b & v & Ra & Ta & Ia & Eq).
    rewrite K0 in Ra. injection Eq as E1 E2.
    exists a, b, v. split; [exact Ra|]. split; [exact Ta|].
    split; [exact Ia|]. unfold tf_sk_img. rewrite <- E2. exact L0. }
  intro b.
  induction b as [x|f args HF|a arg IH|k arg IH|gg|s|o ty]
    using Proofs.tf_apply_id_comp.tm_ind; intros v b' v' H1 H2 H3.
  - cbn in H1, H2. injection H1 as <-. injection H2 as <-.
    cbn in H3. injection H3 as <-. reflexivity.
  - rewrite eiy_sym in H1. apply ev_bind_ok in H1 as (vs & H1 & E1).
    injection E1 as <-.
    apply Proofs.base_transform_id_comp.tfa_sym_inv in H2 as (bs & H2 & ->).
    rewrite eiy_sym in H3. apply ev_bind_ok in H3 as (vs' & H3 & E3).
    injection E3 as <-.
    rewrite !et_convert_sym. apply Proofs.base_transform_id_comp.tfa_sym_cong.
    revert vs bs vs' H1 H2 H3.
    induction HF as [|x xs Px HF IHl]; intros vs bs vs' H1 H2 H3.
    + cbn in H1. injection H1 as <-.
      apply Proofs.base_transform_id_comp.tfa_list_nil_inv in H2. subst bs.
      cbn in H3. injection H3 as <-. reflexivity.
    + cbn [eiy_list] in H1. apply ev_bind_ok in H1 as (u & U1 & H1).
      cbv beta in H1. apply ev_bind_ok in H1 as (us & Us & E).
      injection E as <-.
      apply Proofs.base_transform_id_comp.tfa_list_cons_inv in H2
        as (y & ys & -> & Y2 & Ys2).
      cbn [eiy_list] in H3. apply ev_bind_ok in H3 as (u' & U3 & H3).
      cbv beta in H3. apply ev_bind_ok in H3 as (us' & Us' & E).
      injection E as <-.
      cbn [map]. apply Proofs.base_transform_id_comp.tfa_list_cons_cong.
      * exact (Px _ _ _ U1 Y2 U3).
      * exact (IHl _ _ _ Us Ys2 Us').
  - cbn [ev_intoY] in H1. apply ev_bind_ok in H1 as (x & N2 & H1).
    apply ev_of_option_ok in N2. apply ev_of_option_ok in H1.
    apply (proj1 (Proofs.base_talg.talg_att_value_spec_proof
                    _ _ _ _ _ _ _ _ _ _ _ _)) in H1 as (-> & ty & Hin).
    apply Proofs.base_transform_id_comp.tfa_att_inv in H2 as (arg' & G2 & ->).
    cbn [ev_intoY] in H3. apply ev_bind_ok in H3 as (x3 & N3 & H3).
    apply ev_of_option_ok in N3. apply ev_of_option_ok in H3.
    destruct (Hlk _ _ Hin) as (a1 & b1 & v1 & Ra & Ta & Ia & L).
    cbn [ev_reprT] in Ra. unfold ev_repr in Ra.
    apply ev_bind_ok in Ra as (r & R & Ra). apply ev_of_option_ok in R.
    cbv beta in Ra. injection Ra as <-.
    apply Proofs.base_transform_id_comp.tfa_att_inv in Ta as (r' & Tr & ->).
    cbn [ev_intoY] in Ia. apply ev_bind_ok in Ia as (x3' & N3' & Ia).
    apply ev_of_option_ok in N3'. apply ev_of_option_ok in Ia.
    pose proof (sat_inst_repr_nf _ _ _ _ _ _ _ _ _ HS2 R) as NR.
    pose proof (Hresp _ _ _ _ _ N2 NR G2 Tr) as E.
    rewrite N3, N3' in E. injection E as <-.
    rewrite Ia in H3. injection H3 as <-.
    cbn [et_convert]. apply Proofs.base_transform_id_comp.tfa_sk_of. exact L.
  - cbn [ev_intoY] in H1. discriminate H1.
  - cbn [ev_intoY] in H1. discriminate H1.
  - cbn [ev_intoY] in H1. apply ev_of_option_ok in H1.
    unfold talg_sk_value in H1.
    destruct (talg_gen_mem _ _ _ _) eqn:M; [|discriminate].
    injection H1 as <-.
    apply Proofs.base_talg.talg_gen_mem_iff in M as (ty & Hin).
    destruct (Hlk _ _ Hin) as (a1 & b1 & v1 & Ra & Ta & Ia & L).
    cbn [ev_reprT] in Ra. injection Ra as <-.
    rewrite H2 in Ta. injection Ta as <-.
    rewrite H3 in Ia. injection Ia as <-.
    cbn [et_convert]. apply Proofs.base_transform_id_comp.tfa_sk_of. exact L.
  - cbn in H1, H2. injection H1 as <-. injection H2 as <-.
    cbn in H3. injection H3 as <-. reflexivity.
Qed.

Lemma eval_trans_gen_fst
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  Fk1d G1d S1d G2d (h : transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
  T1 T2 r p :
  eval_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    Fk1d G1d S1d G2d h T1 T2 r = etr_ok p -> fst p = r.
Proof.
  unfold eval_trans_gen. intro H.
  apply et_bind_ok in H as (cs & _ & H). injection H as <-. reflexivity.
Qed.

(* A composite exists and is the same as c' when c' has, for every
   source name, the image t's image pushed through u. *)
Lemma comp_from_images {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
  G1 S1 G2 S2 P2d
  (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
  (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
  (c' : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj) :
  tf_dst t = tf_src u -> tf_src c' = tf_src t -> tf_dst c' = tf_dst u ->
  (forall g, has_key (inst_gens (tf_src t)) g ->
     exists v w, tf_gen_img G1 t g = Some v /\ tf_apply G2 S2 u v = inl w /\
                 tf_gen_img G1 c' g = Some w) ->
  (forall s, has_key (inst_sks (tf_src t)) s ->
     exists v w, tf_sk_img S1 t s = Some v /\ tf_apply G2 S2 u v = inl w /\
                 tf_sk_img S1 c' s = Some w) ->
  exists c, tf_comp G1 S1 G2 S2 P2d t u = inl c /\ tf_same G1 S1 c' c.
Proof.
  intros PE PS PD GI SI.
  destruct (tc_gens_ok G1 G2 S2 t u (inst_gens (tf_src t))) as [gs Hgs].
  { intros r Hr. destruct (GI r Hr) as (v & w & A & B & _).
    exists v, w. split; [exact A|exact B]. }
  destruct (tc_sks_ok S1 G2 S2 t u (inst_sks (tf_src t))) as [ss Hss].
  { intros r Hr. destruct (SI r Hr) as (v & w & A & B & _).
    exists v, w. split; [exact A|exact B]. }
  assert (HC : tf_comp G1 S1 G2 S2 P2d t u
               = inl (Build_transform (tf_src t) (tf_dst u) gs ss)).
  { unfold tf_comp. destruct (P2d (tf_dst t) (tf_src u)) as [_|n];
      [|contradiction]. rewrite Hgs, Hss. reflexivity. }
  exists (Build_transform (tf_src t) (tf_dst u) gs ss). split; [exact HC|].
  destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC)
    as (_ & _ & GI' & SI').
  unfold tf_same. cbn [tf_src tf_dst].
  split; [exact PS|]. split; [exact PD|]. split.
  - intros r Hr. rewrite PS in Hr.
    destruct (GI r Hr) as (v & w & A & B & C).
    destruct (GI' r Hr) as (v' & w' & A' & B' & C').
    rewrite C, C'. congruence.
  - intros r Hr. rewrite PS in Hr.
    destruct (SI r Hr) as (v & w & A & B & C).
    destruct (SI' r Hr) as (v' & w' & A' & B' & C').
    rewrite C, C'. congruence.
Qed.

Lemma eval_trans_sk_fst
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  Fk1d Att1d G1d S1d G2d S2d
  (h : transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj) T1 T2 A2 p q :
  eval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    Fk1d Att1d G1d S1d G2d S2d h T1 T2 A2 p = etr_ok q -> fst q = fst p.
Proof.
  intro H. destruct (eval_trans_sk_inv _ _ _ _ _ _ _ _ _ _ _ _ H)
    as (a & b & v & _ & _ & _ & ->). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Composite law.                                                      *)
(* ------------------------------------------------------------------ *)

Theorem eval_functor_comp_proof : eval_functor_comp.
Proof.
  unfold eval_functor_comp.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec P2_eq_dec PE2_eq_dec
    java_tys obj_test Q h g c s1 s2 s3 T2 T3 oh og oc Fh Fg Fc
    Hc HT2 HT3 Hresp Hh Hg Hcc.
  pose proof (Proofs.base_transform_id_comp.tf_comp_needs_match_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc) as Hm.
  pose proof (Proofs.base_transform_id_comp.tf_comp_images_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc)
    as (Hsrc & Hdst & _ & _).
  unfold ef_eval in Hh, Hg, Hcc.
  pose proof HT2 as HS2g.
  rewrite Hsrc, Hdst in Hcc. rewrite <- Hm in Hg, HT2.
  destruct (ef_side_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec s1 (tf_src h))
    as [T1 A1 q1|w] eqn:ES1; [|discriminate].
  destruct (ef_side_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec s2 (tf_dst h))
    as [T2' A2 q2|w] eqn:ES2; [|discriminate].
  destruct (ef_side_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec s3 (tf_dst g))
    as [T3' A3 q3|w] eqn:ES3; [|discriminate].
  pose proof (ef_side_of_sat _ _ _ _ _ _ _ _ _ _ _ _ _ _ ES2) as HS2.
  rewrite HT2 in HS2. injection HS2 as <-.
  pose proof (ef_side_of_sat _ _ _ _ _ _ _ _ _ _ _ _ _ _ ES3) as HS3.
  rewrite HT3 in HS3. injection HS3 as <-.
  cbv beta iota in Hh, Hg, Hcc.
  dest Hh ECh. dest Hg ECg. dest Hcc ECc.
  rename o into oh', o0 into og', o1 into oc'.
  apply etc_inv in ECh as [ETh FBh]. apply etc_inv in ECg as [ETg FBg].
  apply etc_inv in ECc as [ETc FBc].
  apply et_inv in ETh as (Hsh & Hdh & Hgh & Hkh).
  apply et_inv in ETg as (Hsg & Hdg & Hgg & Hkg).
  apply et_inv in ETc as (Hsc & Hdc & Hgc & Hkc).
  rewrite Hsh in Hsc. injection Hsc as Esc.
  rewrite Hdh in Hsg. injection Hsg as Emid.
  rewrite Hdg in Hdc. injection Hdc as Edc.
  dest Hh E1h. dest Hh E2h. injection Hh as <- <-.
  dest Hg E1g. dest Hg E2g. injection Hg as <- <-.
  dest Hcc E1c. dest Hcc E2c. injection Hcc as <- <-.
  rewrite <- Esc, E1h in E1c. injection E1c as <-.
  rewrite <- Emid, E2h in E1g. injection E1g as <-.
  rewrite <- Edc, E2g in E2c. injection E2c as <-.
  apply comp_from_images;
    [unfold ef_tf, eval_trans_tf; cbn [tf_src tf_dst]; congruence ..| |].
  - (* generators: rows *)
    intros r Hr.
    unfold ef_tf, eval_trans_tf, eval_inst_pres, eval_inst_gens in Hr.
    cbn [tf_src inst_gens] in Hr.
    apply eval_inst_gens_rows in Hr.
    pose proof Hr as Hr'. rewrite Esc in Hr'.
    destruct (et_map_assoc
                (et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                   Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec)
                _ (fun r => r) _ _ r
                (fun a b _ H => eval_trans_gen_fst _ _ _ _ _ _ _ _ _ H) Hgh Hr)
      as (r0 & rh & Er0 & _ & Gh & Lh).
    cbv beta in Er0, Gh, Lh. subst r0.
    destruct (et_map_assoc
                (et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                   Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec)
                _ (fun r => r) _ _ r
                (fun a b _ H => eval_trans_gen_fst _ _ _ _ _ _ _ _ _ H) Hgc Hr')
      as (r0 & rc & Er0 & _ & Gc & Lc).
    cbv beta in Er0, Gc, Lc. subst r0.
    assert (Inh : In (r, t_gen rh)
      (tf_gens (eval_trans_tf V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
                  Gen2 Sk2 Obj Q oh' []))).
    { unfold eval_trans_tf. cbn [tf_gens].
      apply (in_map (fun p => (fst p, t_gen (snd p))) _ (r, rh)).
      exact (assoc_some_in _ _ _ _ Lh). }
    destruct (fbg_none _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FBh Inh) as [en Een].
    pose proof (assoc_some_in _ _ _ _ Een) as Inr.
    unfold eval_trans_tf, eval_inst_pres in Inr. cbn [tf_dst inst_gens] in Inr.
    assert (Hrh : In rh (concat (map (fun p => snd (snd p))
                                   (evo_ens (eto_src og'))))).
    { rewrite <- Emid. apply eval_inst_gens_rows. exists en. exact Inr. }
    destruct (et_map_assoc
                (et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                   Fk1_eq_dec Att1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec)
                _ (fun r => r) _ _ rh
                (fun a b _ H => eval_trans_gen_fst _ _ _ _ _ _ _ _ _ H) Hgg Hrh)
      as (r0 & rg & Er0 & _ & Gg & Lg).
    cbv beta in Er0, Gg, Lg. subst r0.
    pose proof (eval_trans_gen_comp _ _ _ _ _ _ _ _ _ _ h g c _ _ _ _ _ _ _
                  Hc HS2g Hresp Gh Gg Gc) as Erg.
    cbn [snd] in Erg. subst rg.
    exists (t_gen rh), (t_gen rc).
    unfold ef_tf, eval_trans_tf, tf_gen_img. cbn [tf_gens].
    split; [|split].
    + rewrite assoc_map_snd, Lh. reflexivity.
    + apply Proofs.base_transform_id_comp.tfa_gen_of. unfold tf_gen_img. cbn [tf_gens].
      rewrite assoc_map_snd, Lg. reflexivity.
    + rewrite assoc_map_snd, Lc. reflexivity.
  - (* labelled nulls *)
    intros s [ty Hs].
    unfold ef_tf, eval_trans_tf, eval_inst_pres in Hs.
    cbn [tf_src inst_sks] in Hs.
    pose proof Hs as Hs'. rewrite Esc in Hs'.
    destruct (et_map_assoc (talg_gen_eq_dec Att1_eq_dec Sk1_eq_dec)
                _ fst _ _ (s, ty)
                (fun a b _ H => eval_trans_sk_fst _ _ _ _ _ _ _ _ _ _ _ _ H)
                Hkh Hs)
      as (p0 & y & Ep0 & _ & Kh & Lh).
    destruct (et_map_assoc (talg_gen_eq_dec Att1_eq_dec Sk1_eq_dec)
                _ fst _ _ (s, ty)
                (fun a b _ H => eval_trans_sk_fst _ _ _ _ _ _ _ _ _ _ _ _ H)
                Hkc Hs')
      as (p1 & yc & Ep1 & _ & Kc & Lc).
    cbn [fst] in Ep0, Ep1, Kh, Kc, Lh, Lc.
    destruct (eval_trans_sk_inv _ _ _ _ _ _ _ _ _ _ _ _ Kh)
      as (a & b & v & Ra & Ab & Iv & Ey).
    destruct (eval_trans_sk_inv _ _ _ _ _ _ _ _ _ _ _ _ Kc)
      as (a' & bc & vc & Ra' & Ac & Ivc & Eyc).
    injection Ey as Ey. injection Eyc as Eyc. subst y yc.
    rewrite Ep0 in Ra. rewrite Ep1, Ra in Ra'. injection Ra' as <-.
    destruct (Proofs.tf_apply_id_comp.tf_apply_comp_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Ac)
      as (b' & Ab' & Agb).
    rewrite Ab in Ab'. injection Ab' as <-.
    pose proof (eval_inst_talg _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hdh) as TA2.
    rewrite Emid in TA2. rewrite TA2 in Hkg.
    exists (et_convert V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj v),
           (et_convert V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen3 Sk3 Obj vc).
    split; [|split].
    + unfold ef_tf, eval_trans_tf, tf_sk_img. cbn [tf_sks]. exact Lh.
    + exact (sk_img_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ef_tf Q og' _ _)
               HS2g Hresp Hkg b v bc vc Iv Agb Ivc).
    + unfold ef_tf, eval_trans_tf, tf_sk_img. cbn [tf_sks]. exact Lc.
Qed.
