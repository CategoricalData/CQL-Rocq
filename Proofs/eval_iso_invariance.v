(* Proofs for piece eval-iso-invariance.
   Statements: Spec/eval_iso_invariance.v.

   eval_iso_invariance_proof and coeval_iso_invariance_proof are both
   proved (Print Assumptions: closed for both).

   Coeval half. Method: an ok-direction simulation with
   the identity iso f:= fun _ x => x. Run 2 renames generators by
   eii_cgen_ren p and labelled nulls by eii_csk_ren p sn; saturation
   then gives the same row ids and fks, with representatives and nfs
   renamed by eii_cterm_ren p sn (Section SatSim: sat_loop_R, tab_ren,
   sat_en_TR, sat_repr_TR; the built decider agrees through
   eii_dec_transported). Stages, in Section CoSim: pres_R (coeval_pres
   commutes with the renaming), col_R (coeval_collage), sat_en_collage_R,
   diverge_R, saturate_R, coeval_main. The later stages (talg_of,
   talg_simplify, consistency) are not related: H2 already says run 2
   finished, so they are only destructed to read off out2. Fks use
   Proofs.base_saturate.saturate_fk_total_proof; attributes use
   key_lookup_keys for the representative. Injectivity of sn is used
   (ceqb_R via Rn_inj); injectivity of p through cgen_inj.

   Eval half. Method: a forward simulation. If eval_inst
   on (Q, T, A, q) finishes with o1, then eval_inst on the renamed input
   finishes with an explicit output built from o1 (inst_sim): rows by
   frow (cells (v, inl n) -> (v, inl (p n)); entity and inr cells kept),
   type-algebra values by eii_ttm_ren. The stages are simulated in turn
   (all inside Section Sim): cell_sim, repr_sim, trans1_sim, trans1x_sim,
   reprT_sim, intoY_sim, trans2_sim (nested `go` fixpoints by
   Proofs.base_term.term_induction_proof), where_sim, extend_sim,
   loop_sim, block_sim, ens_sim, eval_fk_sim, eval_att_sim, inst_sim.
   Stop reasons may hold row ids, so only the ok direction is simulated.
   iso_part then takes f:= fun _ r => frow r and checks eil_iso using
   eqb_frow / eqb_refl / eqb_true (eval_row_eqb), combine_lookup,
   lookup_pair, and the invariants ens_keys, ens_en (every row of the
   entry for e has entity e). *)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.rel_query Spec.eval_inst
  Spec.eval_coeval_pres Spec.eval_coeval Spec.eval_id_law Spec.sigma_check.
From CqlCoq Require Import Spec.eval_iso_invariance.
From CqlCoq Require Proofs.base_term Spec.base_term_type Proofs.base_saturate
  Spec.base_talg_simplify Spec.base_consistency Spec.sigma_tables
  Spec.eval_coeval_check Spec.base_transform Spec.base_schema.
From Stdlib Require Import PeanoNat Bool Sorting.Permutation.

Set Warnings "-register-all".

(* A bind that succeeded: its first step succeeded with some x, and the
   continuation gave the result. *)
Lemma ev_bind_ok_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (m : Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
    (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (o : B) :
  Spec.eval_inst.ev_bind m f = Spec.eval_inst.ev_ok o ->
  exists x, m = Spec.eval_inst.ev_ok x /\ f x = Spec.eval_inst.ev_ok o.
Proof.
  destruct m as [a | w]; simpl.
  - intros H. exists a. split; [reflexivity | exact H].
  - intros H. discriminate H.
Qed.

(* A finished eval_inst run returns the type algebra it was given. *)
Lemma eval_out_talg_input :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
    = Spec.eval_inst.ev_ok o ->
    Spec.eval_inst.evo_talg o = A.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Q T A q o H.
  unfold Spec.eval_inst.eval_inst in H.
  apply ev_bind_ok_inv in H as [ens [_ H]].
  apply ev_bind_ok_inv in H as [fks [_ H]].
  apply ev_bind_ok_inv in H as [atts [_ H]].
  injection H as <-.
  reflexivity.
Qed.

(* First conjunct of eval_iso_invariance: the type algebra of the second
   answer is the first one's, renamed (the other conjunct is not done). *)
Lemma eval_talg_conj :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (p : nat -> nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o1 o2 : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen Sk Obj),
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
    = Spec.eval_inst.ev_ok o1 ->
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q
      (eii_tables_ren p (fun s : Sk => s) T) (eii_talg_ren p (fun s : Sk => s) A) q
    = Spec.eval_inst.ev_ok o2 ->
    Spec.eval_inst.evo_talg o2
      = eii_talg_ren p (fun s : Sk => s) (Spec.eval_inst.evo_talg o1).
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec p Q T A q o1 o2 H1 H2.
  transitivity (eii_talg_ren p (fun s : Sk => s) A).
  - eapply eval_out_talg_input; exact H2.
  - f_equal. symmetry. eapply eval_out_talg_input; exact H1.
Qed.

(* ================================================================== *)
(* Eval half.                                                          *)
(* ================================================================== *)

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---------- generic list lemmas ---------- *)

Lemma key_lookup_map {K K' X Y : Type}
    (dK : forall x y : K, {x = y} + {x <> y})
    (dK' : forall x y : K', {x = y} + {x <> y})
    (h : K -> K') (g : X -> Y) (hinj : forall x y, h x = h y -> x = y)
    (k : K) (l : list (K * X)) :
  key_lookup dK' (h k) (map (fun r => (h (fst r), g (snd r))) l)
  = option_map g (key_lookup dK k l).
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [reflexivity|].
  destruct (dK k k0) as [e|n]; destruct (dK' (h k) (h k0)) as [e'|n'].
  - reflexivity.
  - exfalso; apply n'; rewrite e; reflexivity.
  - exfalso; apply n; apply hinj; exact e'.
  - exact IH.
Qed.

Lemma key_lookup_in {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  key_lookup dK k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [discriminate|].
  destruct (dK k k0) as [e|n].
  - intros H; injection H as <-; left; rewrite e; reflexivity.
  - intros H; right; apply IH; exact H.
Qed.

Lemma key_lookup_keys {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  In k (map fst l) -> exists v, key_lookup dK k l = Some v.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [intros []|].
  destruct (dK k k0) as [e|n].
  - intros _; eexists; reflexivity.
  - intros [H|H]; [exfalso; apply n; symmetry; exact H|].
    apply IH; exact H.
Qed.

Lemma key_lookup_src {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  key_lookup dK k l = Some v -> In k (map fst l).
Proof.
  intros H; apply key_lookup_in in H.
  apply in_map_iff; exists (k, v); split; [reflexivity | exact H].
Qed.

Lemma combine_map2 {A B C D : Type} (f : A -> C) (g : B -> D)
    (l : list A) (m : list B) :
  combine (map f l) (map g m)
  = map (fun pr => (f (fst pr), g (snd pr))) (combine l m).
Proof.
  revert m; induction l as [|a l IH]; intros [|b m]; simpl; try reflexivity.
  rewrite IH; reflexivity.
Qed.

Lemma eil_row_lookup_map {R R' X Y : Type} (eqb : R -> R -> bool)
    (eqb' : R' -> R' -> bool) (h : R -> R') (g : X -> Y)
    (Heq : forall a b, eqb' (h a) (h b) = eqb a b)
    (r : R) (l : list (R * X)) :
  Spec.eval_id_law.eil_row_lookup eqb' (h r)
    (map (fun pr => (h (fst pr), g (snd pr))) l)
  = option_map g (Spec.eval_id_law.eil_row_lookup eqb r l).
Proof.
  induction l as [|[r0 v0] l IH]; simpl; [reflexivity|].
  rewrite Heq. destruct (eqb r r0); [reflexivity | exact IH].
Qed.

Lemma eil_row_lookup_exists {R X : Type} (eqb : R -> R -> bool)
    (r : R) (l : list (R * X)) (r0 : R) (v0 : X) :
  In (r0, v0) l -> eqb r r0 = true ->
  exists r' v', In (r', v') l /\ eqb r r' = true
    /\ Spec.eval_id_law.eil_row_lookup eqb r l = Some v'.
Proof.
  induction l as [|[r1 v1] l IH]; simpl; [intros []|].
  intros [H|H] Hb.
  - injection H as <- <-. destruct (eqb r r1) eqn:E.
    + exists r1, v1. split; [left; reflexivity|]. split; [exact E | reflexivity].
    + discriminate Hb.
  - destruct (eqb r r1) eqn:E.
    + exists r1, v1. split; [left; reflexivity|]. split; [exact E | reflexivity].
    + destruct (IH H Hb) as [r' [v' [Hi [Hb' Hl]]]].
      exists r', v'. split; [right; exact Hi|]. split; [exact Hb' | exact Hl].
Qed.

Lemma concat_map_map {A B : Type} (f : A -> B) (l : list (list A)) :
  concat (map (map f) l) = map f (concat l).
Proof. symmetry; apply concat_map. Qed.

(* ---------- terms ---------- *)

Lemma ce_term_map_sym {V Ty Sym Fk Att Gen Sk Fk' Att' Gen' Sk' Obj : Type}
    (ff : Fk -> Fk') (fa : Att -> Att') (fg : Gen -> Gen') (fs : Sk -> Sk')
    (f : Sym) (args : list (term V Ty Sym Fk Att Gen Sk Obj)) :
  Spec.eval_coeval_pres.ce_term_map ff fa fg fs (t_sym f args)
  = t_sym f (map (Spec.eval_coeval_pres.ce_term_map ff fa fg fs) args).
Proof.
  simpl. f_equal.
Qed.

Lemma tm_ren_id {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.eval_coeval_pres.ce_term_map (fun k : Fk => k) (fun a : Att => a)
    (fun g : Gen => g) (fun s : Sk => s) t = t.
Proof.
  revert t.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
    _ _ _ _ _ _ _ _); try (intros; reflexivity).
  - intros f args H. rewrite ce_term_map_sym. f_equal.
    induction H as [|a args Ha Hargs IH]; simpl; [reflexivity|].
    rewrite Ha, IH; reflexivity.
  - intros a arg H; simpl; rewrite H; reflexivity.
  - intros k arg H; simpl; rewrite H; reflexivity.
Qed.

(* ---------- the renamed tables and type algebra ---------- *)

Local Opaque talg_gen_eq_dec.

Section Tab.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable p : nat -> nat.
  Variable Hp : eii_injective p.

  Local Abbreviation ids := (fun s : Sk => s).

  Lemma sat_en_ren (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (e : En) :
    sat_en En_eq_dec (eii_tables_ren p ids T) e = map p (sat_en En_eq_dec T e).
  Proof.
    unfold sat_en, rows_of, eii_tables_ren; simpl.
    induction (sat_rows T) as [|[x [en0 t]] rows IH]; simpl; [reflexivity|].
    destruct (En_eq_dec en0 e); simpl; [rewrite IH; reflexivity | exact IH].
  Qed.

  Lemma sat_repr_ren (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (x : nat) :
    sat_repr (eii_tables_ren p ids T) (p x) = sat_repr T x.
  Proof.
    unfold sat_repr; simpl.
    pose proof (key_lookup_map Nat.eq_dec Nat.eq_dec p
      (fun v => (fst v, eii_tm_ren ids (snd v))) Hp x (sat_rows T)) as E.
    cbv beta in E. rewrite E.
    destruct (key_lookup Nat.eq_dec x (sat_rows T)) as [[en t]|]; simpl;
      [|reflexivity].
    f_equal. unfold eii_tm_ren. apply tm_ren_id.
  Qed.

  Lemma sat_fk_ren (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (k : Fk)
      (x : nat) :
    sat_fk Fk_eq_dec (eii_tables_ren p ids T) k (p x)
    = option_map p (sat_fk Fk_eq_dec T k x).
  Proof.
    unfold sat_fk; simpl.
    pose proof (key_lookup_map Nat.eq_dec Nat.eq_dec p
      (map (fun kv => (fst kv, p (snd kv)))) Hp x (sat_fks T)) as E.
    cbv beta in E. rewrite E.
    destruct (key_lookup Nat.eq_dec x (sat_fks T)) as [m|]; simpl; [|reflexivity].
    pose proof (key_lookup_map Fk_eq_dec Fk_eq_dec (fun k => k) p
      (fun i j H => H) k m) as E2.
    cbv beta in E2. exact E2.
  Qed.

  Lemma nfs_lookup_ren (t : term V Ty Sym Fk Att Gen Sk Obj)
      (l : list (term V Ty Sym Fk Att Gen Sk Obj * nat)) :
    nfs_lookup Fk_eq_dec Gen_eq_dec t
      (map (fun r => (eii_tm_ren ids (fst r), p (snd r))) l)
    = option_map p (nfs_lookup Fk_eq_dec Gen_eq_dec t l).
  Proof.
    induction l as [|[u x] l IH]; simpl; [reflexivity|].
    unfold eii_tm_ren at 1. rewrite tm_ren_id.
    destruct (ent_term_eqb Fk_eq_dec Gen_eq_dec t u); [reflexivity | exact IH].
  Qed.

  Lemma talg_nf_ren (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (t : term V Ty Sym Fk Att Gen Sk Obj) :
    talg_nf Fk_eq_dec Gen_eq_dec (eii_tables_ren p ids T) t
    = option_map p (talg_nf Fk_eq_dec Gen_eq_dec T t).
  Proof.
    induction t; simpl; try reflexivity.
    - rewrite IHt. destruct (talg_nf Fk_eq_dec Gen_eq_dec T t) as [x|];
        simpl; [apply sat_fk_ren | reflexivity].
    - unfold sat_gen, sat_row_of; simpl. apply nfs_lookup_ren.
  Qed.

  Lemma gen_mem_ren_inr (x : nat) (a : Att) (l : list (talg_gen Sk Att * Ty)) :
    talg_gen_mem Att_eq_dec Sk_eq_dec (inr (p x, a))
      (map (fun g => (eii_tgen_ren p ids (fst g), snd g)) l)
    = talg_gen_mem Att_eq_dec Sk_eq_dec (inr (x, a)) l.
  Proof.
    induction l as [|[z ty] l IH]; simpl; [reflexivity|].
    destruct (talg_gen_eq_dec Att_eq_dec Sk_eq_dec (inr (x, a)) z) as [e|n];
      destruct (talg_gen_eq_dec Att_eq_dec Sk_eq_dec (inr (p x, a))
                  (eii_tgen_ren p ids z)) as [e'|n'].
    - reflexivity.
    - exfalso; apply n'; rewrite <- e; reflexivity.
    - exfalso; apply n. destruct z as [s|[y b]]; simpl in e';
        [discriminate|].
      injection e' as H1 H2.
      rewrite (Hp _ _ H1), H2; reflexivity.
    - exact IH.
  Qed.

  Lemma gen_mem_ren_inl (s : Sk) (l : list (talg_gen Sk Att * Ty)) :
    talg_gen_mem Att_eq_dec Sk_eq_dec (inl s)
      (map (fun g => (eii_tgen_ren p ids (fst g), snd g)) l)
    = talg_gen_mem Att_eq_dec Sk_eq_dec (inl s) l.
  Proof.
    induction l as [|[z ty] l IH]; simpl; [reflexivity|].
    destruct (talg_gen_eq_dec Att_eq_dec Sk_eq_dec (inl s) z) as [e|n];
      destruct (talg_gen_eq_dec Att_eq_dec Sk_eq_dec (inl s)
                  (eii_tgen_ren p ids z)) as [e'|n'].
    - reflexivity.
    - exfalso; apply n'; rewrite <- e; reflexivity.
    - exfalso; apply n. destruct z as [s0|[y b]]; simpl in e';
        [exact e'|discriminate].
    - exact IH.
  Qed.

  Lemma talg_att_value_ren (A : talg V Ty Sym Sk Att Obj) (x : nat) (a : Att) :
    talg_att_value Att_eq_dec Sk_eq_dec (eii_talg_ren p ids A) (p x) a
    = option_map (eii_ttm_ren p ids) (talg_att_value Att_eq_dec Sk_eq_dec A x a).
  Proof.
    unfold talg_att_value, eii_talg_ren; simpl.
    rewrite gen_mem_ren_inr.
    destruct (talg_gen_mem Att_eq_dec Sk_eq_dec (inr (x, a)) (talg_sks A));
      reflexivity.
  Qed.

  Lemma talg_sk_value_ren (A : talg V Ty Sym Sk Att Obj) (s : Sk) :
    talg_sk_value Att_eq_dec Sk_eq_dec (eii_talg_ren p ids A) s
    = option_map (eii_ttm_ren p ids) (talg_sk_value Att_eq_dec Sk_eq_dec A s).
  Proof.
    unfold talg_sk_value, eii_talg_ren; simpl.
    rewrite gen_mem_ren_inl.
    destruct (talg_gen_mem Att_eq_dec Sk_eq_dec (inl s) (talg_sks A));
      reflexivity.
  Qed.

End Tab.

Lemma assoc_lookup_map {K X Y : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (g : X -> Y) (k : K) (l : list (K * X)) :
  Spec.base_term_type.assoc_lookup dK k (map (fun vc => (fst vc, g (snd vc))) l)
  = option_map g (Spec.base_term_type.assoc_lookup dK k l).
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [reflexivity|].
  destruct (dK k k0); [reflexivity | exact IH].
Qed.

Lemma ev_map_sim
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A A' B B' : Type}
    (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (f' : A' -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B')
    (ra : A -> A') (rb : B -> B') (l : list A) (bs : list B) :
  (forall a b, In a l -> f a = Spec.eval_inst.ev_ok b ->
     f' (ra a) = Spec.eval_inst.ev_ok (rb b)) ->
  Spec.eval_inst.ev_map f l = Spec.eval_inst.ev_ok bs ->
  Spec.eval_inst.ev_map f' (map ra l) = Spec.eval_inst.ev_ok (map rb bs).
Proof.
  revert bs; induction l as [|a l IH]; intros bs H E; simpl in *.
  - injection E as <-. reflexivity.
  - destruct (f a) as [b|w] eqn:Ef; [|discriminate].
    destruct (Spec.eval_inst.ev_map f l) as [bs'|w] eqn:Em; [|discriminate].
    injection E as <-.
    rewrite (H a b (or_introl eq_refl) Ef).
    rewrite (IH bs' (fun a0 b0 Hin => H a0 b0 (or_intror Hin)) eq_refl).
    reflexivity.
Qed.

(* keys of a finished ev_map *)
Lemma ev_map_keys
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B K : Type}
    (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (K * B))
    (l : list A) (key : A -> K) (bs : list (K * B)) :
  (forall a b, f a = Spec.eval_inst.ev_ok b -> fst b = key a) ->
  Spec.eval_inst.ev_map f l = Spec.eval_inst.ev_ok bs ->
  map fst bs = map key l.
Proof.
  revert bs; induction l as [|a l IH]; intros bs H E; simpl in *.
  - injection E as <-. reflexivity.
  - destruct (f a) as [b|w] eqn:Ef; [|discriminate].
    destruct (Spec.eval_inst.ev_map f l) as [bs'|w] eqn:Em; [|discriminate].
    injection E as <-. simpl. rewrite (H a b Ef). f_equal. apply IH; [exact H | reflexivity].
Qed.

Lemma ev_map_length
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) (bs : list B) :
  Spec.eval_inst.ev_map f l = Spec.eval_inst.ev_ok bs -> length bs = length l.
Proof.
  revert bs; induction l as [|a l IH]; intros bs E; simpl in *.
  - injection E as <-. reflexivity.
  - destruct (f a) as [b|w]; [|discriminate].
    destruct (Spec.eval_inst.ev_map f l) as [bs'|w] eqn:Em; [|discriminate].
    injection E as <-. simpl. f_equal. apply IH; reflexivity.
Qed.

Lemma ev_map_in
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) (bs : list B) (a : A) (b : B) :
  Spec.eval_inst.ev_map f l = Spec.eval_inst.ev_ok bs ->
  In (a, b) (combine l bs) -> f a = Spec.eval_inst.ev_ok b.
Proof.
  revert bs; induction l as [|a0 l IH]; intros bs E Hin; simpl in *.
  - destruct Hin.
  - destruct (f a0) as [b0|w] eqn:Ef; [|discriminate].
    destruct (Spec.eval_inst.ev_map f l) as [bs'|w] eqn:Em; [|discriminate].
    injection E as <-. simpl in Hin. destruct Hin as [H|H].
    + injection H as <- <-. exact Ef.
    + eapply IH; [reflexivity | exact H].
Qed.

Lemma ev_map_out_in
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) (bs : list B) (b : B) :
  Spec.eval_inst.ev_map f l = Spec.eval_inst.ev_ok bs -> In b bs ->
  exists a, In a l /\ f a = Spec.eval_inst.ev_ok b.
Proof.
  revert bs; induction l as [|a0 l IH]; intros bs E Hin; simpl in *.
  - injection E as <-. destruct Hin.
  - destruct (f a0) as [b0|w] eqn:Ef; [|discriminate].
    destruct (Spec.eval_inst.ev_map f l) as [bs'|w] eqn:Em; [|discriminate].
    injection E as <-. simpl in Hin. destruct Hin as [H|H].
    + subst b0. exists a0. split; [left; reflexivity | exact Ef].
    + destruct (IH bs' eq_refl H) as [a [Ha Hf]].
      exists a. split; [right; exact Ha | exact Hf].
Qed.

(* ================================================================== *)
(* The simulation: a run on the renamed input is the first run's, with *)
(* every row id renamed (rows by frow, type-algebra terms by           *)
(* eii_ttm_ren). Each lemma goes one way only: if the first run        *)
(* finishes with a, the second finishes with the renamed a.            *)
(* ================================================================== *)

Section Sim.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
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
  Variable p : nat -> nat.
  Variable Hp : eii_injective p.

  Local Abbreviation ids := (fun s : Sk => s).
  Local Abbreviation run A :=
    (Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A).
  Local Abbreviation cell := (Spec.eval_inst.eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation row := (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation tables := (sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att1 Obj).
  Local Abbreviation qtm := (Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation ok := Spec.eval_inst.ev_ok.

  Local Abbreviation ev_cell :=
    (Spec.eval_inst.ev_cell V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec).
  Local Abbreviation ev_cell_row :=
    (Spec.eval_inst.ev_cell_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec).
  Local Abbreviation ev_repr :=
    (Spec.eval_inst.ev_repr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ev_reprT :=
    (Spec.eval_inst.ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ev_intoY :=
    (Spec.eval_inst.ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec).
  Local Abbreviation ev_trans1 :=
    (Spec.eval_inst.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec).
  Local Abbreviation ev_trans1x :=
    (Spec.eval_inst.ev_trans1x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec).
  Local Abbreviation ev_trans2 :=
    (Spec.eval_inst.ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec).

  Definition crow (c : cell) : cell :=
    match c with inl n => inl (p n) | inr t => inr t end.

  Definition frow (r : row) : row :=
    Spec.eval_inst.mk_eval_row (Spec.eval_inst.er_en r)
      (map (fun vc => (fst vc, crow (snd vc))) (Spec.eval_inst.er_cells r)).

  Lemma cell_sim (r : row) (x : V) (c : cell) :
    ev_cell r x = ok c -> ev_cell (frow r) x = ok (crow c).
  Proof.
    unfold Spec.eval_inst.ev_cell, frow; simpl.
    rewrite assoc_lookup_map.
    destruct (Spec.base_term_type.assoc_lookup V_eq_dec x
                (Spec.eval_inst.er_cells r)) as [c0|]; simpl;
      [|discriminate].
    intros H; injection H as <-. reflexivity.
  Qed.

  Lemma cell_row_sim (r : row) (x : V) (n : nat) :
    ev_cell_row r x = ok n -> ev_cell_row (frow r) x = ok (p n).
  Proof.
    unfold Spec.eval_inst.ev_cell_row. intros H.
    apply ev_bind_ok_inv in H as [c [Hc Hk]].
    destruct c as [n'|u]; [|discriminate]. injection Hk as <-.
    rewrite (cell_sim _ _ _ Hc). reflexivity.
  Qed.

  Lemma repr_sim (T : tables) (n : nat) (u : tm) :
    ev_repr T n = ok u ->
    ev_repr (eii_tables_ren p ids T) (p n) = ok u.
  Proof.
    unfold Spec.eval_inst.ev_repr. rewrite sat_repr_ren by exact Hp.
    destruct (sat_repr T n) as [t|]; simpl; [intros H; exact H | discriminate].
  Qed.

  Lemma trans1_sim (T : tables) (r : row) (done : list V) (t : qtm) :
    forall o, ev_trans1 T r done t = ok o ->
    ev_trans1 (eii_tables_ren p ids T) (frow r) done t = ok o.
  Proof.
    revert t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 V V Obj _ _ _ _ _ _ _ _).
    - intros x o H; simpl in H; discriminate.
    - intros f args IH o H. cbn [Spec.eval_inst.ev_trans1] in H |- *.
      apply ev_bind_ok_inv in H as [os [Hgo Hk]].
      match goal with |- Spec.eval_inst.ev_bind ?G _ = _ =>
        assert (Hg : G = ok os) end.
      { clear Hk. revert os Hgo. induction IH as [|u us Hu Hus IHus];
          intros os Hgo; cbn in Hgo |- *; [exact Hgo|].
        apply ev_bind_ok_inv in Hgo as [ou [Hu1 Hrest]].
        rewrite (Hu ou Hu1). simpl.
        destruct ou as [u'|]; [|exact Hrest].
        apply ev_bind_ok_inv in Hrest as [o' [Hgo2 Hk2]].
        rewrite (IHus _ Hgo2). exact Hk2. }
      rewrite Hg. exact Hk.
    - intros a arg IH o H. cbn [Spec.eval_inst.ev_trans1] in H |- *.
      apply ev_bind_ok_inv in H as [ou [Hu Hk]].
      rewrite (IH ou Hu). exact Hk.
    - intros k arg IH o H. cbn [Spec.eval_inst.ev_trans1] in H |- *.
      apply ev_bind_ok_inv in H as [ou [Hu Hk]].
      rewrite (IH ou Hu). exact Hk.
    - intros x o H. cbn [Spec.eval_inst.ev_trans1] in H |- *.
      destruct (Spec.eval_inst.ev_mem V V_eq_dec x done); [|exact H].
      apply ev_bind_ok_inv in H as [n [Hn Hk]].
      rewrite (cell_row_sim _ _ _ Hn). cbn [Spec.eval_inst.ev_bind].
      apply ev_bind_ok_inv in Hk as [u [Hu Hk]].
      rewrite (repr_sim _ _ _ Hu). exact Hk.
    - intros x o H. cbn [Spec.eval_inst.ev_trans1] in H |- *.
      destruct (Spec.eval_inst.ev_mem V V_eq_dec x done); [|exact H].
      apply ev_bind_ok_inv in H as [c [Hc Hk]].
      rewrite (cell_sim _ _ _ Hc).
      destruct c as [n|u]; [discriminate|]. exact Hk.
    - intros o ty o' H. exact H.
  Qed.

  Lemma of_option_ok_inv {A : Type} (o : option A) (w : Spec.eval_inst.eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) (a : A) :
    Spec.eval_inst.ev_of_option o w = ok a -> o = Some a.
  Proof. destruct o; simpl; [intros H; injection H as <-; reflexivity | discriminate]. Qed.

  Lemma trans1x_sim (T : tables) (r : row) (t : qtm) :
    forall u, ev_trans1x T r t = ok u ->
    ev_trans1x (eii_tables_ren p ids T) (frow r) t = ok u.
  Proof.
    revert t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 V V Obj _ _ _ _ _ _ _ _).
    - intros x u H; exact H.
    - intros f args IH u H. cbn [Spec.eval_inst.ev_trans1x] in H |- *.
      apply ev_bind_ok_inv in H as [os [Hgo Hk]].
      match goal with |- Spec.eval_inst.ev_bind ?G _ = _ =>
        assert (Hg : G = ok os) end.
      { clear Hk. revert os Hgo. induction IH as [|w us Hu Hus IHus];
          intros os Hgo; cbn in Hgo |- *; [exact Hgo|].
        apply ev_bind_ok_inv in Hgo as [ou [Hu1 Hrest]].
        rewrite (Hu ou Hu1). simpl.
        apply ev_bind_ok_inv in Hrest as [o' [Hgo2 Hk2]].
        rewrite (IHus _ Hgo2). exact Hk2. }
      rewrite Hg. exact Hk.
    - intros a arg IH u H. cbn [Spec.eval_inst.ev_trans1x] in H |- *.
      apply ev_bind_ok_inv in H as [ou [Hu Hk]].
      rewrite (IH ou Hu). exact Hk.
    - intros k arg IH u H. cbn [Spec.eval_inst.ev_trans1x] in H |- *.
      apply ev_bind_ok_inv in H as [ou [Hu Hk]].
      rewrite (IH ou Hu). exact Hk.
    - intros x u H. cbn [Spec.eval_inst.ev_trans1x] in H |- *.
      apply ev_bind_ok_inv in H as [n [Hn Hk]].
      rewrite (cell_row_sim _ _ _ Hn). simpl.
      unfold Spec.eval_inst.ev_repr in Hk |- *.
      rewrite sat_repr_ren by exact Hp.
      destruct (sat_repr T n) as [t|]; simpl in Hk |- *; [exact Hk | discriminate].
    - intros x u H. cbn [Spec.eval_inst.ev_trans1x] in H |- *.
      apply ev_bind_ok_inv in H as [c [Hc Hk]].
      rewrite (cell_sim _ _ _ Hc).
      destruct c as [n|w]; [discriminate|]. exact Hk.
    - intros o ty u H. exact H.
  Qed.

  Lemma reprT_sim (T : tables) (y : ttm) :
    forall u, ev_reprT T y = ok u ->
    ev_reprT (eii_tables_ren p ids T) (eii_ttm_ren p ids y) = ok u.
  Proof.
    revert y.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att1) Obj _ _ _ _ _ _ _ _).
    - intros x u H; simpl in H; discriminate.
    - intros f args IH u H. unfold eii_ttm_ren. rewrite ce_term_map_sym.
      cbn [Spec.eval_inst.ev_reprT] in H |- *.
      apply ev_bind_ok_inv in H as [os [Hgo Hk]].
      match goal with |- Spec.eval_inst.ev_bind ?G _ = _ =>
        assert (Hg : G = ok os) end.
      { clear Hk. revert os Hgo. induction IH as [|w us Hu Hus IHus];
          intros os Hgo; cbn in Hgo |- *; [exact Hgo|].
        apply ev_bind_ok_inv in Hgo as [ou [Hu1 Hrest]].
        unfold eii_ttm_ren in Hu. rewrite (Hu ou Hu1). simpl.
        apply ev_bind_ok_inv in Hrest as [o' [Hgo2 Hk2]].
        rewrite (IHus _ Hgo2). exact Hk2. }
      rewrite Hg. exact Hk.
    - intros a; destruct a.
    - intros a; destruct a.
    - intros a; destruct a.
    - intros s u H. destruct s as [s|[x a]].
      + exact H.
      + cbn [Spec.eval_inst.ev_reprT] in H.
        apply ev_bind_ok_inv in H as [r [Hr Hk]].
        unfold eii_ttm_ren; simpl.
        rewrite (repr_sim _ _ _ Hr). exact Hk.
    - intros o ty u H. exact H.
  Qed.

  Lemma intoY_sim (T : tables) (A : ta) (t : tm) :
    forall y, ev_intoY T A t = ok y ->
    ev_intoY (eii_tables_ren p ids T) (eii_talg_ren p ids A) t
    = ok (eii_ttm_ren p ids y).
  Proof.
    revert t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj _ _ _ _ _ _ _ _).
    - intros x y H; simpl in H |- *. injection H as <-. reflexivity.
    - intros f args IH y H. cbn [Spec.eval_inst.ev_intoY] in H |- *.
      apply ev_bind_ok_inv in H as [os [Hgo Hk]].
      match goal with |- Spec.eval_inst.ev_bind ?G _ = _ =>
        assert (Hg : G = ok (map (eii_ttm_ren p ids) os)) end.
      { clear Hk. revert os Hgo. induction IH as [|w us Hu Hus IHus];
          intros os Hgo; cbn in Hgo |- *; [injection Hgo as <-; reflexivity|].
        apply ev_bind_ok_inv in Hgo as [ou [Hu1 Hrest]].
        rewrite (Hu ou Hu1). simpl.
        apply ev_bind_ok_inv in Hrest as [o' [Hgo2 Hk2]].
        rewrite (IHus _ Hgo2). simpl. injection Hk2 as <-. reflexivity. }
      rewrite Hg. simpl. injection Hk as <-.
      unfold eii_ttm_ren. rewrite ce_term_map_sym. reflexivity.
    - intros a arg IH y H. cbn [Spec.eval_inst.ev_intoY] in H |- *.
      apply ev_bind_ok_inv in H as [x [Hx Hk]].
      apply of_option_ok_inv in Hx. apply of_option_ok_inv in Hk.
      rewrite talg_nf_ren by exact Hp. rewrite Hx. simpl.
      rewrite talg_att_value_ren by exact Hp. rewrite Hk. reflexivity.
    - intros k arg IH y H. cbn in H. discriminate.
    - intros g y H. cbn in H. discriminate.
    - intros s y H. cbn [Spec.eval_inst.ev_intoY] in H |- *.
      apply of_option_ok_inv in H.
      rewrite talg_sk_value_ren by exact Hp. rewrite H. reflexivity.
    - intros o ty y H. simpl in H |- *. injection H as <-. reflexivity.
  Qed.

  Local Abbreviation qfn := (question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation blk := (Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation qeq := (Spec.rel_query.q_eq V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation qry :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation ev_where :=
    (Spec.eval_inst.ev_where V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec).
  Local Abbreviation ev_extend :=
    (Spec.eval_inst.ev_extend V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec En1_eq_dec).
  Local Abbreviation ev_loop :=
    (Spec.eval_inst.ev_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec En1_eq_dec).
  Local Abbreviation ev_block :=
    (Spec.eval_inst.ev_block V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec En1_eq_dec).
  Local Abbreviation ev_ens :=
    (Spec.eval_inst.ev_ens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec En1_eq_dec En2_eq_dec).

  Lemma trans2_sim (T : tables) (A : ta) (r : row) (t : qtm) :
    forall c, ev_trans2 T A r t = ok c ->
    ev_trans2 (eii_tables_ren p ids T) (eii_talg_ren p ids A) (frow r) t
    = ok (crow c).
  Proof.
    revert t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 V V Obj _ _ _ _ _ _ _ _).
    - intros x c H; simpl in H; discriminate.
    - intros f args IH c H. cbn [Spec.eval_inst.ev_trans2] in H |- *.
      remember (t_sym f args) as t0 eqn:Et0 in *. clear Et0.
      apply ev_bind_ok_inv in H as [os [Hgo Hk]].
      match goal with |- Spec.eval_inst.ev_bind ?G _ = _ =>
        assert (Hg : G = ok os) end.
      { clear Hk. revert os Hgo. induction IH as [|w us Hu Hus IHus];
          intros os Hgo; cbn in Hgo |- *; [exact Hgo|].
        apply ev_bind_ok_inv in Hgo as [cu [Hu1 Hrest]].
        destruct cu as [n|u']; [discriminate|].
        rewrite (Hu _ Hu1). cbn.
        apply ev_bind_ok_inv in Hrest as [o' [Hgo2 Hk2]].
        rewrite (IHus _ Hgo2). exact Hk2. }
      rewrite Hg. cbn [Spec.eval_inst.ev_bind]. cbn in Hk. injection Hk as <-. reflexivity.
    - intros a arg IH c H. cbn [Spec.eval_inst.ev_trans2] in H |- *.
      apply ev_bind_ok_inv in H as [c0 [Hc0 Hk]].
      rewrite (IH _ Hc0). cbn [Spec.eval_inst.ev_bind].
      destruct c0 as [n|u]; [|discriminate].
      cbn [crow].
      apply ev_bind_ok_inv in Hk as [y [Hy Hk]].
      apply of_option_ok_inv in Hy.
      rewrite talg_att_value_ren by exact Hp. rewrite Hy. cbn.
      apply ev_bind_ok_inv in Hk as [u [Hu Hk]].
      rewrite (reprT_sim _ _ _ Hu). cbn in Hk |- *. injection Hk as <-. reflexivity.
    - intros k arg IH c H. cbn [Spec.eval_inst.ev_trans2] in H |- *.
      apply ev_bind_ok_inv in H as [c0 [Hc0 Hk]].
      rewrite (IH _ Hc0). cbn [Spec.eval_inst.ev_bind].
      destruct c0 as [n|u]; [|discriminate].
      cbn [crow].
      apply ev_bind_ok_inv in Hk as [m [Hm Hk]].
      apply of_option_ok_inv in Hm.
      rewrite sat_fk_ren by exact Hp. rewrite Hm. cbn.
      cbn in Hk. injection Hk as <-. reflexivity.
    - intros x c H. exact (cell_sim _ _ _ H).
    - intros x c H. exact (cell_sim _ _ _ H).
    - intros o ty c H. simpl in H |- *. injection H as <-. reflexivity.
  Qed.

  Lemma where_sim (T : tables) (q : qfn) (r : row) (done : list V) (eqs : list qeq) :
    forall b, ev_where T q r done eqs = ok b ->
    ev_where (eii_tables_ren p ids T) q (frow r) done eqs = ok b.
  Proof.
    induction eqs as [|e es IH]; intros b H; cbn [Spec.eval_inst.ev_where] in H |- *;
      [exact H|].
    apply ev_bind_ok_inv in H as [ol [Hl H]].
    apply ev_bind_ok_inv in H as [orr [Hr H]].
    rewrite (trans1_sim _ _ _ _ _ Hl). cbn [Spec.eval_inst.ev_bind].
    rewrite (trans1_sim _ _ _ _ _ Hr). cbn [Spec.eval_inst.ev_bind].
    destruct ol as [l|]; [|exact H].
    destruct orr as [rr|]; [|exact H].
    destruct (q [] l rr); [apply IH, H | exact H | exact H].
  Qed.

  Lemma extend_sim (T : tables) (q : qfn) (b : blk) (done : list V) (v : V)
      (en : En1) (tuples : list row) :
    forall ts, ev_extend T q b done v en tuples = ok ts ->
    ev_extend (eii_tables_ren p ids T) q b done v en (map frow tuples)
    = ok (map frow ts).
  Proof.
    unfold Spec.eval_inst.ev_extend. intros ts H.
    apply ev_bind_ok_inv in H as [ls [Hm Hk]].
    injection Hk as <-.
    erewrite (ev_map_sim _ _ frow (map frow) tuples ls); [|..|exact Hm].
    - cbn [Spec.eval_inst.ev_bind]. f_equal. apply concat_map_map.
    - intros tuple b0 Hin Hf.
      apply ev_bind_ok_inv in Hf as [ls1 [Hm1 Hk1]].
      injection Hk1 as <-.
      rewrite sat_en_ren by exact Hp.
      erewrite (ev_map_sim _ _ p (map frow) (sat_en En1_eq_dec T en) ls1);
        [|..|exact Hm1].
      + cbn [Spec.eval_inst.ev_bind]. f_equal. apply concat_map_map.
      + intros x b1 Hinx Hg.
        apply ev_bind_ok_inv in Hg as [keep [Hw Hk2]].
        injection Hk2 as <-.
        change (Spec.eval_inst.mk_eval_row (Spec.eval_inst.er_en (frow tuple))
                  ((v, inl (p x)) :: Spec.eval_inst.er_cells (frow tuple)))
          with (frow (Spec.eval_inst.mk_eval_row (Spec.eval_inst.er_en tuple)
                  ((v, inl x) :: Spec.eval_inst.er_cells tuple))).
        rewrite (where_sim _ _ _ _ _ _ Hw). cbn [Spec.eval_inst.ev_bind].
        destruct keep; reflexivity.
  Qed.

  Local Abbreviation eval_fk :=
    (Spec.eval_inst.eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec).
  Local Abbreviation eval_att :=
    (Spec.eval_inst.eval_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).

  Lemma loop_sim (T : tables) (q : qfn) (b : blk)
      (plan : list (V * (En1 + Ty))) :
    forall (done : list V) (tuples ts : list row),
    ev_loop T q b plan done tuples = ok ts ->
    ev_loop (eii_tables_ren p ids T) q b plan done (map frow tuples)
    = ok (map frow ts).
  Proof.
    induction plan as [|[v s] plan IH]; intros done tuples ts H;
      cbn [Spec.eval_inst.ev_loop] in H |- *.
    - injection H as <-. reflexivity.
    - destruct s as [en|ty]; [|discriminate].
      apply ev_bind_ok_inv in H as [ts1 [He Hk]].
      rewrite (extend_sim _ _ _ _ _ _ _ _ He). cbn [Spec.eval_inst.ev_bind].
      apply IH, Hk.
  Qed.

  Lemma block_sim (T : tables) (q : qfn) (e : En2) (b : blk) (pr : list V * list row) :
    ev_block T q e b = ok pr ->
    ev_block (eii_tables_ren p ids T) q e b = ok (fst pr, map frow (snd pr)).
  Proof.
    unfold Spec.eval_inst.ev_block.
    destruct (Spec.eval_inst.ev_first_type_var V Ty Sym En1 Fk1 Att1 Obj b)
      as [[x ty]|]; [discriminate|].
    intros H. apply ev_bind_ok_inv in H as [rs [Hl Hk]]. injection Hk as <-.
    pose proof (loop_sim T q b (Spec.rel_query.qb_from b) [] _ rs Hl) as Hs.
    change (map frow [Spec.eval_inst.mk_eval_row e []])
      with [(Spec.eval_inst.mk_eval_row e [] : row)] in Hs.
    rewrite Hs. reflexivity.
  Qed.

  Lemma ens_sim (Q : qry) (T : tables) (q : qfn) ens :
    ev_ens Q T q = ok ens ->
    ev_ens Q (eii_tables_ren p ids T) q
    = ok (map (fun er => (fst er, (fst (snd er), map frow (snd (snd er))))) ens).
  Proof.
    unfold Spec.eval_inst.ev_ens. intros H.
    rewrite <- (map_id (Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q))).
    eapply ev_map_sim; [|exact H].
    intros e b0 _ Hf.
    apply ev_bind_ok_inv in Hf as [bk [Hb Hf]].
    apply ev_bind_ok_inv in Hf as [pr [Hpr Hf]]. injection Hf as <-.
    rewrite Hb. cbn [Spec.eval_inst.ev_bind].
    rewrite (block_sim _ _ _ _ _ Hpr). reflexivity.
  Qed.

  Lemma eval_fk_sim (Q : qry) (T : tables) (A : ta) (k : Fk2) (r r' : row) :
    eval_fk Q T A k r = ok r' ->
    eval_fk Q (eii_tables_ren p ids T) (eii_talg_ren p ids A) k (frow r)
    = ok (frow r').
  Proof.
    unfold Spec.eval_inst.eval_fk.
    destruct (Spec.rel_query.q_fk_transform En2_eq_dec Fk2_eq_dec Q k) as [t|m];
      [|discriminate].
    intros H.
    apply ev_bind_ok_inv in H as [ends [He H]]. rewrite He.
    cbn [Spec.eval_inst.ev_bind].
    apply ev_bind_ok_inv in H as [b2 [Hb H]]. rewrite Hb.
    cbn [Spec.eval_inst.ev_bind].
    apply ev_bind_ok_inv in H as [cells [Hm H]]. injection H as <-.
    rewrite <- (map_id (map fst (Spec.rel_query.qb_from b2))).
    erewrite (ev_map_sim _ _ (fun v : V => v)
      (fun pr : V * cell => (fst pr, crow (snd pr))) _ cells); [|..|exact Hm].
    - cbn [Spec.eval_inst.ev_bind]. unfold frow. cbn. rewrite map_rev. reflexivity.
    - intros v c0 _ Hf. cbv beta zeta in Hf |- *.
      apply ev_bind_ok_inv in Hf as [u [Hu Hf]].
      apply ev_bind_ok_inv in Hf as [c [Hc Hf]]. injection Hf as <-.
      rewrite Hu. cbn [Spec.eval_inst.ev_bind].
      rewrite (trans2_sim _ _ _ _ _ Hc). reflexivity.
  Qed.

  Lemma eval_att_sim (Q : qry) (T : tables) (A : ta) (a : Att2) (r : row) (w : ttm) :
    eval_att Q T A a r = ok w ->
    eval_att Q (eii_tables_ren p ids T) (eii_talg_ren p ids A) a (frow r)
    = ok (eii_ttm_ren p ids w).
  Proof.
    unfold Spec.eval_inst.eval_att. intros H.
    apply ev_bind_ok_inv in H as [ret [Hr H]]. rewrite Hr.
    cbn [Spec.eval_inst.ev_bind].
    apply ev_bind_ok_inv in H as [x [Hx H]]. rewrite Hx.
    cbn [Spec.eval_inst.ev_bind].
    apply ev_bind_ok_inv in H as [l [Hl H]].
    rewrite (trans1x_sim _ _ _ _ Hl). cbn [Spec.eval_inst.ev_bind].
    exact (intoY_sim _ _ _ _ H).
  Qed.

  Definition ren_ens (l : list (En2 * (list V * list row)))
      : list (En2 * (list V * list row)) :=
    map (fun er => (fst er, (fst (snd er), map frow (snd (snd er))))) l.
  Definition ren_fks (l : list (row * list (Fk2 * row)))
      : list (row * list (Fk2 * row)) :=
    map (fun pr => (frow (fst pr),
                    map (fun kv => (fst kv, frow (snd kv))) (snd pr))) l.
  Definition ren_atts (l : list (row * list (Att2 * ttm)))
      : list (row * list (Att2 * ttm)) :=
    map (fun pr => (frow (fst pr),
                    map (fun kv => (fst kv, eii_ttm_ren p ids (snd kv))) (snd pr))) l.

  Lemma inst_sim (Q : qry) (T : tables) (A : ta) (q : qfn) o1 :
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ok o1 ->
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q
      (eii_tables_ren p ids T) (eii_talg_ren p ids A) q
    = ok (Spec.eval_inst.mk_eval_out (ren_ens (Spec.eval_inst.evo_ens o1))
            (ren_fks (Spec.eval_inst.evo_fks o1))
            (ren_atts (Spec.eval_inst.evo_atts o1))
            (eii_talg_ren p ids A)).
  Proof.
    intros H. unfold Spec.eval_inst.eval_inst in H |- *. cbv zeta in H |- *.
    apply ev_bind_ok_inv in H as [ens [He H]].
    apply ev_bind_ok_inv in H as [fks [Hf H]].
    apply ev_bind_ok_inv in H as [atts [Ha H]].
    injection H as <-.
    cbn [Spec.eval_inst.evo_ens Spec.eval_inst.evo_fks Spec.eval_inst.evo_atts].
    assert (Hrows : concat (map (fun p0 : En2 * (list V * list row) => snd (snd p0))
                              (ren_ens ens))
                    = map frow (concat (map (fun p0 : En2 * (list V * list row)
                                               => snd (snd p0)) ens))).
    { unfold ren_ens. rewrite map_map. cbn. rewrite <- concat_map_map.
      rewrite map_map. reflexivity. }
    rewrite (ens_sim _ _ _ _ He) .
    change (map (fun er => (fst er, (fst (snd er), map frow (snd (snd er))))) ens)
      with (ren_ens ens).
    cbn [Spec.eval_inst.ev_bind]. cbv zeta. rewrite Hrows.
    match goal with |- context [Spec.eval_inst.ev_map ?F (map frow ?L)] =>
      let Hs := fresh "Hs" in
      assert (Hs : Spec.eval_inst.ev_map F (map frow L)
        = ok (map (fun kvs => map (fun kv => (fst kv, frow (snd kv))) kvs) fks));
      [ eapply ev_map_sim; [|exact Hf];
        intros r b0 _ Hg;
        change (Spec.eval_inst.er_en (frow r)) with (Spec.eval_inst.er_en r);
        match goal with |- Spec.eval_inst.ev_map ?G ?L2 = _ =>
          rewrite <- (map_id L2);
          eapply ev_map_sim; [|exact Hg] end;
        intros k y _ Hk;
        apply ev_bind_ok_inv in Hk as [r1 [Hr1 Hk]]; injection Hk as <-;
        rewrite (eval_fk_sim _ _ _ _ _ _ Hr1); reflexivity
      | rewrite Hs; clear Hs ]
    end.
    cbn [Spec.eval_inst.ev_bind].
    match goal with |- context [Spec.eval_inst.ev_map ?F (map frow ?L)] =>
      let Hs := fresh "Hs" in
      assert (Hs : Spec.eval_inst.ev_map F (map frow L)
        = ok (map (fun kvs => map (fun kv => (fst kv, eii_ttm_ren p ids (snd kv))) kvs) atts));
      [ eapply ev_map_sim; [|exact Ha];
        intros r b0 _ Hg;
        change (Spec.eval_inst.er_en (frow r)) with (Spec.eval_inst.er_en r);
        match goal with |- Spec.eval_inst.ev_map ?G ?L2 = _ =>
          rewrite <- (map_id L2);
          eapply ev_map_sim; [|exact Hg] end;
        intros k y _ Hk;
        apply ev_bind_ok_inv in Hk as [r1 [Hr1 Hk]]; injection Hk as <-;
        rewrite (eval_att_sim _ _ _ _ _ _ Hr1); reflexivity
      | rewrite Hs; clear Hs ]
    end.
    cbn [Spec.eval_inst.ev_bind].
    rewrite !combine_map2. reflexivity.
  Qed.

  Local Abbreviation eqb :=
    (Spec.eval_inst.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj V_eq_dec Ty_eq_dec
       Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma eqb_p_nat (n m : nat) : Nat.eqb (p n) (p m) = Nat.eqb n m.
  Proof.
    destruct (Nat.eqb n m) eqn:E.
    - apply Nat.eqb_eq in E. subst. apply Nat.eqb_refl.
    - apply Nat.eqb_neq in E. apply Nat.eqb_neq. intro H; apply E; apply Hp; exact H.
  Qed.

  Lemma eqb_frow (a b : row) : eqb (frow a) (frow b) = eqb a b.
  Proof.
    destruct a as [ea la], b as [eb lb].
    unfold Spec.eval_inst.eval_row_eqb, frow.
    cbn [Spec.eval_inst.er_en Spec.eval_inst.er_cells].
    f_equal. revert lb; induction la as [|[v c] la IH]; intros [|[w d] lb];
      cbn [map]; try reflexivity.
    cbn [Spec.eval_inst.eval_cells_eqb fst snd]. rewrite IH.
    destruct c as [n|t], d as [m|u]; cbn [crow Spec.eval_inst.eval_cell_eqb];
      try rewrite eqb_p_nat; reflexivity.
  Qed.

  Lemma eqb_refl (r : row) : eqb r r = true.
  Proof.
    destruct r as [e l]. unfold Spec.eval_inst.eval_row_eqb.
    cbn [Spec.eval_inst.er_en Spec.eval_inst.er_cells].
    destruct (En2_eq_dec e e) as [_|n]; [|exfalso; apply n; reflexivity].
    cbn [andb].
    induction l as [|[v c] l IH]; [reflexivity|].
    cbn [Spec.eval_inst.eval_cells_eqb fst snd].
    destruct (V_eq_dec v v) as [_|n]; [|exfalso; apply n; reflexivity].
    cbn [andb]. rewrite IH. rewrite andb_true_r.
    destruct c as [n|t]; cbn [Spec.eval_inst.eval_cell_eqb].
    - apply Nat.eqb_refl.
    - pose proof (Proofs.base_term.term_eqb_correct_proof V Ty Sym Fk1 Att1 Gen Sk
        Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec t t) as [_ H].
      exact (H eq_refl).
  Qed.

  Lemma eqb_true (a b : row) : eqb a b = true -> a = b.
  Proof.
    destruct a as [ea la], b as [eb lb].
    unfold Spec.eval_inst.eval_row_eqb.
    cbn [Spec.eval_inst.er_en Spec.eval_inst.er_cells].
    intros H. apply andb_prop in H as [H1 H2].
    destruct (En2_eq_dec ea eb) as [e|n]; [subst eb|discriminate].
    f_equal. revert lb H2; induction la as [|[v c] la IH]; intros [|[w d] lb] H;
      cbn [Spec.eval_inst.eval_cells_eqb] in H; try discriminate; [reflexivity|].
    apply andb_prop in H as [H H3]. apply andb_prop in H as [H4 H5].
    destruct (V_eq_dec v w) as [e|n]; [subst w|discriminate].
    f_equal. f_equal.
    - destruct c as [n|t], d as [m|u]; cbn [Spec.eval_inst.eval_cell_eqb] in H5;
        try discriminate.
      + apply Nat.eqb_eq in H5. subst. reflexivity.
      + pose proof (Proofs.base_term.term_eqb_correct_proof V Ty Sym Fk1 Att1 Gen Sk
          Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec t u) as [HH _].
        rewrite (HH H5). reflexivity.
    - exact (IH lb H3).
  Qed.

  Lemma frow_inj (a b : row) : frow a = frow b -> a = b.
  Proof.
    intros H. apply eqb_true. rewrite <- eqb_frow, H. apply eqb_refl.
  Qed.

  Lemma combine_in {A B : Type} (l : list A) (m : list B) (x : A) :
    length m = length l -> In x l -> exists v, In (x, v) (combine l m).
  Proof.
    revert m; induction l as [|a l IH]; intros [|b m] Hl Hin; simpl in *;
      try discriminate; [destruct Hin|].
    destruct Hin as [<-|Hin].
    - exists b. left. reflexivity.
    - destruct (IH m (Nat.succ_inj _ _ Hl) Hin) as [v Hv]. exists v. right. exact Hv.
  Qed.

  Lemma combine_lookup {K Z : Type}
      (g : row -> run (list (K * Z))) (rows : list row)
      (ys : list (list (K * Z))) (x : row) :
    Spec.eval_inst.ev_map g rows = ok ys -> In x rows ->
    exists v, Spec.eval_id_law.eil_row_lookup eqb x (combine rows ys) = Some v
              /\ g x = ok v.
  Proof.
    intros Hm Hin.
    destruct (combine_in rows ys x (ev_map_length _ _ _ Hm) Hin) as [v0 Hv0].
    destruct (eil_row_lookup_exists eqb x (combine rows ys) x v0 Hv0 (eqb_refl x))
      as [r' [v' [Hin' [Heq Hl]]]].
    apply eqb_true in Heq. subst r'. exists v'.
    split; [exact Hl | exact (ev_map_in _ _ _ _ _ Hm Hin')].
  Qed.

  Lemma lookup_pair {K Z Z' : Type}
      (dK : forall x y : K, {x = y} + {x <> y}) (g : Z -> Z')
      (rows : list row) (ys : list (list (K * Z)))
      (gf : row -> run (list (K * Z))) (x : row) (k : K) :
    Spec.eval_inst.ev_map gf rows = ok ys -> In x rows ->
    (forall v, gf x = ok v -> exists z, key_lookup dK k v = Some z) ->
    exists z,
      (match Spec.eval_id_law.eil_row_lookup eqb x (combine rows ys) with
       | Some l => key_lookup dK k l | None => None end) = Some z
      /\ (match Spec.eval_id_law.eil_row_lookup eqb (frow x)
                   (map (fun pr => (frow (fst pr),
                          map (fun kv => (fst kv, g (snd kv))) (snd pr)))
                        (combine rows ys)) with
          | Some l => key_lookup dK k l | None => None end) = Some (g z).
  Proof.
    intros Hm Hin Hex.
    destruct (combine_lookup gf rows ys x Hm Hin) as [v [Hl Hg]].
    destruct (Hex v Hg) as [z Hz]. exists z. split.
    - rewrite Hl. exact Hz.
    - pose proof (eil_row_lookup_map eqb eqb frow
        (fun l => map (fun kv => (fst kv, g (snd kv))) l) eqb_frow x
        (combine rows ys)) as E.
      cbv beta in E. rewrite E. rewrite Hl. cbn [option_map].
      pose proof (key_lookup_map dK dK (fun k0 => k0) g (fun i j H => H) k v) as E2.
      cbv beta in E2. rewrite E2. rewrite Hz. reflexivity.
  Qed.

  Lemma extend_en (T : tables) (q : qfn) (b : blk) (done : list V) (v : V)
      (en : En1) (tuples ts : list row) (e : En2) :
    (forall t, In t tuples -> Spec.eval_inst.er_en t = e) ->
    ev_extend T q b done v en tuples = ok ts ->
    forall t, In t ts -> Spec.eval_inst.er_en t = e.
  Proof.
    unfold Spec.eval_inst.ev_extend. intros Hall H t Ht.
    apply ev_bind_ok_inv in H as [ls [Hm Hk]]. injection Hk as <-.
    apply in_concat in Ht as [l [Hl Htl]].
    destruct (ev_map_out_in _ _ _ _ Hm Hl) as [tu [Htu Hf]].
    apply ev_bind_ok_inv in Hf as [ls1 [Hm1 Hk1]]. injection Hk1 as <-.
    apply in_concat in Htl as [l1 [Hl1 Htl1]].
    destruct (ev_map_out_in _ _ _ _ Hm1 Hl1) as [x [Hx Hg]].
    cbv beta zeta in Hg.
    apply ev_bind_ok_inv in Hg as [keep [Hw Hk2]].
    destruct keep; cbn in Hk2; injection Hk2 as <-; [|destruct Htl1].
    destruct Htl1 as [<-|[]]. cbn. exact (Hall tu Htu).
  Qed.

  Lemma loop_en (T : tables) (q : qfn) (b : blk) (e : En2)
      (plan : list (V * (En1 + Ty))) :
    forall (done : list V) (tuples ts : list row),
    (forall t, In t tuples -> Spec.eval_inst.er_en t = e) ->
    ev_loop T q b plan done tuples = ok ts ->
    forall t, In t ts -> Spec.eval_inst.er_en t = e.
  Proof.
    induction plan as [|[v s] plan IH]; intros done tuples ts Hall H;
      cbn [Spec.eval_inst.ev_loop] in H.
    - injection H as <-. exact Hall.
    - destruct s as [en|ty]; [|discriminate].
      apply ev_bind_ok_inv in H as [ts1 [He Hk]].
      exact (IH _ _ _ (extend_en _ _ _ _ _ _ _ _ _ Hall He) Hk).
  Qed.

  Lemma block_en (T : tables) (q : qfn) (e : En2) (b : blk) (pr : list V * list row) :
    ev_block T q e b = ok pr ->
    forall t, In t (snd pr) -> Spec.eval_inst.er_en t = e.
  Proof.
    unfold Spec.eval_inst.ev_block.
    destruct (Spec.eval_inst.ev_first_type_var V Ty Sym En1 Fk1 Att1 Obj b)
      as [[x ty]|]; [discriminate|].
    intros H. apply ev_bind_ok_inv in H as [rs [Hl Hk]]. injection Hk as <-.
    cbn [snd].
    refine (loop_en _ _ _ _ _ _ _ _ _ Hl).
    intros t [<-|[]]. reflexivity.
  Qed.

  Lemma ens_en (Q : qry) (T : tables) (q : qfn) ens :
    ev_ens Q T q = ok ens ->
    forall e pl rs, In (e, (pl, rs)) ens -> forall t, In t rs ->
    Spec.eval_inst.er_en t = e.
  Proof.
    unfold Spec.eval_inst.ev_ens. intros H e pl rs Hin t Ht.
    destruct (ev_map_out_in _ _ _ _ H Hin) as [e0 [_ Hf]].
    apply ev_bind_ok_inv in Hf as [bk [_ Hf]].
    apply ev_bind_ok_inv in Hf as [pr [Hpr Hf]].
    injection Hf as H1 H2. subst e0 pr.
    exact (block_en _ _ _ _ _ Hpr t Ht).
  Qed.

  Lemma ens_keys (Q : qry) (T : tables) (q : qfn) ens :
    ev_ens Q T q = ok ens ->
    map fst ens = Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q).
  Proof.
    unfold Spec.eval_inst.ev_ens. intros H.
    assert (E : map fst ens = map (fun e => e) (Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q))).
    { eapply ev_map_keys; [|exact H].
      intros e b0 Hf.
      apply ev_bind_ok_inv in Hf as [bk [_ Hf]].
      apply ev_bind_ok_inv in Hf as [pr [_ Hf]].
      injection Hf as <-. reflexivity. }
    rewrite map_id in E. exact E.
  Qed.

  Lemma ev_map_pair_keys {K Y : Type} (h : K -> run Y) (L : list K)
      (v : list (K * Y)) :
    Spec.eval_inst.ev_map (fun k => Spec.eval_inst.ev_bind (h k)
      (fun y => ok (k, y))) L = ok v -> map fst v = L.
  Proof.
    intros H.
    assert (E : map fst v = map (fun k => k) L).
    { eapply ev_map_keys; [|exact H].
      intros k b0 Hf. apply ev_bind_ok_inv in Hf as [y [_ Hk]].
      injection Hk as <-. reflexivity. }
    rewrite map_id in E. exact E.
  Qed.

  Lemma fks_from_in (Q : qry) (k : Fk2) (e e' : En2) :
    key_lookup Fk2_eq_dec k (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q))
      = Some (e, e') ->
    In k (Spec.eval_inst.ev_fks_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
            En2_eq_dec Q e).
  Proof.
    unfold Spec.eval_inst.ev_fks_from. intros H. apply key_lookup_in in H.
    apply in_map_iff. exists (k, (e, e')). split; [reflexivity|].
    apply filter_In. split; [exact H|]. cbn.
    destruct (En2_eq_dec e e) as [_|n]; [reflexivity | exfalso; apply n; reflexivity].
  Qed.

  Lemma atts_from_in (Q : qry) (a : Att2) (e : En2) (ty : Ty) :
    key_lookup Att2_eq_dec a (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q))
      = Some (e, ty) ->
    In a (Spec.eval_inst.ev_atts_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
            En2_eq_dec Q e).
  Proof.
    unfold Spec.eval_inst.ev_atts_from. intros H. apply key_lookup_in in H.
    apply in_map_iff. exists (a, (e, ty)). split; [reflexivity|].
    apply filter_In. split; [exact H|]. cbn.
    destruct (En2_eq_dec e e) as [_|n]; [reflexivity | exfalso; apply n; reflexivity].
  Qed.

  Lemma iso_part (Q : qry) (T : tables) (A : ta) (q : qfn)
      (o1 o2 : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) :
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ok o1 ->
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q
      (eii_tables_ren p ids T) (eii_talg_ren p ids A) q = ok o2 ->
    exists f,
      Spec.eval_id_law.eil_iso Fk2_eq_dec Att2_eq_dec (Spec.rel_query.q_dst Q)
        (eii_eval_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)
        (eii_eval_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o2)
        (fun w1 w2 => w2 = eii_ttm_ren p ids w1) f.
  Proof.
    intros H1 H2.
    rewrite (inst_sim _ _ _ _ _ H1) in H2. injection H2 as <-.
    unfold Spec.eval_inst.eval_inst in H1. cbv zeta in H1.
    apply ev_bind_ok_inv in H1 as [ens [He H1]].
    apply ev_bind_ok_inv in H1 as [fks [Hf H1]].
    apply ev_bind_ok_inv in H1 as [atts [Ha H1]].
    injection H1 as <-.
    cbn [Spec.eval_inst.evo_ens Spec.eval_inst.evo_fks Spec.eval_inst.evo_atts].
    pose proof (ens_keys _ _ _ _ He) as Hkeys.
    pose proof (ens_en _ _ _ _ He) as Hen.
    exists (fun _ r => frow r).
    unfold eii_eval_view.
    cbv zeta.
    unfold Spec.eval_id_law.eil_iso.
    cbn [Spec.eval_id_law.eil_rows Spec.eval_id_law.eil_fk Spec.eval_id_law.eil_att
         Spec.eval_inst.evo_ens Spec.eval_inst.evo_fks Spec.eval_inst.evo_atts].
    (* rows *)
    assert (Hrow : forall e pl l1, key_lookup En2_eq_dec e ens = Some (pl, l1) ->
      key_lookup En2_eq_dec e (ren_ens ens) = Some (pl, map frow l1)).
    { intros e pl l1 Hk.
      pose proof (key_lookup_map En2_eq_dec En2_eq_dec (fun e0 => e0)
        (fun pr => (fst pr, map frow (snd pr))) (fun i j H => H) e ens) as E.
      cbv beta in E. unfold ren_ens. rewrite E, Hk. reflexivity. }
    assert (Hmem : forall e pl l1 x,
      key_lookup En2_eq_dec e ens = Some (pl, l1) -> In x l1 ->
      In x (concat (map (fun p0 : En2 * (list V * list row) => snd (snd p0)) ens))).
    { intros e pl l1 x Hk Hx. apply in_concat. exists l1. split; [|exact Hx].
      apply in_map_iff. exists (e, (pl, l1)). split; [reflexivity|].
      exact (key_lookup_in _ _ _ _ Hk). }
    refine (conj _ (conj _ _)).
    - intros e Hin.
      destruct (key_lookup_keys En2_eq_dec e ens) as [[pl l1] Hk];
        [rewrite Hkeys; exact Hin|].
      exists l1, (map frow l1).
      rewrite Hk, (Hrow _ _ _ Hk). cbn [snd].
      refine (conj eq_refl (conj eq_refl (conj (Permutation_refl _) _))).
      intros x y _ _ H. exact (frow_inj x y H).
    - intros k e e' x l1 Hfk Hrows Hx.
      destruct (key_lookup En2_eq_dec e ens) as [[pl l0]|] eqn:Ek;
        [|discriminate].
      injection Hrows as H0; subst l0.
      pose proof (Hen e pl l1 (key_lookup_in _ _ _ _ Ek) x Hx) as Hxe.
      destruct (lookup_pair Fk2_eq_dec frow _ _ _ x k Hf (Hmem _ _ _ _ Ek Hx))
        as [z [Hz1 Hz2]].
      { intros v Hg. cbv beta in Hg.
        pose proof (ev_map_pair_keys _ _ _ Hg) as Hmk.
        apply key_lookup_keys. rewrite Hmk, Hxe. exact (fks_from_in _ _ _ _ Hfk). }
      exists z. split.
      + exact Hz1.
      + unfold ren_fks. cbn [Spec.eval_inst.evo_fks]. exact Hz2.
    - intros a e ty x l1 Hat Hrows Hx.
      destruct (key_lookup En2_eq_dec e ens) as [[pl l0]|] eqn:Ek;
        [|discriminate].
      injection Hrows as H0; subst l0.
      pose proof (Hen e pl l1 (key_lookup_in _ _ _ _ Ek) x Hx) as Hxe.
      destruct (lookup_pair Att2_eq_dec (eii_ttm_ren p ids) _ _ _ x a Ha
                  (Hmem _ _ _ _ Ek Hx)) as [z [Hz1 Hz2]].
      { intros v Hg. cbv beta in Hg.
        pose proof (ev_map_pair_keys _ _ _ Hg) as Hmk.
        apply key_lookup_keys. rewrite Hmk, Hxe. exact (atts_from_in _ _ _ _ Hat). }
      exists z, (eii_ttm_ren p ids z). split; [exact Hz1|]. split.
      + unfold ren_atts. cbn [Spec.eval_inst.evo_atts]. exact Hz2.
      + reflexivity.
  Qed.

End Sim.

Theorem eval_iso_invariance_proof : eval_iso_invariance.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec p Q T A q o1 o2 ids Hp H1 H2.
  subst ids. split.
  - eapply eval_talg_conj; eassumption.
  - eapply iso_part; eassumption.
Qed.

Print Assumptions eval_iso_invariance_proof.

(* ================================================================== *)
(* Co-eval half.                                                       *)
(* ================================================================== *)

(* ---------- generic term maps ---------- *)

Lemma ce_term_map_comp
    {V Ty Sym Fk Att Gen Sk Fk' Att' Gen' Sk' Fk'' Att'' Gen'' Sk'' Obj : Type}
    (ff : Fk -> Fk') (fa : Att -> Att') (fg : Gen -> Gen') (fs : Sk -> Sk')
    (ff' : Fk' -> Fk'') (fa' : Att' -> Att'') (fg' : Gen' -> Gen'')
    (fs' : Sk' -> Sk'') (t : term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.eval_coeval_pres.ce_term_map ff' fa' fg' fs'
    (Spec.eval_coeval_pres.ce_term_map ff fa fg fs t)
  = Spec.eval_coeval_pres.ce_term_map (fun k => ff' (ff k)) (fun a => fa' (fa a))
      (fun g => fg' (fg g)) (fun s => fs' (fs s)) t.
Proof.
  revert t.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
    _ _ _ _ _ _ _ _); try (intros; reflexivity).
  - intros f args H. rewrite !ce_term_map_sym. f_equal. rewrite map_map.
    induction H as [|a args Ha Hargs IH]; simpl; [reflexivity|].
    rewrite Ha, IH; reflexivity.
  - intros a arg H; simpl; rewrite H; reflexivity.
  - intros k arg H; simpl; rewrite H; reflexivity.
Qed.

Lemma ce_term_map_ext {V Ty Sym Fk Att Gen Sk Fk' Att' Gen' Sk' Obj : Type}
    (ff ff2 : Fk -> Fk') (fa fa2 : Att -> Att') (fg fg2 : Gen -> Gen')
    (fs fs2 : Sk -> Sk')
    (Hf : forall x, ff x = ff2 x) (Ha : forall x, fa x = fa2 x)
    (Hg : forall x, fg x = fg2 x) (Hs : forall x, fs x = fs2 x)
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.eval_coeval_pres.ce_term_map ff fa fg fs t
  = Spec.eval_coeval_pres.ce_term_map ff2 fa2 fg2 fs2 t.
Proof.
  revert t.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
    _ _ _ _ _ _ _ _); try (intros; reflexivity).
  - intros f args H. rewrite !ce_term_map_sym. f_equal.
    induction H as [|a args Ha' Hargs IH]; simpl; [reflexivity|].
    rewrite Ha', IH; reflexivity.
  - intros a arg H; simpl; rewrite H, Ha; reflexivity.
  - intros k arg H; simpl; rewrite H, Hf; reflexivity.
  - intros g; simpl; rewrite Hg; reflexivity.
  - intros s; simpl; rewrite Hs; reflexivity.
Qed.

Lemma ce_term_map_inj {V Ty Sym Fk Att Gen Sk Gen' Sk' Obj : Type}
    (fg : Gen -> Gen') (fs : Sk -> Sk')
    (Hg : forall x y, fg x = fg y -> x = y) (Hs : forall x y, fs x = fs y -> x = y)
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  forall u,
  Spec.eval_coeval_pres.ce_term_map (fun k : Fk => k) (fun a : Att => a) fg fs t
  = Spec.eval_coeval_pres.ce_term_map (fun k : Fk => k) (fun a : Att => a) fg fs u
  -> t = u.
Proof.
  revert t.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
    _ _ _ _ _ _ _ _).
  - intros x u H.
    destruct u as [y|f' args'|a' arg'|k' arg'|g'|s'|o' ty'];
      rewrite ?ce_term_map_sym in H; simpl in H; try discriminate H.
    injection H as E. rewrite E; reflexivity.
  - intros f args HF u H.
    destruct u as [y|f' args'|a' arg'|k' arg'|g'|s'|o' ty'];
      rewrite ?ce_term_map_sym in H; simpl in H; try discriminate H.
    injection H as E1 E2. rewrite <- E1. f_equal.
    revert args' E2.
    induction HF as [|a args Ha Hargs IH]; intros [|b l] Hm; simpl in Hm;
      try discriminate Hm; [reflexivity|].
    injection Hm as H1 H2. rewrite (Ha _ H1), (IH _ H2). reflexivity.
  - intros a arg IH u H.
    destruct u as [y|f' args'|a' arg'|k' arg'|g'|s'|o' ty'];
      rewrite ?ce_term_map_sym in H; simpl in H; try discriminate H.
    injection H as E1 E2. rewrite E1, (IH _ E2). reflexivity.
  - intros k arg IH u H.
    destruct u as [y|f' args'|a' arg'|k' arg'|g'|s'|o' ty'];
      rewrite ?ce_term_map_sym in H; simpl in H; try discriminate H.
    injection H as E1 E2. rewrite E1, (IH _ E2). reflexivity.
  - intros g u H.
    destruct u as [y|f' args'|a' arg'|k' arg'|g'|s'|o' ty'];
      rewrite ?ce_term_map_sym in H; simpl in H; try discriminate H.
    injection H as E. rewrite (Hg _ _ E). reflexivity.
  - intros s u H.
    destruct u as [y|f' args'|a' arg'|k' arg'|g'|s'|o' ty'];
      rewrite ?ce_term_map_sym in H; simpl in H; try discriminate H.
    injection H as E. rewrite (Hs _ _ E). reflexivity.
  - intros o ty u H.
    destruct u as [y|f' args'|a' arg'|k' arg'|g'|s'|o' ty'];
      rewrite ?ce_term_map_sym in H; simpl in H; try discriminate H.
    injection H as E1 E2. rewrite E1, E2. reflexivity.
Qed.

(* ---------- ce_all ---------- *)

Lemma ce_all_map {A A' B B' E E' : Type} (f1 : A -> list B + E)
    (f2 : A' -> list B' + E') (ra : A -> A') (rb : B -> B') :
  forall l bs,
  (forall a bs0, In a l -> f1 a = inl bs0 -> f2 (ra a) = inl (map rb bs0)) ->
  Spec.eval_coeval_pres.ce_all f1 l = inl bs ->
  Spec.eval_coeval_pres.ce_all f2 (map ra l) = inl (map rb bs).
Proof.
  induction l as [|a l IH]; intros bs Hf H; simpl in H |- *.
  - injection H as <-. reflexivity.
  - destruct (f1 a) as [b1|e] eqn:E1; [|discriminate H].
    destruct (Spec.eval_coeval_pres.ce_all f1 l) as [cs|e] eqn:E2;
      [|discriminate H].
    injection H as <-.
    rewrite (Hf a b1 (or_introl eq_refl) E1).
    rewrite (IH cs (fun a0 bs0 Hi => Hf a0 bs0 (or_intror Hi)) eq_refl).
    rewrite map_app. reflexivity.
Qed.

Lemma ce_all_same {A B B' E E' : Type} (f1 : A -> list B + E)
    (f2 : A -> list B' + E') (rb : B -> B') :
  forall l bs,
  (forall a bs0, In a l -> f1 a = inl bs0 -> f2 a = inl (map rb bs0)) ->
  Spec.eval_coeval_pres.ce_all f1 l = inl bs ->
  Spec.eval_coeval_pres.ce_all f2 l = inl (map rb bs).
Proof.
  intros l bs Hf H.
  pose proof (ce_all_map f1 f2 (fun x => x) rb l bs Hf H) as X.
  rewrite map_id in X. exact X.
Qed.

Lemma flat_map_R {X Y : Type} (h h2 : X -> list Y) (rY : Y -> Y) (l : list X) :
  (forall x, h2 x = map rY (h x)) ->
  flat_map h2 l = map rY (flat_map h l).
Proof.
  intros Hx; induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite Hx, IH, map_app; reflexivity.
Qed.

Lemma flat_map_map_R {X X' Y : Type} (h : X -> list Y) (h2 : X' -> list Y)
    (g : X -> X') (rY : Y -> Y) (l : list X) :
  (forall x, h2 (g x) = map rY (h x)) ->
  flat_map h2 (map g l) = map rY (flat_map h l).
Proof.
  intros Hx; induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite Hx, IH, map_app; reflexivity.
Qed.

Ltac dsum H :=
  match type of H with
  | context [match ?m with inl _ => _ | inr _ => _ end] =>
      let E := fresh "E" in
      destruct m eqn:E; [cbv beta iota in H | cbv beta iota in H; discriminate H]
  end.

Ltac dopt H :=
  match type of H with
  | context [match ?m with Some _ => _ | None => _ end] =>
      let E := fresh "E" in
      destruct m eqn:E; [cbv beta iota in H | cbv beta iota in H; discriminate H]
  end.

(* ---------- saturation carried along a renaming of generators ---------- *)

Section SatSim.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable fg : Gen -> Gen.
  Variable fs : Sk -> Sk.
  Variable Hfg : forall x y, fg x = fg y -> x = y.

  Local Abbreviation TM := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation SS := (sat_state V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation Rt :=
    (Spec.eval_coeval_pres.ce_term_map (fun k : Fk => k) (fun a : Att => a) fg fs).

  Definition rowr (r : nat * (En * TM)) : nat * (En * TM) :=
    (fst r, (fst (snd r), Rt (snd (snd r)))).
  Definition nfr (r : TM * nat) : TM * nat := (Rt (fst r), snd r).
  Definition st_ren (st : SS) : SS :=
    mk_sat_state (map rowr (st_rows st)) (st_fks st) (map nfr (st_nfs st))
      (st_fresh st) (st_steps st).

  Lemma ent_R (t u : TM) :
    ent_term_eqb Fk_eq_dec Gen_eq_dec (Rt t) (Rt u)
    = ent_term_eqb Fk_eq_dec Gen_eq_dec t u.
  Proof.
    revert u; induction t; intros u; destruct u; simpl; try reflexivity.
    - destruct (Fk_eq_dec k k0); [apply IHt | reflexivity].
    - destruct (Gen_eq_dec (fg g) (fg g0)) as [e|n];
        destruct (Gen_eq_dec g g0) as [e'|n']; try reflexivity.
      + exfalso; exact (n' (Hfg _ _ e)).
      + exfalso; apply n; rewrite e'; reflexivity.
  Qed.

  Lemma htt_R (t : TM) : has_type_type (Rt t) = has_type_type t.
  Proof. induction t; simpl; try reflexivity. exact IHt. Qed.

  Lemma nfs_R (t : TM) (l : list (TM * nat)) :
    nfs_lookup Fk_eq_dec Gen_eq_dec (Rt t) (map nfr l)
    = nfs_lookup Fk_eq_dec Gen_eq_dec t l.
  Proof.
    induction l as [|[u x] l IH]; simpl; [reflexivity|].
    change (map nfr ((u, x) :: l)) with ((Rt u, x) :: map nfr l).
    cbn [nfs_lookup]. rewrite ent_R, IH. reflexivity.
  Qed.

  Lemma rows_of_R (rows : list (nat * (En * TM))) (en : En) :
    rows_of En_eq_dec (map rowr rows) en
    = map (fun r => (fst r, Rt (snd r))) (rows_of En_eq_dec rows en).
  Proof.
    unfold rows_of.
    induction rows as [|[x [en0 t]] rows IH]; simpl; [reflexivity|].
    destruct (En_eq_dec en0 en); simpl; [rewrite IH; reflexivity | exact IH].
  Qed.

  Variables q1 q2 : question_fn V Ty En Sym Fk Att Gen Sk Obj.
  Variable HQ : forall c l r, q2 c (Rt l) (Rt r) = q1 c l r.
  Variable sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj.

  Lemma scan_R (t : TM) (rs : list (nat * TM)) o :
    Proofs.base_saturate.scan_ref q1 t rs = run_ok o ->
    Proofs.base_saturate.scan_ref q2 (Rt t) (map (fun r => (fst r, Rt (snd r))) rs)
      = run_ok o.
  Proof.
    induction rs as [|[x r] rs IH]; intros H; [exact H|].
    unfold Proofs.base_saturate.scan_ref in H |- *. simpl in H |- *.
    rewrite HQ. destruct (q1 [] t r); [exact H | exact (IH H) | discriminate H].
  Qed.

  Lemma nf0_R (st st' : SS) (en : En) (t : TM) o :
    nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q1 st en t = run_ok (st', o) ->
    nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q2 (st_ren st) en (Rt t)
      = run_ok (st_ren st', o).
  Proof.
    rewrite !Proofs.base_saturate.nf0_unfold. intros H.
    change (st_nfs (st_ren st)) with (map nfr (st_nfs st)).
    change (st_rows (st_ren st)) with (map rowr (st_rows st)).
    rewrite nfs_R, rows_of_R.
    destruct (nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st)) as [x|].
    - injection H as <- <-. reflexivity.
    - destruct (Proofs.base_saturate.scan_ref q1 t (rows_of En_eq_dec (st_rows st) en))
        as [[x|]|w] eqn:E; [| |discriminate H];
        rewrite (scan_R _ _ _ E); injection H as <- <-.
      + unfold st_ren; simpl. rewrite map_app. reflexivity.
      + reflexivity.
  Qed.

  Lemma newst_R (st : SS) (en : En) (t : TM) :
    Proofs.base_saturate.newst (st_ren st) en (Rt t)
    = st_ren (Proofs.base_saturate.newst st en t).
  Proof.
    unfold Proofs.base_saturate.newst, st_ren; simpl. rewrite !map_app. reflexivity.
  Qed.

  Lemma add_R (n : nat) : forall (st st' : SS) (en : En) (t : TM) b,
    add En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc n st en t = run_ok (st', b) ->
    add En_eq_dec Fk_eq_dec Gen_eq_dec q2 sc n (st_ren st) en (Rt t)
      = run_ok (st_ren st', b).
  Proof.
    induction n as [|n' IHn]; intros st st' en t b H; [discriminate H|].
    rewrite Proofs.base_saturate.add_succ in H |- *.
    change (st_steps (st_ren st)) with (st_steps st).
    destruct (st_steps st) as [|k]; [discriminate H|].
    change (Proofs.base_saturate.dec1 (st_ren st) k)
      with (st_ren (Proofs.base_saturate.dec1 st k)).
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q1 (Proofs.base_saturate.dec1 st k)
                en t) as [[st1 [y|]]|w] eqn:E1; [| |discriminate H];
      rewrite (nf0_R _ _ _ _ _ E1).
    - injection H as <- <-. reflexivity.
    - rewrite newst_R.
      assert (Hgo : forall fs0 (s s3 : SS) acc m,
        Proofs.base_saturate.go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc n' t fs0 s acc
          = run_ok (s3, m) ->
        Proofs.base_saturate.go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q2 sc n' (Rt t) fs0
          (st_ren s) acc = run_ok (st_ren s3, m)).
      { induction fs0 as [|[fk e] fs' IH]; intros s s3 acc m Hg.
        - rewrite Proofs.base_saturate.go_nil in Hg |- *.
          injection Hg as <- <-. reflexivity.
        - rewrite Proofs.base_saturate.go_cons in Hg |- *.
          destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc n' s e (t_fk fk t))
            as [[s0 b0]|w] eqn:Ea; [|discriminate Hg].
          assert (Ea' : add En_eq_dec Fk_eq_dec Gen_eq_dec q2 sc n' (st_ren s) e
                          (t_fk fk (Rt t)) = run_ok (st_ren s0, b0))
            by exact (IHn _ _ _ _ _ Ea).
          rewrite Ea'.
          destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q1 s0 e (t_fk fk t))
            as [[s1 [y|]]|w] eqn:En0; [| discriminate Hg | discriminate Hg].
          assert (En' : nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q2 (st_ren s0) e
                          (t_fk fk (Rt t)) = run_ok (st_ren s1, Some y))
            by exact (nf0_R _ _ _ _ _ En0).
          rewrite En'. exact (IH _ _ _ _ Hg). }
      destruct (Proofs.base_saturate.go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc n' t
                  (fks_from En_eq_dec Fk_eq_dec sc en)
                  (Proofs.base_saturate.newst st1 en t) []) as [[st3 m]|w] eqn:Eg;
        [|discriminate H].
      rewrite (Hgo _ _ _ _ _ Eg). injection H as <- <-. reflexivity.
  Qed.

  Local Abbreviation gmap := (map (fun g : Gen * En => (fg (fst g), snd g))).

  Lemma lg_R (n : nat) : forall gs (st st' : SS) ch ch',
    Proofs.base_saturate.lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc n gs st ch
      = run_ok (st', ch') ->
    Proofs.base_saturate.lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q2 sc n (gmap gs)
      (st_ren st) ch = run_ok (st_ren st', ch').
  Proof.
    induction gs as [|[g en] gs IH]; intros st st' ch ch' H.
    - rewrite Proofs.base_saturate.lg_nil in H. injection H as <- <-.
      reflexivity.
    - simpl map. rewrite Proofs.base_saturate.lg_cons in H |- *.
      destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc n st en (t_gen g))
        as [[s0 b0]|w] eqn:Ea; [|discriminate H].
      assert (Ea' : add En_eq_dec Fk_eq_dec Gen_eq_dec q2 sc n (st_ren st) en
                      (t_gen (fg g)) = run_ok (st_ren s0, b0))
        by exact (add_R _ _ _ _ _ _ Ea).
      rewrite Ea'. exact (IH _ _ _ _ H).
  Qed.

  Lemma lr_R (n : nat) fk e2 : forall rs (st st' : SS) ch ch',
    Proofs.base_saturate.lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc n fk e2 rs st ch
      = run_ok (st', ch') ->
    Proofs.base_saturate.lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q2 sc n fk e2
      (map (fun r => (fst r, Rt (snd r))) rs) (st_ren st) ch = run_ok (st_ren st', ch').
  Proof.
    induction rs as [|[x r] rs IH]; intros st st' ch ch' H.
    - rewrite Proofs.base_saturate.lr_nil in H. injection H as <- <-.
      reflexivity.
    - simpl map. rewrite Proofs.base_saturate.lr_cons in H |- *.
      destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc n st e2 (t_fk fk r))
        as [[s0 b0]|w] eqn:Ea; [|discriminate H].
      assert (Ea' : add En_eq_dec Fk_eq_dec Gen_eq_dec q2 sc n (st_ren st) e2
                      (t_fk fk (Rt r)) = run_ok (st_ren s0, b0))
        by exact (add_R _ _ _ _ _ _ Ea).
      rewrite Ea'. exact (IH _ _ _ _ H).
  Qed.

  Lemma lf_R (n : nat) : forall fs0 (st st' : SS) ch ch',
    Proofs.base_saturate.lf_ref En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc n fs0 st ch
      = run_ok (st', ch') ->
    Proofs.base_saturate.lf_ref En_eq_dec Fk_eq_dec Gen_eq_dec q2 sc n fs0
      (st_ren st) ch = run_ok (st_ren st', ch').
  Proof.
    induction fs0 as [|[fk [e1 e2]] fs0 IH]; intros st st' ch ch' H.
    - rewrite Proofs.base_saturate.lf_nil in H |- *. injection H as <- <-.
      reflexivity.
    - rewrite Proofs.base_saturate.lf_cons in H |- *.
      change (st_rows (st_ren st)) with (map rowr (st_rows st)).
      rewrite rows_of_R.
      destruct (Proofs.base_saturate.lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc n fk
                  e2 (rows_of En_eq_dec (st_rows st) e1) st ch)
        as [[s0 c0]|w] eqn:Er; [|discriminate H].
      rewrite (lr_R _ _ _ _ _ _ _ _ Er). exact (IH _ _ _ _ H).
  Qed.

  Lemma first_keys_R (l : list (Gen * En)) :
    first_keys Gen_eq_dec (gmap l) = gmap (first_keys Gen_eq_dec l).
  Proof.
    induction l as [|[g en] l IH]; simpl; [reflexivity|].
    rewrite IH. f_equal. clear IH.
    induction (first_keys Gen_eq_dec l) as [|[h e] r IHr]; simpl; [reflexivity|].
    destruct (Gen_eq_dec (fg h) (fg g)) as [E|N];
      destruct (Gen_eq_dec h g) as [E'|N']; simpl.
    - exact IHr.
    - exfalso; exact (N' (Hfg _ _ E)).
    - exfalso; apply N; rewrite E'; reflexivity.
    - rewrite IHr; reflexivity.
  Qed.

  Lemma saturate1_R (C1 C2 : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
      (HC : col_gens C2 = gmap (col_gens C1)) (st st' : SS) b :
    saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc C1 n st = run_ok (st', b) ->
    saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q2 sc C2 n (st_ren st)
      = run_ok (st_ren st', b).
  Proof.
    rewrite !Proofs.base_saturate.saturate1_eq. rewrite HC, first_keys_R.
    intros H.
    destruct (Proofs.base_saturate.lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc n
                (first_keys Gen_eq_dec (col_gens C1)) st false)
      as [[s0 c0]|w] eqn:Eg; [|discriminate H].
    rewrite (lg_R _ _ _ _ _ _ Eg). exact (lf_R _ _ _ _ _ _ H).
  Qed.

  Lemma sat_loop_R (C1 C2 : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
      (HC : col_gens C2 = gmap (col_gens C1)) :
    forall r (st st' : SS),
    sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc C1 n r st = run_ok st' ->
    sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q2 sc C2 n r (st_ren st)
      = run_ok (st_ren st').
  Proof.
    induction r as [|r IH]; intros st st' H; [discriminate H|].
    rewrite Proofs.base_saturate.sat_loop_succ in H |- *.
    destruct (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q1 sc C1 n st)
      as [[s0 [|]]|w] eqn:E; [| |discriminate H];
      rewrite (saturate1_R C1 C2 n HC _ _ _ E).
    - exact (IH _ _ H).
    - injection H as <-. reflexivity.
  Qed.

  Definition tab_ren (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      : sat_tables V Ty En Sym Fk Att Gen Sk Obj :=
    mk_sat_tables (map rowr (sat_rows T)) (sat_fks T) (map nfr (sat_nfs T)).

  Lemma sat_en_TR (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (e : En) :
    sat_en En_eq_dec (tab_ren T) e = sat_en En_eq_dec T e.
  Proof.
    unfold sat_en, tab_ren; cbn [sat_rows]. rewrite rows_of_R, map_map.
    reflexivity.
  Qed.

  Lemma sat_repr_TR (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (x : nat) :
    sat_repr (tab_ren T) x = option_map Rt (sat_repr T x).
  Proof.
    unfold sat_repr, tab_ren; cbn [sat_rows].
    pose proof (key_lookup_map Nat.eq_dec Nat.eq_dec (fun x => x)
      (fun v : En * TM => (fst v, Rt (snd v))) (fun i j H => H) x (sat_rows T)) as E.
    cbv beta in E. unfold rowr. rewrite E.
    destruct (key_lookup Nat.eq_dec x (sat_rows T)) as [[e0 t0]|]; reflexivity.
  Qed.

End SatSim.

(* ---------- small generic facts for the co-eval half ---------- *)

Lemma key_lookup_first_keys {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  key_lookup dK k l = Some v -> In (k, v) (first_keys dK l).
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [discriminate|].
  destruct (dK k k0) as [e|n].
  - intros H; injection H as <-; left; rewrite e; reflexivity.
  - intros H; right. apply filter_In. split; [exact (IH H)|].
    simpl. destruct (dK k k0) as [e|_]; [exfalso; exact (n e)|reflexivity].
Qed.

Lemma sat_en_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (e : En) (x : nat) :
  In x (sat_en En_eq_dec T e) -> exists tx, In (x, (e, tx)) (sat_rows T).
Proof.
  unfold sat_en, rows_of. rewrite map_map. intros H.
  apply in_map_iff in H. destruct H as [[x0 [e0 t0]] [Ex Hin]].
  simpl in Ex. subst x0. apply filter_In in Hin. destruct Hin as [Hin Hb].
  simpl in Hb. destruct (En_eq_dec e0 e) as [<-|_]; [|discriminate Hb].
  exists t0. exact Hin.
Qed.

Lemma ts_pick_map {X Y : Type} (h : X -> Y) (es : list X) (order : list nat) :
  Spec.base_talg_simplify.ts_pick (map h es) order
  = option_map (map h) (Spec.base_talg_simplify.ts_pick es order).
Proof.
  induction order as [|i o IH]; simpl; [reflexivity|].
  rewrite nth_error_map, IH.
  destruct (nth_error es i); destruct (Spec.base_talg_simplify.ts_pick es o);
    reflexivity.
Qed.

Lemma ts_reorder_map {X Y : Type} (h : X -> Y) (es : list X) (order : list nat) :
  Spec.base_talg_simplify.ts_reorder order (map h es)
  = option_map (map h) (Spec.base_talg_simplify.ts_reorder order es).
Proof.
  unfold Spec.base_talg_simplify.ts_reorder. rewrite length_map.
  destruct (Spec.base_talg_simplify.ts_is_order (length es) order);
    [apply ts_pick_map | reflexivity].
Qed.

(* ---------- the co-eval simulation ---------- *)

Section CoSim.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable p : nat -> nat.
  Variable sn : Sk -> Sk.
  Variable Hp : eii_injective p.
  Variable Hsn : eii_injective sn.

  Local Abbreviation CG := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation CK := (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2).
  Local Abbreviation rtm := (term V Ty Sym Fk1 Att1 CG CK Obj).
  Local Abbreviation req := (inst_eq V Ty Sym Fk1 Att1 CG CK Obj).
  Local Abbreviation qtm := (Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation tables2 := (sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ta2 := (talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation ttm2 := (talg_term V Ty Sym Sk Att2 Obj).
  Local Abbreviation sch2 := (Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation qry := (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation cerr := (Spec.eval_coeval_pres.coeval_error V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation Rn := (@eii_cterm_ren V Ty Sym Fk1 Att1 En2 Sk Att2 Obj p sn).
  Local Abbreviation eq_ren :=
    (fun e : req => Build_inst_eq (Rn (ieq_lhs e)) (Rn (ieq_rhs e))).
  Local Abbreviation gren := (fun g : CG * En1 => (eii_cgen_ren p (fst g), snd g)).
  Local Abbreviation kren := (fun k : CK * Ty => (eii_csk_ren p sn (fst k), snd k)).

  Local Abbreviation ceqb := (Spec.eval_coeval_pres.ce_term_eqb V Ty Sym Fk1 Att1 En2
    Att2 Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Att2_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ceqif := (Spec.eval_coeval_pres.ce_eq_if V Ty Sym Fk1 Att1 En2
    Att2 Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Att2_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ccopy := (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En2 Att2 Sk Obj).
  Local Abbreviation cup := (Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2 Sk Obj).

  Lemma cgen_inj : forall x y : CG, eii_cgen_ren p x = eii_cgen_ren p y -> x = y.
  Proof.
    intros [[v j] t] [[v' j'] t'] H; simpl in H.
    injection H as E1 E2 E3. rewrite E1, (Hp _ _ E2), E3; reflexivity.
  Qed.

  Lemma tgen_inj : forall x y : talg_gen Sk Att2,
      eii_tgen_ren p sn x = eii_tgen_ren p sn y -> x = y.
  Proof.
    intros [s|[x a]] [s'|[x' a']] H; simpl in H; try discriminate H.
    - injection H as E; rewrite (Hsn _ _ E); reflexivity.
    - injection H as E1 E2; rewrite (Hp _ _ E1), E2; reflexivity.
  Qed.

  Lemma csk_inj : forall x y : CK, eii_csk_ren p sn x = eii_csk_ren p sn y -> x = y.
  Proof.
    intros [g|y] [g'|y'] H; simpl in H; try discriminate H; injection H as E.
    - rewrite (cgen_inj _ _ E); reflexivity.
    - rewrite (tgen_inj _ _ E); reflexivity.
  Qed.

  Lemma Rn_inj : forall t u : rtm, Rn t = Rn u -> t = u.
  Proof.
    intros t u H. unfold eii_cterm_ren in H.
    exact (ce_term_map_inj _ _ cgen_inj csk_inj t u H).
  Qed.

  Lemma ceqb_iff (l r : rtm) : ceqb l r = true <-> l = r.
  Proof.
    unfold Spec.eval_coeval_pres.ce_term_eqb.
    apply Proofs.base_term.term_eqb_correct_proof.
  Qed.

  Lemma ceqb_R (l r : rtm) : ceqb (Rn l) (Rn r) = ceqb l r.
  Proof.
    destruct (ceqb l r) eqn:E.
    - apply ceqb_iff in E. subst r. apply ceqb_iff. reflexivity.
    - destruct (ceqb (Rn l) (Rn r)) eqn:E2; [|reflexivity].
      apply ceqb_iff, Rn_inj in E2. subst r.
      assert (X : ceqb l l = true) by (apply ceqb_iff; reflexivity).
      rewrite X in E. discriminate E.
  Qed.

  Lemma eq_if_R (l r : rtm) : ceqif (Rn l) (Rn r) = map eq_ren (ceqif l r).
  Proof.
    unfold Spec.eval_coeval_pres.ce_eq_if. rewrite ceqb_R.
    destruct (ceqb l r); reflexivity.
  Qed.

  Lemma copy_R (j : nat) (t : En2) (u : qtm) :
    ccopy (p j) t u = Rn (ccopy j t u).
  Proof.
    unfold Spec.eval_coeval_pres.ce_copy, eii_cterm_ren.
    rewrite ce_term_map_comp. apply ce_term_map_ext; intros; reflexivity.
  Qed.

  Lemma up_R (y : ttm2) : cup (eii_ttm_ren p sn y) = Rn (cup y).
  Proof.
    unfold Spec.eval_coeval_pres.ce_up, eii_ttm_ren, eii_cterm_ren.
    rewrite !ce_term_map_comp. apply ce_term_map_ext; intro x;
      try (destruct x; fail); reflexivity.
  Qed.

  Lemma ent_image_R (j : nat) (t : En2) (u : qtm) :
    Spec.eval_coeval_pres.ce_ent_image (Sk' := CK) (fun x => (x, p j, t) : CG) u
    = option_map Rn
        (Spec.eval_coeval_pres.ce_ent_image (Sk' := CK) (fun x => (x, j, t) : CG) u).
  Proof.
    induction u; simpl; try reflexivity.
    rewrite IHu.
    destruct (Spec.eval_coeval_pres.ce_ent_image (Sk' := CK)
                (fun x => (x, j, t) : CG) u); reflexivity.
  Qed.

  (* ---- J's tables and type algebra, renamed ---- *)

  Lemma sat_en_R (T : tables2) (e : En2) :
    sat_en En2_eq_dec (eii_tables_ren p sn T) e = map p (sat_en En2_eq_dec T e).
  Proof.
    unfold sat_en, rows_of, eii_tables_ren; simpl.
    induction (sat_rows T) as [|[x [en0 t]] rows IH]; simpl; [reflexivity|].
    destruct (En2_eq_dec en0 e); simpl; [rewrite IH; reflexivity | exact IH].
  Qed.

  Lemma sat_fk_R (T : tables2) (k : Fk2) (x : nat) :
    sat_fk Fk2_eq_dec (eii_tables_ren p sn T) k (p x)
    = option_map p (sat_fk Fk2_eq_dec T k x).
  Proof.
    unfold sat_fk; simpl.
    pose proof (key_lookup_map Nat.eq_dec Nat.eq_dec p
      (map (fun kv => (fst kv, p (snd kv)))) Hp x (sat_fks T)) as E.
    cbv beta in E. rewrite E.
    destruct (key_lookup Nat.eq_dec x (sat_fks T)) as [m|]; simpl; [|reflexivity].
    pose proof (key_lookup_map Fk2_eq_dec Fk2_eq_dec (fun k => k) p
      (fun i j H => H) k m) as E2.
    cbv beta in E2. exact E2.
  Qed.

  Lemma gen_mem_R (x : nat) (a : Att2) (l : list (talg_gen Sk Att2 * Ty)) :
    talg_gen_mem Att2_eq_dec Sk_eq_dec (inr (p x, a))
      (map (fun g => (eii_tgen_ren p sn (fst g), snd g)) l)
    = talg_gen_mem Att2_eq_dec Sk_eq_dec (inr (x, a)) l.
  Proof.
    induction l as [|[z ty] l IH]; simpl; [reflexivity|].
    destruct (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec (inr (x, a)) z) as [e|n];
      destruct (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec (inr (p x, a))
                  (eii_tgen_ren p sn z)) as [e'|n'].
    - reflexivity.
    - exfalso; apply n'; rewrite <- e; reflexivity.
    - exfalso; apply n. destruct z as [s|[y b]]; simpl in e';
        [discriminate|].
      injection e' as H1 H2.
      rewrite (Hp _ _ H1), H2; reflexivity.
    - exact IH.
  Qed.

  Lemma att_value_R (A : ta2) (x : nat) (a : Att2) :
    talg_att_value Att2_eq_dec Sk_eq_dec (eii_talg_ren p sn A) (p x) a
    = option_map (eii_ttm_ren p sn) (talg_att_value Att2_eq_dec Sk_eq_dec A x a).
  Proof.
    unfold talg_att_value, eii_talg_ren; simpl.
    rewrite gen_mem_R.
    destruct (talg_gen_mem Att2_eq_dec Sk_eq_dec (inr (x, a)) (talg_sks A));
      reflexivity.
  Qed.


  Local Abbreviation JTR := (eii_tables_ren p sn).
  Local Abbreviation JAR := (eii_talg_ren p sn).

  Lemma per_row_R {B : Type} (rb : B -> B) (JS : sch2) (JT : tables2)
      (f1 f2 : En2 -> nat -> list B + cerr) (bs : list B) :
    (forall t j bs0, f1 t j = inl bs0 -> f2 t (p j) = inl (map rb bs0)) ->
    Spec.eval_coeval_pres.ce_per_row V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj En2_eq_dec JS JT f1
      = inl bs ->
    Spec.eval_coeval_pres.ce_per_row V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj En2_eq_dec JS (JTR JT) f2
      = inl (map rb bs).
  Proof.
    intros Hf H. unfold Spec.eval_coeval_pres.ce_per_row in *.
    eapply ce_all_same; [|exact H].
    intros t bs0 _ Ht. cbv beta in Ht |- *. rewrite sat_en_R.
    eapply ce_all_map; [|exact Ht].
    intros j bs1 _ Hj. exact (Hf t j bs1 Hj).
  Qed.

  Lemma row_gens_R (Q : qry) (t : En2) (j : nat) bs :
    Spec.eval_coeval_pres.ce_row_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q t j = inl bs ->
    Spec.eval_coeval_pres.ce_row_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q t (p j)
      = inl (map gren bs).
  Proof.
    unfold Spec.eval_coeval_pres.ce_row_gens. intros H.
    destruct (Spec.eval_coeval_pres.ce_block _ _ _ _ _ _ _ _ _ _ _ Q t) as [b|e]; [|discriminate H].
    injection H as <-. rewrite map_map. reflexivity.
  Qed.

  Lemma row_sks_R (Q : qry) (t : En2) (j : nat) bs :
    Spec.eval_coeval_pres.ce_row_sks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj En2_eq_dec Q t j = inl bs ->
    Spec.eval_coeval_pres.ce_row_sks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj En2_eq_dec Q t (p j)
      = inl (map kren bs).
  Proof.
    unfold Spec.eval_coeval_pres.ce_row_sks. intros H.
    destruct (Spec.eval_coeval_pres.ce_block _ _ _ _ _ _ _ _ _ _ _ Q t) as [b|e]; [|discriminate H].
    injection H as <-. rewrite map_map. reflexivity.
  Qed.

  Lemma talg_sks_R (JA : ta2) :
    Spec.eval_coeval_pres.ce_talg_sks V Ty Sym En2 Att2 Sk Obj (JAR JA)
    = map kren (Spec.eval_coeval_pres.ce_talg_sks V Ty Sym En2 Att2 Sk Obj JA).
  Proof.
    unfold Spec.eval_coeval_pres.ce_talg_sks, eii_talg_ren; simpl. rewrite !map_map. reflexivity.
  Qed.

  Lemma talg_eqs_R (JA : ta2) :
    Spec.eval_coeval_pres.ce_talg_eqs V Ty Sym Fk1 Att1 En2 Att2 Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec (JAR JA)
    = map eq_ren (Spec.eval_coeval_pres.ce_talg_eqs V Ty Sym Fk1 Att1 En2 Att2 Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JA).
  Proof.
    unfold Spec.eval_coeval_pres.ce_talg_eqs, eii_talg_ren; simpl.
    apply flat_map_map_R. intros e; simpl.
    rewrite !up_R. apply eq_if_R.
  Qed.

  Lemma where_R (b : Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj) (t : En2)
      (j : nat) :
    Spec.eval_coeval_pres.ce_where_eqs V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec b t (p j)
    = map eq_ren (Spec.eval_coeval_pres.ce_where_eqs V Ty Sym En1 Fk1 Att1 En2 Att2 Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec b t j).
  Proof.
    unfold Spec.eval_coeval_pres.ce_where_eqs. apply flat_map_R. intros w.
    rewrite !copy_R. apply eq_if_R.
  Qed.

  Lemma fk_R (JT : tables2) (Q : qry) (t : En2) (j : nat) (fk : Fk2) (tt : En2) bs :
    Spec.eval_coeval_pres.ce_fk_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JT Q t j fk tt
      = inl bs ->
    Spec.eval_coeval_pres.ce_fk_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec (JTR JT) Q t (p j)
      fk tt = inl (map eq_ren bs).
  Proof.
    unfold Spec.eval_coeval_pres.ce_fk_eqs. intros H.
    destruct (Spec.rel_query.q_fk_transform En2_eq_dec Fk2_eq_dec
                Q fk) as [T|m]; [|discriminate H].
    cbv zeta in H |- *.
    match type of H with
    | context [Spec.eval_coeval_pres.ce_all ?f (inst_gens ?s)] =>
        destruct (Spec.eval_coeval_pres.ce_all f (inst_gens s)) as [gs|e] eqn:Eg; [|discriminate H]
    end.
    match type of H with
    | context [Spec.eval_coeval_pres.ce_all ?f (inst_sks ?s)] =>
        destruct (Spec.eval_coeval_pres.ce_all f (inst_sks s)) as [ss|e] eqn:Es; [|discriminate H]
    end.
    injection H as <-.
    match goal with
    | |- context [Spec.eval_coeval_pres.ce_all ?f (inst_gens ?s)] =>
        assert (X : Spec.eval_coeval_pres.ce_all f (inst_gens s) = inl (map eq_ren gs))
    end.
    { eapply ce_all_same; [|exact Eg].
      intros a bs0 _ Ha. cbv beta in Ha |- *.
      destruct (Spec.base_transform.tf_gen_img V_eq_dec T (fst a)) as [u|]; [|discriminate Ha].
      rewrite ent_image_R.
      destruct (Spec.eval_coeval_pres.ce_ent_image (Sk' := CK) (fun x => (x, j, t) : CG) u)
        as [rhs|]; cbn [option_map]; [|discriminate Ha].
      rewrite sat_fk_R.
      destruct (sat_fk Fk2_eq_dec JT fk j) as [j'|]; cbn [option_map];
        [|discriminate Ha].
      injection Ha as <-. f_equal.
      exact (eq_if_R (t_gen ((fst a, j', tt) : CG)) rhs). }
    rewrite X. clear X.
    match goal with
    | |- context [Spec.eval_coeval_pres.ce_all ?f (inst_sks ?s)] =>
        assert (X : Spec.eval_coeval_pres.ce_all f (inst_sks s) = inl (map eq_ren ss))
    end.
    { eapply ce_all_same; [|exact Es].
      intros a bs0 _ Ha. cbv beta in Ha |- *.
      destruct (Spec.base_transform.tf_sk_img V_eq_dec T (fst a)) as [u|]; [|discriminate Ha].
      rewrite sat_fk_R.
      destruct (sat_fk Fk2_eq_dec JT fk j) as [j'|]; cbn [option_map];
        [|discriminate Ha].
      injection Ha as <-. f_equal. rewrite copy_R.
      exact (eq_if_R (t_sk (inl ((fst a, j', tt) : CG) : CK)) (ccopy j t u)). }
    rewrite X. rewrite map_app. reflexivity.
  Qed.

  Lemma att_R (JA : ta2) (Q : qry) (t : En2) (j : nat) (att : Att2) bs :
    Spec.eval_coeval_pres.ce_att_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JA Q t j att
      = inl bs ->
    Spec.eval_coeval_pres.ce_att_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec (JAR JA) Q t (p j) att
      = inl (map eq_ren bs).
  Proof.
    unfold Spec.eval_coeval_pres.ce_att_eqs. intros H.
    destruct (Spec.rel_query.q_att_of Att2_eq_dec Q att)
      as [r|]; [|discriminate H].
    rewrite att_value_R.
    destruct (talg_att_value Att2_eq_dec Sk_eq_dec JA j att) as [y|];
      cbn [option_map]; [|discriminate H].
    injection H as <-. f_equal. rewrite up_R, copy_R. apply eq_if_R.
  Qed.

  Lemma row_eqs_R (JS : sch2) (JT : tables2) (JA : ta2) (Q : qry) (t : En2)
      (j : nat) bs :
    Spec.eval_coeval_pres.ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q t j
      = inl bs ->
    Spec.eval_coeval_pres.ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS (JTR JT)
      (JAR JA) Q t (p j) = inl (map eq_ren bs).
  Proof.
    unfold Spec.eval_coeval_pres.ce_row_eqs. intros H.
    destruct (Spec.eval_coeval_pres.ce_block _ _ _ _ _ _ _ _ _ _ _ Q t) as [b|e]; [|discriminate H].
    match type of H with
    | context [Spec.eval_coeval_pres.ce_all ?f (fks_from ?a ?b ?c ?d)] =>
        destruct (Spec.eval_coeval_pres.ce_all f (fks_from a b c d)) as [fes|e] eqn:Ef;
          [|discriminate H]
    end.
    match type of H with
    | context [Spec.eval_coeval_pres.ce_all ?f (atts_from ?a ?b ?c ?d)] =>
        destruct (Spec.eval_coeval_pres.ce_all f (atts_from a b c d)) as [aes|e] eqn:Ea;
          [|discriminate H]
    end.
    injection H as <-.
    match goal with
    | |- context [Spec.eval_coeval_pres.ce_all ?f (fks_from ?a ?b ?c ?d)] =>
        assert (X : Spec.eval_coeval_pres.ce_all f (fks_from a b c d) = inl (map eq_ren fes))
    end.
    { eapply ce_all_same; [|exact Ef].
      intros a bs0 _ Ha. cbv beta in Ha |- *. exact (fk_R _ _ _ _ _ _ _ Ha). }
    rewrite X. clear X.
    match goal with
    | |- context [Spec.eval_coeval_pres.ce_all ?f (atts_from ?a ?b ?c ?d)] =>
        assert (X : Spec.eval_coeval_pres.ce_all f (atts_from a b c d) = inl (map eq_ren aes))
    end.
    { eapply ce_all_same; [|exact Ea].
      intros a bs0 _ Ha. cbv beta in Ha |- *. exact (att_R _ _ _ _ _ _ Ha). }
    rewrite X. rewrite where_R, !map_app. reflexivity.
  Qed.

  Lemma pres_R (JS : sch2) (JT : tables2) (JA : ta2) (Q : qry) P0 :
    Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
      = Spec.eval_coeval_pres.ce_ok P0 ->
    Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS (JTR JT)
      (JAR JA) Q = Spec.eval_coeval_pres.ce_ok (eii_pres_ren p sn P0).
  Proof.
    unfold Spec.eval_coeval_pres.coeval_pres. intros H.
    match type of H with
    | context [Spec.eval_coeval_pres.ce_per_row ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 JS JT
                 (Spec.eval_coeval_pres.ce_row_gens ?b1 ?b2 ?b3 ?b4 ?b5 ?b6 ?b7 ?b8 ?b9 ?b10 ?b11 Q)] =>
        destruct (Spec.eval_coeval_pres.ce_per_row a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 JS JT
                 (Spec.eval_coeval_pres.ce_row_gens b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 Q))
          as [gs|e] eqn:Eg; [|discriminate H]
    end.
    match type of H with
    | context [Spec.eval_coeval_pres.ce_per_row ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 JS JT
                 (Spec.eval_coeval_pres.ce_row_sks ?b1 ?b2 ?b3 ?b4 ?b5 ?b6 ?b7 ?b8 ?b9 ?b10 ?b11 ?b12 Q)] =>
        destruct (Spec.eval_coeval_pres.ce_per_row a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 JS JT
                 (Spec.eval_coeval_pres.ce_row_sks b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 Q))
          as [ss|e] eqn:Es; [|discriminate H]
    end.
    match type of H with
    | context [Spec.eval_coeval_pres.ce_per_row ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 JS JT ?f] =>
        destruct (Spec.eval_coeval_pres.ce_per_row a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 JS JT f)
          as [es|e] eqn:Ee; [|discriminate H]
    end.
    injection H as <-.
    rewrite (per_row_R gren JS JT _ _ gs (row_gens_R Q) Eg).
    rewrite (per_row_R kren JS JT _ _ ss (row_sks_R Q) Es).
    rewrite (per_row_R eq_ren JS JT _ _ es (row_eqs_R JS JT JA Q) Ee).
    unfold eii_pres_ren; simpl.
    rewrite talg_sks_R, talg_eqs_R, !map_app. reflexivity.
  Qed.

  (* ---- the collage, the guard and saturation ---- *)

  Local Abbreviation col1 := (collage V Ty En1 Sym Fk1 Att1 CG CK Obj).
  Local Abbreviation ceq1 := (col_eq V Ty En1 Sym Fk1 Att1 CG CK Obj).
  Local Abbreviation ceq_ren :=
    (fun e : ceq1 => Build_col_eq (ceq_ctx e) (Rn (ceq_lhs e)) (Rn (ceq_rhs e))).
  Local Abbreviation GD := (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  Local Abbreviation KD :=
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec).
  Local Abbreviation sch1 := (Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj).

  Lemma col_R (order : list nat)
      (P0 : inst_pres V Ty En1 Sym Fk1 Att1 CG CK Obj) (C : col1) :
    Spec.eval_coeval.coeval_collage order P0 = Some C ->
    Spec.eval_coeval.coeval_collage order (eii_pres_ren p sn P0)
      = Some (eii_col_ren p sn C).
  Proof.
    unfold Spec.eval_coeval.coeval_collage, Spec.base_talg_simplify.ts_inst_in_order.
    unfold eii_pres_ren at 1. cbn [inst_eqs inst_sch inst_gens inst_sks].
    rewrite ts_reorder_map. intros H.
    destruct (Spec.base_talg_simplify.ts_reorder order (inst_eqs P0)) as [es|];
      [|discriminate H].
    injection H as <-. cbn [option_map].
    unfold Spec.sigma_tables.sigma_collage, eii_col_ren.
    cbn [col_sig col_ens col_atts col_fks col_gens col_sks col_eqs
         inst_gens inst_sks inst_eqs].
    rewrite !map_map. reflexivity.
  Qed.

  Lemma htt_Rn (t : rtm) : has_type_type (Rn t) = has_type_type t.
  Proof. exact (htt_R (eii_cgen_ren p) (eii_csk_ren p sn) t). Qed.

  Lemma sch_lift_R (t : Spec.base_schema.sch_term V Ty Sym Fk1 Att1 Obj) :
    Rn (@col_sch_lift V Ty Sym Fk1 Att1 CG CK Obj t)
    = @col_sch_lift V Ty Sym Fk1 Att1 CG CK Obj t.
  Proof.
    revert t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 Empty_set
      Empty_set Obj _ _ _ _ _ _ _ _).
    - intros; reflexivity.
    - intros f args H. cbn [col_sch_lift]. unfold eii_cterm_ren.
      rewrite ce_term_map_sym. f_equal. rewrite map_map.
      induction H as [|a args Ha Hargs IH]; simpl; [reflexivity|].
      f_equal; [exact Ha | exact IH].
    - intros a arg IH. cbn [col_sch_lift]. unfold eii_cterm_ren in *. simpl.
      f_equal; exact IH.
    - intros k arg IH. cbn [col_sch_lift]. unfold eii_cterm_ren in *. simpl.
      f_equal; exact IH.
    - intros g; destruct g.
    - intros s; destruct s.
    - intros; reflexivity.
  Qed.

  Lemma en_eqs_of_sch_R (sc : sch1) :
    map ceq_ren (@en_eqs_of_sch V Ty En1 Sym Fk1 Att1 CG CK Obj sc)
    = @en_eqs_of_sch V Ty En1 Sym Fk1 Att1 CG CK Obj sc.
  Proof.
    unfold en_eqs_of_sch. rewrite map_map.
    match goal with |- map _ ?l0 = _ => induction l0 as [|e l IH] end;
      [reflexivity|].
    cbn [map]. f_equal; [|exact IH].
    unfold sch_eq_to_col. cbn [ceq_ctx ceq_lhs ceq_rhs].
    rewrite !sch_lift_R. reflexivity.
  Qed.

  Lemma en_eqs_of_col_R (es : list ceq1) : forall r,
    en_eqs_of_col es = run_ok r -> en_eqs_of_col (map ceq_ren es) = run_ok (map ceq_ren r).
  Proof.
    induction es as [|e es IH]; intros r H.
    - simpl in H. injection H as <-. reflexivity.
    - destruct e as [ctx lh rh].
      cbn [map en_eqs_of_col ceq_ctx ceq_lhs ceq_rhs] in H |- *.
      destruct ctx as [|c cs]; [|exact (IH _ H)].
      rewrite htt_Rn.
      destruct (has_type_type lh) as [[|]|]; [exact (IH _ H)| |discriminate H].
      destruct (en_eqs_of_col es) as [r0|w] eqn:E; [|discriminate H].
      injection H as <-. rewrite (IH _ eq_refl). reflexivity.
  Qed.

  Lemma sat_en_collage_R (sc : sch1) (C Z : col1) :
    sat_en_collage sc C = run_ok Z ->
    sat_en_collage sc (eii_col_ren p sn C) = run_ok (eii_col_ren p sn Z).
  Proof.
    unfold sat_en_collage. intros H.
    destruct (en_eqs_of_col (col_eqs C)) as [es|w] eqn:E; [|discriminate H].
    injection H as <-.
    change (col_eqs (eii_col_ren p sn C)) with (map ceq_ren (col_eqs C)).
    rewrite (en_eqs_of_col_R _ _ E).
    unfold eii_col_ren.
    cbn [col_sig col_ens col_atts col_fks col_gens col_sks col_eqs map].
    rewrite map_app, en_eqs_of_sch_R. reflexivity.
  Qed.

  Lemma diverge_R (o : diverge_opts) (sc : sch1) (C : col1) v :
    diverge_guard En1_eq_dec Fk1_eq_dec GD o sc C = run_ok v ->
    diverge_guard En1_eq_dec Fk1_eq_dec GD o sc (eii_col_ren p sn C) = run_ok v.
  Proof.
    unfold diverge_guard. intros H.
    destruct (sat_en_collage sc C) as [Z|w] eqn:EZ; [|discriminate H].
    rewrite (sat_en_collage_R _ _ _ EZ). rewrite <- H.
    unfold eii_col_ren at 1 2. cbn [col_gens col_eqs].
    rewrite (first_keys_R GD (eii_cgen_ren p) cgen_inj (col_gens Z)).
    rewrite !length_map. reflexivity.
  Qed.

  Local Abbreviation TR := (tab_ren (eii_cgen_ren p) (eii_csk_ren p sn)).

  Lemma saturate_R
      (d1 d2 : decider V Ty En1 Sym Fk1 Att1 CG CK Obj col1)
      (Hd : eii_dec_transported (eii_cterm_ren p sn) (eii_col_ren p sn) d1 d2)
      (fuel : nat) (sc : sch1) (C : col1) T :
    saturate En1_eq_dec Fk1_eq_dec GD d1 fuel sc C = run_ok T ->
    saturate En1_eq_dec Fk1_eq_dec GD d2 fuel sc (eii_col_ren p sn C) = run_ok (TR T).
  Proof.
    unfold saturate. intros H.
    destruct (sat_en_collage sc C) as [Z|w] eqn:EZ; [|discriminate H].
    rewrite (sat_en_collage_R _ _ _ EZ).
    pose proof (Hd fuel Z) as HB. unfold eii_built_rel in HB.
    destruct (d1 fuel Z) as [q1|w1]; destruct (d2 fuel (eii_col_ren p sn Z)) as [q2|w2];
      try contradiction HB; [|discriminate H].
    destruct (sat_loop En1_eq_dec Fk1_eq_dec GD q1 sc C fuel (S fuel)
                (mk_sat_state [] [] [] 0 fuel)) as [st|w] eqn:EL; [|discriminate H].
    injection H as <-.
    pose proof (sat_loop_R En1_eq_dec Fk1_eq_dec GD (eii_cgen_ren p) (eii_csk_ren p sn)
      cgen_inj q1 q2 HB sc C (eii_col_ren p sn C) fuel eq_refl (S fuel) _ _ EL) as EL2.
    assert (Ei : st_ren (eii_cgen_ren p) (eii_csk_ren p sn)
                   (mk_sat_state [] [] [] 0 fuel : sat_state V Ty En1 Sym Fk1 Att1 CG CK Obj)
                 = mk_sat_state [] [] [] 0 fuel) by reflexivity.
    rewrite Ei in EL2. rewrite EL2. reflexivity.
  Qed.

  (* ---- the whole run ---- *)

  Lemma coeval_main (TE IM OK OV NM RT OX : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (o : diverge_opts)
         (d1 d2 : decider V Ty En1 Sym Fk1 Att1 CG CK Obj col1)
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : sch2) (JT : tables2) (JA : ta2) (Q : qry)
         (out1 out2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1
                        En2 Att2 Sk Obj) :
    eii_dec_transported (eii_cterm_ren p sn) (eii_col_ren p sn) d1 d2 ->
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d1 fuel order reduction require fast XJ XQ JS JT JA Q
    = Spec.eval_coeval.cv_ok out1 ->
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d2 fuel order reduction require fast XJ XQ JS
      (eii_tables_ren p sn JT) (eii_talg_ren p sn JA) Q
    = Spec.eval_coeval.cv_ok out2 ->
    Spec.eval_coeval.cv_out_pres out2
      = eii_pres_ren p sn (Spec.eval_coeval.cv_out_pres out1)
    /\ exists f,
         Spec.eval_id_law.eil_iso Fk1_eq_dec Att1_eq_dec (Spec.rel_query.q_src Q)
           (Spec.eval_id_law.eil_coeval_view En1_eq_dec Fk1_eq_dec
              (Spec.eval_coeval.cv_out_tables out1))
           (Spec.eval_id_law.eil_coeval_view En1_eq_dec Fk1_eq_dec
              (Spec.eval_coeval.cv_out_tables out2))
           (fun w1 w2 => w2 = eii_cterm_ren p sn w1)
           f.
  Proof.
    intros Hd H1 H2.
    unfold Spec.eval_coeval.coeval_tables, Spec.eval_coeval_check.coeval_checked
      in H1, H2.
    destruct (Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
                NM_eq_dec RT_eq_dec OX_eq_dec XJ XQ); [|discriminate H1].
    destruct (Spec.base_map_comp.sch_equalsb V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                Fk2_eq_dec Att2_eq_dec Obj_eq_dec (Spec.rel_query.q_dst Q) JS);
      [|discriminate H1].
    destruct (Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q) as [P|e] eqn:EP; [|discriminate H1].
    rewrite (pres_R JS JT JA Q P EP) in H2.
    destruct (Spec.eval_coeval.coeval_collage order P) as [C|] eqn:EC;
      [|discriminate H1].
    rewrite (col_R order P C EC) in H2.
    cbv zeta in H1, H2.
    unfold saturate_guarded in H1, H2.
    destruct (diverge_guard En1_eq_dec Fk1_eq_dec GD o (Spec.rel_query.q_src Q) C)
      as [[|fk]|w] eqn:EG; [|discriminate H1|discriminate H1].
    rewrite (diverge_R o _ C _ EG) in H2.
    destruct (saturate En1_eq_dec Fk1_eq_dec GD d1 fuel (Spec.rel_query.q_src Q) C)
      as [T|w] eqn:ES; [|discriminate H1].
    rewrite (saturate_R d1 d2 Hd fuel _ C T ES) in H2.
    destruct (talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                GD KD Obj_eq_dec (Spec.rel_query.q_src Q) C T) as [A1|w];
      [|discriminate H1].
    destruct (Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
                Att1_eq_dec KD Obj_eq_dec A1 reduction) as [R1|w]; [|discriminate H1].
    destruct (Spec.base_consistency.consistency_check_sized V_eq_dec Ty_eq_dec
                Sym_eq_dec Att1_eq_dec KD Obj_eq_dec
                (Spec.eval_coeval.coeval_size En1_eq_dec (Spec.rel_query.q_src Q) T)
                require fast (Spec.base_schema.sch_ts (Spec.rel_query.q_src Q))
                (Spec.base_talg_simplify.ts_talg R1)); [|discriminate H1].
    injection H1 as <-.
    destruct (talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                GD KD Obj_eq_dec (Spec.rel_query.q_src Q) (eii_col_ren p sn C) (TR T))
      as [A2|w]; [|discriminate H2].
    destruct (Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
                Att1_eq_dec KD Obj_eq_dec A2 reduction) as [R2|w]; [|discriminate H2].
    destruct (Spec.base_consistency.consistency_check_sized V_eq_dec Ty_eq_dec
                Sym_eq_dec Att1_eq_dec KD Obj_eq_dec
                (Spec.eval_coeval.coeval_size En1_eq_dec (Spec.rel_query.q_src Q) (TR T))
                require fast (Spec.base_schema.sch_ts (Spec.rel_query.q_src Q))
                (Spec.base_talg_simplify.ts_talg R2)); [|discriminate H2].
    injection H2 as <-.
    cbn [Spec.eval_coeval.cv_out_pres Spec.eval_coeval.cv_out_tables].
    split; [reflexivity|].
    exists (fun _ x => x).
    unfold Spec.eval_id_law.eil_iso, Spec.eval_id_law.eil_coeval_view.
    cbn [Spec.eval_id_law.eil_rows Spec.eval_id_law.eil_fk Spec.eval_id_law.eil_att].
    split; [|split].
    - intros e _. exists (sat_en En1_eq_dec T e), (sat_en En1_eq_dec T e).
      split; [reflexivity|]. split; [rewrite sat_en_TR; reflexivity|].
      split; [rewrite map_id; apply Permutation_refl|].
      intros x y _ _ E; exact E.
    - intros k e e' x l1 Hk Hr Hin. injection Hr as <-.
      destruct (sat_en_in En1_eq_dec T e x Hin) as [tx Htx].
      destruct (Proofs.base_saturate.saturate_fk_total_proof V Ty En1 Sym Fk1 Att1 CG CK Obj En1_eq_dec
                  Fk1_eq_dec GD d1 fuel (Spec.rel_query.q_src Q) C T x e e' tx k ES Htx
                  (key_lookup_first_keys _ _ _ _ Hk)) as [y [ty [Hy _]]].
      exists y. split; [exact Hy | exact Hy].
    - intros a e ty x l1 Ha Hr Hin. injection Hr as <-.
      destruct (sat_en_in En1_eq_dec T e x Hin) as [tx Htx].
      assert (Hk : exists r, sat_repr T x = Some r).
      { destruct (key_lookup_keys Nat.eq_dec x (sat_rows T)) as [[e0 r] Hv].
        { apply in_map_iff. exists (x, (e, tx)). split; [reflexivity | exact Htx]. }
        exists r. unfold sat_repr. rewrite Hv. reflexivity. }
      destruct Hk as [r Hr].
      exists (t_att a r), (t_att a (Rn r)).
      rewrite sat_repr_TR, Hr. split; [reflexivity|]. split; reflexivity.
  Qed.

End CoSim.

Theorem coeval_iso_invariance_proof : coeval_iso_invariance.
Proof.
  unfold coeval_iso_invariance. intros.
  eapply coeval_main; eassumption.
Qed.

Print Assumptions coeval_iso_invariance_proof.
