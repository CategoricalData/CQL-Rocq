(* Gap G4 of the right triangle law (sd-3): Delta_M of the counit sends
   the row of sT named by a generator r of D = delta_M(J) back to r.
   Proves Proofs.sd_tri_gaps.sdt_gap_dt_gen_back.

   Route: P = sigma_M(D) is read in the model whose elements are the
   rows of J's tables JT (Proofs.sigma_pw_reflect_sem, Section Den):
   an entity e holds the rows of JT at e, a generator g of P (a row
   (en, y) of D) is the row y, a foreign key is JT's foreign key.  The
   equations of P hold there: schema equations by J's own tables
   (sat_presents of J), typeside equations have no entity-sorted side,
   and the equations of P that come from D's equations are generator,
   foreign-key or type-sorted equations of delta_inst.  Then
   P |- t_gen r = repr(x1) (sat_presents of sigma's tables, item 6)
   gives: the row x' that the counit sends repr(x1) to is snd r.
   Helpers have the prefix sdg4_; some are copied from
   Proofs/sd_tri_gap_dt_gens.v (sdg2_) and renamed. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sigma_tables Spec.sd_counit.
From CqlCoq Require Import Proofs.base_decide_sound
  Proofs.map_trans_respects_tables Proofs.sigma_pw_trans_sort
  Proofs.sigma_pw_reflect_sem Proofs.sigma_pw_reflect_tab
  Proofs.sigma_pw_reflect_m1 Proofs.sigma_pw_reflect_hs.
From CqlCoq Require Proofs.sd_tri_gaps Spec.delta_trans
  Spec.base_saturate_correct Spec.delta_inst_valid
  Proofs.base_saturate Proofs.base_saturate_correct
  Proofs.delta_inst_valid
  Proofs.delta_functor Proofs.sd_counit Proofs.sigma_pointwise
  Proofs.sigma_sat_presents Proofs.sigma_trans Proofs.sigma_pres
  Proofs.base_term Proofs.sigma_types_iff_base.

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
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Small list facts.                                                   *)
(* ------------------------------------------------------------------ *)

Lemma sdg4_assoc_in {K X : Type} (d : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  assoc_lookup d k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (d k k') as [E|E].
  - intros H. injection H as <-. subst k'. left. reflexivity.
  - intros H. right. apply IH, H.
Qed.

Lemma sdg4_assoc_of_in {K X : Type} (d : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  (forall w, In (k, w) l -> w = v) -> In (k, v) l -> assoc_lookup d k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [intros _ []|].
  intros Hu Hin. destruct (d k k') as [E|E].
  - subst k'. f_equal. apply Hu. left. reflexivity.
  - destruct Hin as [Eq|Hin]; [injection Eq as E1 _; congruence|].
    apply IH; [intros w Hw; apply Hu; right; exact Hw|exact Hin].
Qed.

Lemma sdg4_assoc_key {K X : Type} (d : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  assoc_lookup d k l = key_lookup d k l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [reflexivity|].
  destruct (d k k'); [reflexivity|exact IH].
Qed.

Lemma sdg4_F2_in_r {A B : Type} (R : A -> B -> Prop) l1 l2 b :
  Forall2 R l1 l2 -> In b l2 -> exists a, In a l1 /\ R a b.
Proof.
  intros F. induction F as [|a b' l1 l2 Hr F IH]; cbn; [contradiction|].
  intros [E|H].
  - subst b'. exists a. split; [left; reflexivity|exact Hr].
  - destruct (IH H) as [a' [Ha Hr']]. exists a'. split; [right; exact Ha|exact Hr'].
Qed.

Lemma sdg4_if_in {X : Type} (b : bool) (e l : X) :
  In e (if b then [] else [l]) -> e = l.
Proof.
  destruct b; cbn; intro H; [contradiction|].
  destruct H as [<-|[]]. reflexivity.
Qed.

(* talg_nf (base_talg.v) and sat_nf (base_saturate_correct.v) agree. *)
Lemma sdg4_talg_nf_sat_nf {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.base_talg.talg_nf Fkd Gend T t
  = Spec.base_saturate_correct.sat_nf Fkd Gend T t.
Proof.
  induction t; cbn [Spec.base_talg.talg_nf Spec.base_saturate_correct.sat_nf];
    try reflexivity.
  all: rewrite IHt; reflexivity.
Qed.

(* A term whose head is a typeside symbol, a labelled null or an
   external value. *)
Definition sdg4_nent {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  match t with
  | t_sym _ _ | t_sk _ | t_obj _ _ => True
  | _ => False
  end.

Lemma sdg4_nent_inr {V Ty En Sym Fk Att Gen Sk Obj : Type}
    {Vd   : forall x y : V,   {x = y} + {x <> y}}
    {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}
    {Symd : forall x y : Sym, {x = y} + {x <> y}}
    {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}
    {Attd : forall x y : Att, {x = y} + {x <> y}}
    {Gend : forall x y : Gen, {x = y} + {x <> y}}
    {Skd  : forall x y : Sk,  {x = y} + {x <> y}}
    {Objd : forall x y : Obj, {x = y} + {x <> y}}
    {End  : forall x y : En,  {x = y} + {x <> y}}
    (C : collage V Ty En Sym Fk Att Gen Sk Obj) c
    (t : term V Ty Sym Fk Att Gen Sk Obj) e :
  sdg4_nent t ->
  kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms (col_to_kb C)) c t
  = Some (inr e) -> False.
Proof.
  intros Hn H.
  destruct (hd_inr C c t e H) as [[x E]|[[g E]|[k [u E]]]]; subst t; exact Hn.
Qed.

(* A path of foreign keys walked in tables. *)
Fixpoint sdg4_walk {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (p : list Fk) (x : nat)
    : option nat :=
  match p with
  | [] => Some x
  | k :: p' =>
      match sat_fk Fkd T k x with
      | Some y => sdg4_walk Fkd T p' y
      | None => None
      end
  end.

(* ------------------------------------------------------------------ *)
(* The model: rows of J's tables.                                      *)
(* ------------------------------------------------------------------ *)

Section Model.
  Context {V Ty En Sym Fk Att Gen Sk Obj GenP SkP : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gd   : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sd   : forall x y : Sk,  {x = y} + {x <> y}.
  Variable GPd  : forall x y : GenP, {x = y} + {x <> y}.
  Variable SPd  : forall x y : SkP, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tmP := (term V Ty Sym Fk Att GenP SkP Obj).
  Local Abbreviation tmJ := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation stm := (sch_term V Ty Sym Fk Att Obj).

  Variable J : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable P : inst_pres V Ty En Sym Fk Att GenP SkP Obj.
  Variable gid : GenP -> nat.

  Definition sdg4_el (e : En) (x : nat) : Prop :=
    exists t, In (x, (e, t)) (sat_rows JT).
  Definition sdg4_Gi (g : GenP) (x : nat) : Prop := x = gid g.
  Definition sdg4_Fi (k : Fk) (b a : nat) : Prop := sat_fk Fkd JT k b = Some a.

  Local Notation thP := (col_to_kb (inst_collage P)).
  Local Notation thJ := (col_to_kb (inst_collage J)).
  Local Notation ksP c t :=
    (kb_sort Vd Tyd Symd Fkd Attd GPd SPd Objd End (kb_syms thP) c t).
  Local Notation ksJ c t :=
    (kb_sort Vd Tyd Symd Fkd Attd Gd Sd Objd End (kb_syms thJ) c t).
  Local Notation symP h :=
    (sym_lookup Ty En Sym Fk Att GenP SkP Obj Tyd Symd Fkd Attd GPd SPd Objd h
       (kb_syms thP)).
  Local Notation denP rho t := (den nat sdg4_Gi sdg4_Fi rho t).
  Local Notation validP rho c :=
    (valid (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fkd := Fkd) (Attd := Attd)
       (Gend := GPd) (Skd := SPd) (Objd := Objd) (End := End)
       thP nat sdg4_el eq rho c).

  Lemma sdg4_den_path (p : list Fk) : forall (t : tmP) rho a,
    denP rho (apply_path p t) a ->
    exists b, denP rho t b /\ sdg4_walk Fkd JT p b = Some a.
  Proof.
    unfold apply_path. induction p as [|k p IH]; intros t rho a H; cbn [fold_left] in H.
    - exists a. split; [exact H|reflexivity].
    - destruct (IH _ _ _ H) as [b [Hb Hw]].
      destruct Hb as [c [Hc Hf]].
      exists c. split; [exact Hc|]. cbn [sdg4_walk].
      unfold sdg4_Fi in Hf. rewrite Hf. exact Hw.
  Qed.

  Variable JP : Spec.base_saturate_correct.sat_presents Vd Tyd Symd Fkd Attd Gd Sd Objd End J JT.
  Variable HPsch : inst_sch P = inst_sch J.
  Variable HgenP : forall g e, In (g, e) (inst_gens P) ->
    exists t, In (gid g, (e, t)) (sat_rows JT).

  Lemma sdg4_fks : col_fks (inst_collage P) = col_fks (inst_collage J).
  Proof. cbn [inst_collage col_fks sch_collage]. rewrite HPsch. reflexivity. Qed.

  Lemma sdg4_tys : kb_tys thP = kb_tys thJ.
  Proof.
    cbn [kb_tys col_to_kb]. unfold kb_tys_of, inst_collage.
    cbn [col_sig col_ens sch_collage]. rewrite HPsch. reflexivity.
  Qed.

  Lemma sdg4_fkP : forall k, symP (h_fk k) =
    match assoc_lookup Fkd k (col_fks (inst_collage J)) with
    | Some (a, b) => Some ([inr a], inr b)
    | None => None
    end.
  Proof. intro k. rewrite ks_fk, sdg4_fks. reflexivity. Qed.

  Lemma sdg4_fk_tot_J : forall k e1 e2 x,
    assoc_lookup Fkd k (col_fks (inst_collage J)) = Some (e1, e2) ->
    sdg4_el e1 x -> exists y, sat_fk Fkd JT k x = Some y /\ sdg4_el e2 y.
  Proof.
    intros k e1 e2 x Hk [t Ht].
    destruct JP as [_ [JRow [_ [_ [JFk _]]]]].
    destruct (JFk x e1 e2 t k Ht) as [y [r' [Hy [Hr' _]]]].
    - unfold Spec.base_saturate_correct.pres_en_term, sort_of, Spec.base_saturate_correct.col_theory.
      apply (ksort_fk_intro _ _ _ _ (inr e1)).
      + rewrite ks_fk, Hk. reflexivity.
      + exact (JRow _ _ _ Ht).
    - exists y. split; [exact Hy|exists r'; exact Hr'].
  Qed.

  Lemma sdg4_no_sym : forall f ss e, symP (h_sym f) = Some (ss, inr e) -> False.
  Proof.
    intros f ss e H. apply lk_in in H.
    destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.
  Lemma sdg4_no_att : forall f ss e, symP (h_att f) = Some (ss, inr e) -> False.
  Proof.
    intros f ss e H. apply lk_in in H.
    destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.
  Lemma sdg4_no_sk : forall f ss e, symP (h_sk f) = Some (ss, inr e) -> False.
  Proof.
    intros f ss e H. apply lk_in in H.
    destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.
  Lemma sdg4_no_obj : forall o ty ss e, symP (h_obj o ty) = Some (ss, inr e) -> False.
  Proof.
    intros o ty ss e H. apply lk_in in H.
    destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.

  Lemma sdg4_gen_ok : forall g e, symP (h_gen g) = Some ([], inr e) ->
    good nat sdg4_el eq e (sdg4_Gi g).
  Proof.
    intros g e H. rewrite ks_gen in H.
    cbn [inst_collage col_gens sch_collage app] in H.
    destruct (assoc_lookup GPd g (inst_gens P)) as [e0|] eqn:E; [|discriminate H].
    injection H as <-. apply sdg4_assoc_in in E.
    destruct (HgenP _ _ E) as [t Ht].
    split; [|split].
    - exists (gid g). split; [reflexivity|exists t; exact Ht].
    - intros a Ha. unfold sdg4_Gi in Ha. subst a. exists t. exact Ht.
    - intros a b Ha Hb. unfold sdg4_Gi in Ha, Hb. congruence.
  Qed.

  Lemma sdg4_fk_shape : forall k s0 e,
    symP (h_fk k) = Some ([s0], inr e) -> exists e1, s0 = inr e1.
  Proof.
    intros k s0 e H. rewrite ks_fk in H.
    destruct (assoc_lookup Fkd k (col_fks (inst_collage P))) as [[a b]|];
      [|discriminate H].
    exists a. congruence.
  Qed.

  Lemma sdg4_fk_tot : forall k e1 e2 b,
    symP (h_fk k) = Some ([inr e1], inr e2) -> sdg4_el e1 b ->
    exists a, sdg4_Fi k b a /\ sdg4_el e2 a.
  Proof.
    intros k e1 e2 b H Hb. rewrite sdg4_fkP in H.
    destruct (assoc_lookup Fkd k (col_fks (inst_collage J))) as [[x y]|] eqn:E;
      [|discriminate H].
    assert (x = e1 /\ y = e2) as [-> ->] by (split; congruence).
    exact (sdg4_fk_tot_J _ _ _ _ E Hb).
  Qed.

  Lemma sdg4_fk_el : forall k e1 e2 b a,
    symP (h_fk k) = Some ([inr e1], inr e2) -> sdg4_el e1 b ->
    sdg4_Fi k b a -> sdg4_el e2 a.
  Proof.
    intros k e1 e2 b a H Hb Hf.
    destruct (sdg4_fk_tot _ _ _ _ H Hb) as [a' [Ha' He]].
    unfold sdg4_Fi in Hf, Ha'. rewrite Hf in Ha'. injection Ha' as <-. exact He.
  Qed.

  Lemma sdg4_fk_fun : forall k e1 e2 b b' a a',
    symP (h_fk k) = Some ([inr e1], inr e2) -> sdg4_el e1 b -> sdg4_el e1 b' ->
    b = b' -> sdg4_Fi k b a -> sdg4_Fi k b' a' -> a = a'.
  Proof.
    intros k e1 e2 b b' a a' _ _ _ <- Hf Hf'. unfold sdg4_Fi in Hf, Hf'. congruence.
  Qed.

  (* Schema equations: a side, lifted to P and read in the model, is
     the row the tables give for the side lifted to J with the
     variable replaced by a representative t0. *)
  Lemma sdg4_sch_side (v : V) (en0 : En) (t0 : tmJ) (x0 : nat) rho :
    ksJ [] t0 = Some (inr en0) ->
    Spec.base_saturate_correct.sat_nf Fkd Gd JT t0 = Some x0 ->
    (forall a, rho v a -> a = x0) ->
    forall (t : stm) e,
      ksP [(v, inr en0)] (col_sch_lift t) = Some (inr e) ->
      ksJ [(v, inr en0)] (col_sch_lift t) = Some (inr e) /\
      ksJ [] (tm_subst (fun _ => t0) (col_sch_lift t)) = Some (inr e) /\
      (forall a, denP rho (col_sch_lift (Gen := GenP) (Sk := SkP) t) a ->
         Spec.base_saturate_correct.sat_nf Fkd Gd JT
           (tm_subst (fun _ => t0) (col_sch_lift t)) = Some a).
  Proof.
    intros H0 N0 Hr t. induction t as [y|f args|a0 u IH|k u IH|g|g|o ty]; intros e H;
      cbn [col_sch_lift] in H |- *.
    - apply lookup1 in H. destruct H as [-> E]. injection E as ->.
      split; [|split].
      + cbn. destruct (Vd v v) as [_|n]; [reflexivity|exfalso; apply n; reflexivity].
      + exact H0.
      + intros a Ha. rewrite (Hr a Ha). exact N0.
    - exfalso. destruct (hd_inr _ _ _ _ H) as [[x E]|[[g E]|[k [u E]]]]; discriminate.
    - exfalso. destruct (hd_inr _ _ _ _ H) as [[x E]|[[g E]|[k [u' E]]]]; discriminate.
    - apply ksort_fk_inv in H. destruct H as [s0 [H1 H2]].
      rewrite sdg4_fkP in H1.
      destruct (assoc_lookup Fkd k (col_fks (inst_collage J))) as [[e1 e2]|] eqn:Ek;
        [|discriminate H1].
      assert (s0 = inr e1 /\ e2 = e) as [-> ->] by (split; congruence).
      destruct (IH e1 H2) as [A1 [A2 A3]].
      split; [|split].
      + apply (ksort_fk_intro _ _ _ _ (inr e1)); [rewrite ks_fk, Ek; reflexivity|exact A1].
      + cbn [tm_subst].
        apply (ksort_fk_intro _ _ _ _ (inr e1)); [rewrite ks_fk, Ek; reflexivity|exact A2].
      + intros a [b [Hb Hf]]. cbn [tm_subst Spec.base_saturate_correct.sat_nf].
        rewrite (A3 b Hb). exact Hf.
    - destruct g.
    - destruct g.
    - exfalso. destruct (hd_inr _ _ _ _ H) as [[x E]|[[g E]|[k [u E]]]]; discriminate.
  Qed.

  Lemma sdg4_eq_sch : forall c l r e rho a a',
    In (c, l, r) (map col_eq_to_kb (map sch_eq_to_col (sch_eqs (inst_sch P)))) ->
    ctx_declared thP c ->
    ksP c l = Some (inr e) -> ksP c r = Some (inr e) ->
    validP rho c -> denP rho l a -> denP rho r a' -> a = a'.
  Proof.
    intros c l r e rho a a' Hin Hd Hl Hr Hv Ha Ha'.
    rewrite map_map in Hin. apply in_map_iff in Hin. destruct Hin as [q [Eq Hq]].
    unfold col_eq_to_kb, sch_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
    injection Eq as <- <- <-.
    destruct (Hv (sch_eq_var q) (sch_eq_en q)) as [[x0 [Hx0 [t0 Ht0]]] [_ Hpair]].
    { unfold sort_of. cbn.
      destruct (Vd (sch_eq_var q) (sch_eq_var q)) as [_|n];
        [reflexivity|exfalso; apply n; reflexivity]. }
    destruct JP as [JNd [JRow [JNf [JUn _]]]].
    pose proof (JRow _ _ _ Ht0) as Ht0s.
    destruct (JNf _ _ Ht0s) as [x1 [R1 [N1 [HR1 P1]]]].
    assert (E1 : x1 = x0).
    { apply (JUn x1 x0 _ _ R1 t0 HR1 Ht0). apply pv_symm. exact P1. }
    subst x1.
    assert (Hr0 : forall a0, rho (sch_eq_var q) a0 -> a0 = x0).
    { intros a0 Ha0. exact (Hpair a0 x0 Ha0 Hx0). }
    destruct (sdg4_sch_side _ _ _ _ rho Ht0s N1 Hr0 _ e Hl) as [Kl [Sl Dl]].
    destruct (sdg4_sch_side _ _ _ _ rho Ht0s N1 Hr0 _ e Hr) as [Kr [Sr Dr]].
    assert (Hax : provable Vd Tyd Symd Fkd Attd Gd Sd Objd End thJ
              [(sch_eq_var q, inr (sch_eq_en q))]
              (col_sch_lift (Gen := Gen) (Sk := Sk) (sch_eq_lhs q))
              (col_sch_lift (Gen := Gen) (Sk := Sk) (sch_eq_rhs q))).
    { apply (pv_ax _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ thJ _ _ _ (inr e)).
      - change (kb_eqs thJ) with
          (map (col_eq_to_kb (Gen := Gen) (Sk := Sk)) (col_eqs (inst_collage J))).
        apply in_map_iff. exists (sch_eq_to_col q). split; [reflexivity|].
        unfold inst_collage. cbn [col_eqs].
        apply in_or_app. left. cbn [sch_collage col_eqs].
        apply in_or_app. left. apply in_map. rewrite <- HPsch. exact Hq.
      - intros z s0 Hz. rewrite <- sdg4_tys. exact (Hd z s0 Hz).
      - exact Kl.
      - exact Kr. }
    assert (Hm : ctx_morphism Vd Tyd Symd Fkd Attd Gd Sd Objd End thJ []
              [(sch_eq_var q, inr (sch_eq_en q))] (fun _ : V => t0)).
    { intros z s0 Hz. unfold sort_of in Hz. apply lookup1 in Hz.
      destruct Hz as [_ ->]. exact Ht0s. }
    pose proof (pv_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ thJ []
                  [(sch_eq_var q, inr (sch_eq_en q))] _ _ (fun _ : V => t0) Hax
                  ltac:(apply ctx_decl_nil) Hm) as Hsub.
    destruct (JNf _ _ Sl) as [y1 [Q1 [M1 [HQ1 PQ1]]]].
    destruct (JNf _ _ Sr) as [y2 [Q2 [M2 [HQ2 PQ2]]]].
    rewrite (Dl a Ha) in M1. rewrite (Dr a' Ha') in M2.
    injection M1 as <-. injection M2 as <-.
    apply (JUn a a' _ _ Q1 Q2 HQ1 HQ2).
    eapply pv_trans; [apply pv_symm; exact PQ1|].
    eapply pv_trans; [exact Hsub|exact PQ2].
  Qed.

  Lemma sdg4_eq_ts : forall c l r e,
    In (c, l, r) (map col_eq_to_kb (map ts_eq_to_col (ts_eqs (sch_ts (inst_sch P))))) ->
    ksP c l = Some (inr e) -> False.
  Proof.
    intros c l r e Hin Hl.
    rewrite map_map in Hin. apply in_map_iff in Hin. destruct Hin as [q [Eq _]].
    unfold col_eq_to_kb, ts_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
    injection Eq as <- <- <-.
    apply (ts_side_not_inr (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fkd := Fkd)
             (Attd := Attd) (Gend := GPd) (Skd := SPd) (Objd := Objd) (End := End)
             (inst_collage P) [] (ts_eq_ctx q) (ts_eq_lhs q) e objlits_nil).
    rewrite app_nil_r. exact Hl.
  Qed.

  Lemma sdg4_eqs_split : forall x, In x (kb_eqs thP) ->
    In x (map col_eq_to_kb (map sch_eq_to_col (sch_eqs (inst_sch P)))) \/
    In x (map col_eq_to_kb (map ts_eq_to_col (ts_eqs (sch_ts (inst_sch P))))) \/
    In x (map col_eq_to_kb (map inst_eq_to_col (inst_eqs P))).
  Proof.
    intros x H.
    change (kb_eqs thP) with (map col_eq_to_kb (col_eqs (inst_collage P))) in H.
    unfold inst_collage, sch_collage in H. cbn [col_eqs] in H.
    rewrite !map_app, !in_app_iff in H. tauto.
  Qed.

  (* The equations of P that come from its instance part. *)
  Variable Hinst : forall q e rho a a', In q (inst_eqs P) ->
    ksP [] (ieq_lhs q) = Some (inr e) -> ksP [] (ieq_rhs q) = Some (inr e) ->
    denP rho (ieq_lhs q) a -> denP rho (ieq_rhs q) a' -> a = a'.

  Lemma sdg4_eqs_ok : forall c l r e rho a a',
    In (c, l, r) (kb_eqs thP) -> ctx_declared thP c ->
    ksP c l = Some (inr e) -> ksP c r = Some (inr e) ->
    validP rho c -> denP rho l a -> denP rho r a' -> a = a'.
  Proof.
    intros c l r e rho a a' Hin Hd Hl Hr Hv Ha Ha'.
    destruct (sdg4_eqs_split _ Hin) as [H|[H|H]].
    - exact (sdg4_eq_sch _ _ _ _ _ _ _ H Hd Hl Hr Hv Ha Ha').
    - destruct (sdg4_eq_ts _ _ _ _ H Hl).
    - rewrite map_map in H. apply in_map_iff in H. destruct H as [q [Eq Hq]].
      unfold col_eq_to_kb, inst_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
      injection Eq as <- <- <-.
      exact (Hinst q e rho a a' Hq Hl Hr Ha Ha').
  Qed.

  Lemma sdg4_sound : forall t t' e rho a a',
    provable Vd Tyd Symd Fkd Attd GPd SPd Objd End thP [] t t' ->
    ksP [] t = Some (inr e) -> denP rho t a -> denP rho t' a' -> a = a'.
  Proof.
    intros t t' e rho a a' H Ht Ha Ha'.
    apply (sound (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fkd := Fkd) (Attd := Attd)
             (Gend := GPd) (Skd := SPd) (Objd := Objd) (End := End)
             thP nat sdg4_el eq sdg4_Gi sdg4_Fi
             (fun a b => @eq_sym nat a b) (fun a b c => @eq_trans nat a b c)
             sdg4_no_sym sdg4_no_att sdg4_no_sk sdg4_no_obj sdg4_gen_ok
             sdg4_fk_shape sdg4_fk_tot sdg4_fk_el sdg4_fk_fun sdg4_eqs_ok
             [] t t' H e rho a a' Ht).
    - intros x e0 Hx. discriminate Hx.
    - exact Ha.
    - exact Ha'.
  Qed.

End Model.

(* ------------------------------------------------------------------ *)
(* The equations of delta_inst.                                        *)
(* ------------------------------------------------------------------ *)

Lemma sdg4_embed_nent {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (w : talg_term V Ty Sym Sk Att2 Obj) e :
  delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj w = dl_ok e ->
  sdg4_nent e.
Proof.
  destruct w as [v|f args|a u|k u|g|s|o ty]; intro H.
  - discriminate H.
  - rewrite Proofs.delta_inst_valid.EMB_sym in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [es [_ He]].
    cbn beta in He. injection He as <-. exact I.
  - destruct a.
  - destruct k.
  - destruct g.
  - cbn in H. injection H as <-. exact I.
  - cbn in H. injection H as <-. exact I.
Qed.

Lemma sdg4_trans_nent {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (t : term V Ty Sym Fk1 Att1 Gen Sk Obj) t' :
  map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok t' ->
  sdg4_nent t -> sdg4_nent t'.
Proof.
  destruct t as [x|f args|a u|k u|g|s|o ty]; intros H Hn; try (hnf in Hn; contradiction).
  - rewrite Proofs.sigma_types_iff_base.map_trans_sym in H.
    match type of H with (match ?X with _ => _ end) = _ =>
      destruct X as [rs|e] eqn:Hm; [|discriminate H] end.
    injection H as <-. exact I.
  - cbn in H. injection H as <-. exact I.
  - cbn in H. injection H as <-. exact I.
Qed.

Section DE.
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
Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
Variable JA : talg V Ty Sym Sk Att2 Obj.

Lemma sdg4_path_walk (p : list Fk2) : forall x z,
  delta_path V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2_eq_dec JT p x
  = dl_ok z -> sdg4_walk Fk2_eq_dec JT p x = Some z.
Proof.
  induction p as [|k p IH]; intros x z H; cbn in H |- *.
  - injection H as <-. reflexivity.
  - destruct (sat_fk Fk2_eq_dec JT k x) as [y|]; [|discriminate H].
    exact (IH y z H).
Qed.

Lemma sdg4_row_cls r en d :
  delta_row_data V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M JT JA r en = dl_ok d ->
  forall q, In q (snd d) ->
    (exists f r1 q0 path, ieq_lhs q = t_fk f (t_gen r) /\ ieq_rhs q = t_gen r1 /\
       map_fk_img Fk1_eq_dec M f = Some (q0, path) /\
       sdg4_walk Fk2_eq_dec JT path (snd r) = Some (snd r1)) \/
    sdg4_nent (ieq_rhs q).
Proof.
  unfold delta_row_data, dl_bind. intro H.
  destruct (dl_map _ (fks_from _ _ _ _)) as [fks|w] eqn:Hf; [|discriminate].
  destruct (dl_map _ (atts_from _ _ _ _)) as [atts|w] eqn:Ha; [|discriminate].
  cbv zeta in H. injection H as <-. cbn [snd]. intros q Hq.
  apply in_app_iff in Hq. destruct Hq as [Hq|Hq].
  - apply in_flat_map in Hq. destruct Hq as [p [Hp Hq]]. cbn beta in Hq.
    unfold delta_eq_if in Hq. apply sdg4_if_in in Hq. subst q.
    left. cbn [ieq_lhs ieq_rhs].
    destruct (sdg4_F2_in_r _ _ _ _
      (Proofs.delta_inst_valid.dl_map_forall2 _ _ _ Hf) Hp) as [x [_ Hx]].
    cbn beta in Hx.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hx) as [y [Hy H1]].
    cbn beta in H1. injection H1 as <-. cbn [fst snd].
    unfold delta_fk in Hy.
    destruct (map_fk_img Fk1_eq_dec M (fst x)) as [[q0 path]|] eqn:Hk;
      [|discriminate Hy].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hy) as [z [Hz H2]].
    cbn beta in H2.
    destruct (key_lookup Fk1_eq_dec (fst x) (sch_fks (map_src M))) as [[a en']|];
      [|discriminate H2].
    injection H2 as <-.
    exists (fst x), (en', z), q0, path.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Hk|].
    exact (sdg4_path_walk _ _ _ Hz).
  - apply in_flat_map in Hq. destruct Hq as [p [Hp Hq]]. cbn beta in Hq.
    unfold delta_eq_if in Hq. apply sdg4_if_in in Hq. subst q.
    right. cbn [ieq_rhs].
    destruct (sdg4_F2_in_r _ _ _ _
      (Proofs.delta_inst_valid.dl_map_forall2 _ _ _ Ha) Hp) as [x [_ Hx]].
    cbn beta in Hx.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hx) as [v [_ H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [e [He H2]].
    cbn beta in H2. injection H2 as <-. cbn [snd].
    exact (sdg4_embed_nent _ _ He).
Qed.

Lemma sdg4_delta_cls o :
  delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M JT JA = dl_ok o ->
  forall q, In q (inst_eqs (dlo_pres o)) ->
    (exists g, ieq_lhs q = t_gen g /\ ieq_rhs q = t_gen g) \/
    (exists f r0 r1 q0 path, ieq_lhs q = t_fk f (t_gen r0) /\ ieq_rhs q = t_gen r1 /\
       map_fk_img Fk1_eq_dec M f = Some (q0, path) /\
       sdg4_walk Fk2_eq_dec JT path (snd r0) = Some (snd r1)) \/
    sdg4_nent (ieq_rhs q).
Proof.
  intro H0.
  unfold Spec.delta_inst.delta_inst, dl_bind in H0.
  unfold Spec.delta_inst.delta_rows, dl_bind in H0.
  destruct (dl_map _ (Spec.base_schema.sch_ens _)) as [ls|w]; [|discriminate].
  destruct (dl_map _ (concat ls)) as [data|w] eqn:Hd; [|discriminate].
  destruct (dl_map _ (talg_eqs JA)) as [e1|w] eqn:He; [|discriminate].
  destruct (dl_map _ (talg_sks JA)) as [e2|w] eqn:Hs; [|discriminate].
  cbv zeta in H0. injection H0 as <-. cbn [dlo_pres inst_eqs]. intros q Hq.
  apply in_app_iff in Hq. destruct Hq as [Hq|Hq].
  { apply in_flat_map in Hq. destruct Hq as [p [_ Hq]]. cbn beta in Hq.
    unfold delta_eq_if in Hq. apply sdg4_if_in in Hq. subst q.
    left. exists (fst p). split; reflexivity. }
  apply in_app_iff in Hq. destruct Hq as [Hq|Hq].
  { apply in_flat_map in Hq. destruct Hq as [d [Hdd Hq]].
    destruct (sdg4_F2_in_r _ _ _ _
      (Proofs.delta_inst_valid.dl_map_forall2 _ _ _ Hd) Hdd) as [p [_ Hp]].
    cbn beta in Hp.
    destruct (sdg4_row_cls _ _ _ Hp q Hq) as [[f [r1 [q0 [path X]]]]|X].
    - right. left. exists f, (fst p), r1, q0, path. exact X.
    - right. right. exact X. }
  right. right.
  apply in_app_iff in Hq. destruct Hq as [Hq|Hq].
  { apply in_concat in Hq. destruct Hq as [l [Hl Hq]].
    destruct (sdg4_F2_in_r _ _ _ _
      (Proofs.delta_inst_valid.dl_map_forall2 _ _ _ He) Hl) as [x [_ Hx]].
    cbn beta in Hx.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hx) as [a [Ha H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [b [Hb H2]].
    cbn beta in H2. injection H2 as <-.
    unfold delta_eq_if in Hq. apply sdg4_if_in in Hq. subst q. cbn [ieq_rhs].
    exact (sdg4_embed_nent _ _ Hb). }
  { apply in_concat in Hq. destruct Hq as [l [Hl Hq]].
    destruct (sdg4_F2_in_r _ _ _ _
      (Proofs.delta_inst_valid.dl_map_forall2 _ _ _ Hs) Hl) as [x [_ Hx]].
    cbn beta in Hx.
    cbn [delta_embed] in Hx. injection Hx as <-.
    unfold delta_eq_if in Hq. apply sdg4_if_in in Hq. subst q. cbn [ieq_rhs].
    exact I. }
Qed.

End DE.

(* The instance equations of sigma_M(D) hold in the model. *)
Lemma sdg4_inst_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (JA : talg V Ty Sym Sk Att2 Obj)
    (o : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
    (HD : delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M JT JA
      = dl_ok o)
    (P : inst_pres V Ty En2 Sym Fk2 Att2 (delta_row En1) (talg_gen Sk Att2) Obj)
    (Heqs : Forall2
       (fun q q' =>
          map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q)
            = tr_ok (ieq_lhs q') /\
          map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q)
            = tr_ok (ieq_rhs q'))
       (inst_eqs (dlo_pres o)) (inst_eqs P)) :
  forall q e rho a a', In q (inst_eqs P) ->
    kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec (kb_syms (col_to_kb (inst_collage P))) [] (ieq_lhs q)
      = Some (inr e) ->
    kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec (kb_syms (col_to_kb (inst_collage P))) [] (ieq_rhs q)
      = Some (inr e) ->
    den nat (sdg4_Gi snd) (sdg4_Fi Fk2_eq_dec JT) rho (ieq_lhs q) a ->
    den nat (sdg4_Gi snd) (sdg4_Fi Fk2_eq_dec JT) rho (ieq_rhs q) a' -> a = a'.
Proof.
  intros q' e rho a a' Hq' Hl Hr Ha Ha'.
  destruct (sdg4_F2_in_r _ _ _ _ Heqs Hq') as [q [Hq [Tl Tr]]].
  destruct (sdg4_delta_cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec M JT JA o HD q Hq)
    as [[g [El Er]]|[[f [r0 [r1 [q0 [path [El [Er [Hk Hw]]]]]]]]|Hn]].
  - rewrite El in Tl. rewrite Er in Tr. cbn in Tl, Tr.
    injection Tl as Tl. injection Tr as Tr.
    rewrite <- Tl in Ha. rewrite <- Tr in Ha'.
    change (a = snd g) in Ha. change (a' = snd g) in Ha'. congruence.
  - rewrite El in Tl. rewrite Er in Tr. cbn [map_trans_term] in Tl.
    rewrite Hk in Tl. injection Tl as Tl. cbn in Tr. injection Tr as Tr.
    rewrite <- Tl in Ha. rewrite <- Tr in Ha'.
    apply sdg4_den_path in Ha. destruct Ha as [b [Hb Hw']].
    change (b = snd r0) in Hb. subst b.
    change (a' = snd r1) in Ha'. congruence.
  - exfalso.
    exact (sdg4_nent_inr _ [] _ e (sdg4_trans_nent _ _ _ M _ _ Tr Hn) Hr).
Qed.

(* The image under h of a term, read in J's tables, is the model's
   value of the term. *)
Lemma sdg4_den_img (En1 Fk1 Att1 : Type)
    {V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Fkd : forall x y : Fk2, {x = y} + {x <> y})
    (G1d : forall x y : Gen1, {x = y} + {x <> y})
    (G2d : forall x y : Gen2, {x = y} + {x <> y})
    (h : transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
    (T : sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)
    (gid : Gen1 -> nat)
    (Hg : forall g u, tf_gen_img G1d h g = Some u ->
       Spec.base_talg.talg_nf Fkd G2d T u = Some (gid g)) :
  forall a b z rho,
    Spec.delta_trans.dt_trans0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen1 Sk1 Gen2 Sk2 Obj G1d h a = Spec.delta_trans.dtr_ok b ->
    Spec.base_talg.talg_nf Fkd G2d T b = Some z ->
    den nat (sdg4_Gi gid) (sdg4_Fi Fkd T) rho a z.
Proof.
  intros a; induction a as [v|f args|a0 u IHu|kf u IHu|g|s0|o ty];
    intros b z rho H Hz; cbn [Spec.delta_trans.dt_trans0] in H; try discriminate H.
  - destruct (Spec.delta_trans.dt_trans0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj G1d h u) as [c|w] eqn:Ec in H;
      cbn [Spec.delta_trans.dt_bind] in H; [|discriminate H].
    injection H as <-. cbn [Spec.base_talg.talg_nf] in Hz.
    destruct (Spec.base_talg.talg_nf Fkd G2d T c) as [x|] eqn:Ex; [|discriminate Hz].
    exists x. split; [exact (IHu c x rho Ec Ex)|exact Hz].
  - destruct (tf_gen_img G1d h g) as [u|] eqn:Eu; [|discriminate H].
    injection H as <-. change (z = gid g). pose proof (Hg g u Eu) as E. congruence.
Qed.



Lemma sdt_gap_dt_gen_back_proof : Proofs.sd_tri_gaps.sdt_gap_dt_gen_back.
Proof.
  unfold Proofs.sd_tri_gaps.sdt_gap_dt_gen_back.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dJ fuelJ oA dA fuelA M J JT JA D s
    HMok HMr HJon HdJ HdA HJT HJA HD Hs k Hk r en x1 p b Hr Hx1 Hp Hb.
  pose proof (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M J JT JA k Hk) as Ends.
  cbv zeta in Ends. destruct Ends as [HD' [Hs' _]].
  rewrite HD in HD'. injection HD' as ED. subst D.
  rewrite Hs in Hs'. injection Hs' as Es. subst s.
  (* J's tables present J *)
  assert (HJP : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                  Obj_eq_dec En2_eq_dec J JT).
  { pose proof HJT as HS'.
    unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in HS'.
    destruct (Spec.base_saturate.sat_en_collage (inst_sch J) (inst_collage J))
      as [Zs|w] eqn:HZ; [|cbn in HS'; discriminate HS'].
    destruct (dJ fuelJ Zs) as [q|w] eqn:Hq; [|cbn in HS'; discriminate HS'].
    exact (Proofs.base_saturate_correct.saturate_correct_proof V Ty En2 Sym
             Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
             Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ fuelJ
             J Zs q JT HZ Hq (HdJ fuelJ Zs q Hq) HJT). }
  pose proof HJP as HJPc.
  destruct HJP as [JNd [JRow [JNf [JUn _]]]].
  (* the sigma tables present the sigma presentation *)
  pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                Obj_eq_dec oA dA fuelA M _ _ HdA Hs) as SP.
  destruct SP as [SNd [SRow [SNf [SUn [SFk SGen]]]]].
  pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                Obj_eq_dec oA dA fuelA M _ _ Hs) as SPo.
  apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in SPo.
  destruct SPo as [Hsch [_ [HF2 Heqs]]].
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ _ HD)
    as [EDg _].
  (* the generators of D *)
  assert (Hrow : forall r0 e0,
    In (r0, e0) (inst_gens (dlo_pres (Spec.sd_counit.sdo_delta k))) ->
    exists e2 y, map_en_img En1_eq_dec M e0 = Some e2 /\
      In y (sat_en En2_eq_dec JT e2) /\ r0 = (e0, y)).
  { intros r0 e0 H0. rewrite EDg in H0.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ _ r0 e0 HD)
                H0)
      as [_ [e2 [y [A1 [A2 A3]]]]].
    exists e2, y. split; [exact A1|split; [exact A2|exact A3]]. }
  destruct (Hrow r en Hr) as [en2 [y [Hme [Hy Er]]]].
  assert (Hlk : assoc_lookup (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) r
                  (inst_gens (dlo_pres (Spec.sd_counit.sdo_delta k))) = Some en).
  { apply sdg4_assoc_of_in; [|exact Hr].
    intros w Hw. destruct (Hrow r w Hw) as [w2 [y2 [_ [_ E]]]].
    rewrite Er in E. injection E as E1 _. symmetry. exact E1. }
  destruct (Proofs.sigma_pw_trans_sort.lk_gen_forall2
              (Gend := Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
              _ (map_en_img En1_eq_dec M) _ _ HF2 r en Hlk) as [en2' [Hlk2 Hme2]].
  rewrite Hme in Hme2. injection Hme2 as <-.
  (* r is a term of en2 in P *)
  assert (Hpe : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                  (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                  Obj_eq_dec En2_eq_dec
                  (Spec.sigma_tables.sgt_out_pres (Spec.sd_counit.sdo_sigma k))
                  en2 (t_gen r)).
  { unfold Spec.base_saturate_correct.pres_en_term, sort_of,
      Spec.base_saturate_correct.col_theory.
    cbn [kb_sort]. rewrite Proofs.sigma_pw_trans_sort.ks_gen.
    cbn [inst_collage col_gens sch_collage app]. rewrite Hlk2. reflexivity. }
  destruct (SGen r en2 Hpe) as [x [r'' [Hx [Hrow'' Hprov]]]].
  rewrite Hx1 in Hx. injection Hx as Ex. subst x.
  pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ SNd Hrow'') as Hrepr.
  (* the image *)
  destruct p as [pr pe]. cbn [fst] in Hp. subst pr.
  unfold Spec.delta_trans.delta_trans_gen in Hb. cbn [fst snd] in Hb.
  rewrite Hrepr in Hb.
  cbn [Spec.delta_inst.dl_of_option Spec.delta_trans.dt_of_src
       Spec.delta_trans.dt_bind] in Hb.
  match type of Hb with
  | context [Spec.delta_trans.dt_trans0 ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9
               ?a10 ?a11 ?a12 ?a13 ?a14 ?a15 ?a16 r''] =>
      destruct (Spec.delta_trans.dt_trans0 a1 a2 a3 a4 a5 a6 a7 a8 a9
               a10 a11 a12 a13 a14 a15 a16 r'') as [b'|w] eqn:Eb
  end; cbn [Spec.delta_trans.dt_bind] in Hb; [|discriminate Hb].
  destruct (Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec JT b') as [x'|] eqn:Ex';
    [|discriminate Hb].
  injection Hb as <-. cbn [snd fst]. rewrite Er. cbn [fst] in *.
  (* the generator images of the counit *)
  assert (Hg : forall g u,
    tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.sd_counit.sdo_trans k) g = Some u ->
    Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec JT u = Some (snd g)).
  { intros g u Hu. unfold tf_gen_img in Hu. apply sdg4_assoc_in in Hu.
    destruct (Proofs.sd_counit.sd_counit_inv Hk) as [_ [_ [HFg _]]].
    destruct (sdg4_F2_in_r _ _ _ _ HFg Hu) as [[g0 e0] [Hg0 [Ef Er0]]].
    cbn [fst snd] in Ef, Er0. subst g0.
    unfold sat_repr in Er0.
    destruct (key_lookup Nat.eq_dec (snd g) (sat_rows JT)) as [[e1 t1]|] eqn:Ek;
      [|discriminate Er0].
    injection Er0 as <-.
    apply (Proofs.base_saturate.key_lookup_in _ _ Nat.eq_dec) in Ek.
    pose proof (JRow _ _ _ Ek) as Hpe1.
    destruct (JNf _ _ Hpe1) as [z [rz [Hz [Hzr Hpz]]]].
    pose proof (JUn _ _ _ _ _ _ Ek Hzr Hpz) as Ez.
    rewrite sdg4_talg_nf_sat_nf, Hz, Ez. reflexivity. }
  pose proof (sdg4_den_img En1 Fk1 Att1 Fk2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) Gen_eq_dec
                (Spec.sd_counit.sdo_trans k) JT snd Hg r'' b' x'
                (fun _ _ => True) Eb Ex') as Hden.
  (* the facts the model needs *)
  assert (HPsch : inst_sch (Spec.sigma_tables.sgt_out_pres (Spec.sd_counit.sdo_sigma k))
                  = inst_sch J).
  { rewrite Hsch, (proj1 HJon). reflexivity. }
  assert (HgenP : forall g e,
    In (g, e) (inst_gens (Spec.sigma_tables.sgt_out_pres (Spec.sd_counit.sdo_sigma k))) ->
    exists t, In (snd g, (e, t)) (sat_rows JT)).
  { intros g e Hge.
    destruct (sdg4_F2_in_r _ _ _ _ HF2 Hge) as [[g0 en1] [Hin0 [Efst Emap]]].
    cbn [fst snd] in Efst, Emap. subst g.
    destruct (Hrow g0 en1 Hin0) as [e' [y0 [Hme0 [Hy0 Eg]]]].
    subst g0. rewrite Hme0 in Emap. injection Emap as <-.
    apply (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)) in Hy0.
    exact Hy0. }
  pose proof (sdg4_inst_ok V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec M JT JA _ HD _ Heqs) as Hinst.
  assert (Hsnd : snd r = x').
  { apply (sdg4_sound V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
             Gen_eq_dec Sk_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
             (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
             Obj_eq_dec En2_eq_dec J JT
             (Spec.sigma_tables.sgt_out_pres (Spec.sd_counit.sdo_sigma k)) snd
             HJPc HPsch HgenP Hinst (t_gen r) r'' en2 (fun _ _ => True)).
    - exact Hprov.
    - exact Hpe.
    - exact eq_refl.
    - exact Hden. }
  rewrite Er in Hsnd. cbn [snd] in Hsnd. rewrite Hsnd. reflexivity.
Qed.
