(* Helpers for piece sigma-pw-reflect (part 1): soundness of `provable`
   for entity-sorted terms, read in a relational model. A model gives a
   carrier, a set of elements for each entity, a partial equivalence
   on the carrier, a relation for each generator and each foreign key.
   A term of entity sort denotes a set of elements; provably equal
   terms denote related elements. Type-sorted terms are not read at
   all: the theory is asked to have no entity-sorted head other than
   generators and foreign keys. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Proofs.base_decide_sound Proofs.map_trans_respects_tables.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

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

Section Den.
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

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ksort :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Variable th : kb_theory V Ty En Sym Fk Att Gen Sk Obj.
  Local Abbreviation srtof := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End th).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th).

  Variable A : Type.
  Variable el : En -> A -> Prop.
  Variable eqv : A -> A -> Prop.
  Variable Gi : Gen -> A -> Prop.
  Variable Fi : Fk -> A -> A -> Prop.

  Variable eqv_sym : forall a b, eqv a b -> eqv b a.
  Variable eqv_trans : forall a b c, eqv a b -> eqv b c -> eqv a c.

  (* No entity-sorted head other than generators and foreign keys. *)
  Variable no_sym : forall f ss e, symlook (h_sym f) (kb_syms th) = Some (ss, inr e) -> False.
  Variable no_att : forall a ss e, symlook (h_att a) (kb_syms th) = Some (ss, inr e) -> False.
  Variable no_sk  : forall g ss e, symlook (h_sk g) (kb_syms th) = Some (ss, inr e) -> False.
  Variable no_obj : forall o ty ss e,
    symlook (h_obj o ty) (kb_syms th) = Some (ss, inr e) -> False.

  Definition good (e : En) (P : A -> Prop) : Prop :=
    (exists a, P a /\ el e a) /\ (forall a, P a -> el e a) /\
    (forall a b, P a -> P b -> eqv a b).

  Variable gen_ok : forall g e,
    symlook (h_gen g) (kb_syms th) = Some ([], inr e) -> good e (Gi g).
  Variable fk_shape : forall k s0 e,
    symlook (h_fk k) (kb_syms th) = Some ([s0], inr e) -> exists e1, s0 = inr e1.
  Variable fk_tot : forall k e1 e2 b,
    symlook (h_fk k) (kb_syms th) = Some ([inr e1], inr e2) -> el e1 b ->
    exists a, Fi k b a /\ el e2 a.
  Variable fk_el : forall k e1 e2 b a,
    symlook (h_fk k) (kb_syms th) = Some ([inr e1], inr e2) -> el e1 b ->
    Fi k b a -> el e2 a.
  Variable fk_fun : forall k e1 e2 b b' a a',
    symlook (h_fk k) (kb_syms th) = Some ([inr e1], inr e2) -> el e1 b -> el e1 b' ->
    eqv b b' -> Fi k b a -> Fi k b' a' -> eqv a a'.

  Fixpoint den (rho : V -> A -> Prop) (t : tm) {struct t} : A -> Prop :=
    match t with
    | t_var x => rho x
    | t_fk k u => fun a => exists b, den rho u b /\ Fi k b a
    | t_gen g => Gi g
    | _ => fun _ => True
    end.

  Definition valid (rho : V -> A -> Prop) (c : dp_ctx V Ty En) : Prop :=
    forall x e, srtof c (t_var x) = Some (inr e) -> good e (rho x).

  Variable eqs_ok : forall c l r e rho a a',
    In (c, l, r) (kb_eqs th) -> ctx_declared th c ->
    srtof c l = Some (inr e) -> srtof c r = Some (inr e) ->
    valid rho c -> den rho l a -> den rho r a' -> eqv a a'.

  Lemma den_good : forall rho c, valid rho c ->
    forall t e, srtof c t = Some (inr e) -> good e (den rho t).
  Proof.
    intros rho c Hv t. induction t as [x|f args|a u IH|k u IH|g|g|o ty]; intros e H.
    - exact (Hv x e H).
    - unfold sort_of in H. apply ksort_sym_inv in H. destruct H as [ss [H _]].
      destruct (no_sym _ _ _ H).
    - unfold sort_of in H. apply ksort_att_inv in H. destruct H as [s0 [H _]].
      destruct (no_att _ _ _ H).
    - unfold sort_of in H. apply ksort_fk_inv in H. destruct H as [s0 [H1 H2]].
      destruct (fk_shape _ _ _ H1) as [e1 ->].
      destruct (IH e1 H2) as [[b [Hb Hbe]] [Hall Hpair]].
      split; [|split].
      + destruct (fk_tot _ _ _ _ H1 Hbe) as [a [Ha Hae]].
        exists a. split; [exists b; split; assumption | exact Hae].
      + intros a [b' [Hb' Hf]]. exact (fk_el _ _ _ _ _ H1 (Hall _ Hb') Hf).
      + intros a a' [b1 [Hb1 Hf1]] [b2 [Hb2 Hf2]].
        exact (fk_fun _ _ _ _ _ _ _ H1 (Hall _ Hb1) (Hall _ Hb2)
                 (Hpair _ _ Hb1 Hb2) Hf1 Hf2).
    - unfold sort_of in H. cbn in H.
      destruct (symlook (h_gen g) (kb_syms th)) as [[[|s1 ss] r]|] eqn:E;
        try discriminate.
      injection H as ->. exact (gen_ok _ _ E).
    - unfold sort_of in H. cbn in H.
      destruct (symlook (h_sk g) (kb_syms th)) as [[[|s1 ss] r]|] eqn:E;
        try discriminate.
      injection H as ->. destruct (no_sk _ _ _ E).
    - unfold sort_of in H. apply ksort_obj_inv in H. destruct (no_obj _ _ _ _ H).
  Qed.

  Lemma den_subst : forall rho (sigma : V -> tm) t a,
    den rho (tm_subst sigma t) a <-> den (fun x => den rho (sigma x)) t a.
  Proof.
    intros rho sigma t. induction t as [x|f args|a0 u IH|k u IH|g|g|o ty]; intro a;
      cbn; try tauto.
    split; intros [b [Hb Hf]]; exists b; split; try exact Hf; apply IH; exact Hb.
  Qed.

  Lemma valid_subst : forall rho gamma theta sigma,
    valid rho gamma ->
    ctx_morphism Vd Tyd Symd Fkd Attd Gend Skd Objd End th gamma theta sigma ->
    valid (fun x => den rho (sigma x)) theta.
  Proof.
    intros rho gamma theta sigma Hv Hm x e H.
    exact (den_good rho gamma Hv (sigma x) e (Hm x (inr e) H)).
  Qed.

  Theorem sound : forall c t t', PV c t t' ->
    forall e rho a a', srtof c t = Some (inr e) -> valid rho c ->
    den rho t a -> den rho t' a' -> eqv a a'.
  Proof.
    intros c t t' H.
    induction H as [c t s Hd Hs | c t t' H IH | c t t' t'' H1 IH1 H2 IH2
                   | c l r s Hin Hd Hl Hr | c f ts us s Hd _ Hs1 Hs2
                   | c a0 u u' s _ Hs1 Hs2 | c k u u' s Hu IH Hs1 Hs2
                   | gamma theta t t' sigma H IH Hd Hm];
      intros e rho a a' Ht Hv Ha Ha'.
    - exact (proj2 (proj2 (den_good rho c Hv t e Ht)) _ _ Ha Ha').
    - destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th c t t' H)
        as [_ [s0 [E1 E2]]].
      assert (s0 = inr e) by congruence. subst s0.
      apply eqv_sym. exact (IH e rho a' a E1 Hv Ha' Ha).
    - destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th c t t' H1)
        as [_ [s0 [E1 E2]]].
      assert (s0 = inr e) by congruence. subst s0.
      destruct (den_good rho c Hv t' e E2) as [[b [Hb _]] _].
      apply (eqv_trans _ b); [exact (IH1 e rho a b Ht Hv Ha Hb)
                              | exact (IH2 e rho b a' E2 Hv Hb Ha')].
    - assert (s = inr e) by congruence. subst s.
      exact (eqs_ok c l r e rho a a' Hin Hd Hl Hr Hv Ha Ha').
    - unfold sort_of in Ht. apply ksort_sym_inv in Ht. destruct Ht as [ss [Ht _]].
      destruct (no_sym _ _ _ Ht).
    - unfold sort_of in Ht. apply ksort_att_inv in Ht. destruct Ht as [s0 [Ht _]].
      destruct (no_att _ _ _ Ht).
    - assert (s = inr e) by congruence. subst s.
      unfold sort_of in Ht. apply ksort_fk_inv in Ht. destruct Ht as [s0 [L1 L2]].
      destruct (fk_shape _ _ _ L1) as [e1 ->].
      unfold sort_of in Hs2. apply ksort_fk_inv in Hs2. destruct Hs2 as [s0' [L1' L2']].
      rewrite L1 in L1'. injection L1' as <-.
      destruct Ha as [b [Hb Hf]]. destruct Ha' as [b' [Hb' Hf']].
      destruct (den_good rho c Hv u e1 L2) as [_ [Hall _]].
      destruct (den_good rho c Hv u' e1 L2') as [_ [Hall' _]].
      exact (fk_fun _ _ _ _ _ _ _ L1 (Hall _ Hb) (Hall' _ Hb')
               (IH e1 rho b b' L2 Hv Hb Hb') Hf Hf').
    - destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th theta t t' H)
        as [_ [s0 [E1 E2]]].
      pose proof (sort_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ th gamma theta sigma Hm t)
        as S1.
      unfold sort_of in S1, E1, Ht. rewrite E1 in S1.
      specialize (S1 ltac:(discriminate)). rewrite S1 in Ht. injection Ht as ->.
      apply (IH e (fun x => den rho (sigma x)) a a' E1).
      + exact (valid_subst rho gamma theta sigma Hv Hm).
      + apply den_subst. exact Ha.
      + apply den_subst. exact Ha'.
  Qed.

End Den.
