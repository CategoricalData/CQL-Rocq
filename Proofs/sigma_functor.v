(* Proofs for piece sigma-functor. Statements: Spec/sigma_functor.v
  . For each proposition <thm> of the spec, a proof <thm>_proof.
   Helper lemmas (prefix sf_) come first.
   Status: all four proofs are below (id, id_defined, comp,
   comp_defined). No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_mapping Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_diverge_guard Spec.base_transform Spec.base_transform_id_comp
  Spec.sigma_pres Spec.sigma_tables Spec.sigma_trans Spec.sigma_functor
  Spec.base_schema Proofs.base_transform_id_comp Proofs.sigma_trans
  Proofs.sigma_pres.
Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Plumbing on lists and association lists.                            *)
(* ------------------------------------------------------------------ *)

(* The first entry of the mapped list for a key holds f of the key. *)
Lemma sf_assoc_map {K E T : Type} (K_eq : forall x y : K, {x = y} + {x <> y})
  (f : K -> T) (l : list (K * E)) (g : K) (v : T) :
  assoc_lookup K_eq g (map (fun p => (fst p, f (fst p))) l) = Some v ->
  v = f g.
Proof.
  induction l as [|[k e] l IH]; cbn.
  - discriminate.
  - destruct (K_eq g k) as [Hgk|Hne]; cbn.
    + intro H. injection H as <-. rewrite Hgk. reflexivity.
    + intro H. exact (IH H).
Qed.

(* A key of l has the value f of the key in the mapped list. *)
Lemma sf_assoc_has {K E T : Type} (K_eq : forall x y : K, {x = y} + {x <> y})
  (f : K -> T) (l : list (K * E)) (g : K) :
  (exists e, In (g, e) l) ->
  assoc_lookup K_eq g (map (fun p => (fst p, f (fst p))) l) = Some (f g).
Proof.
  induction l as [|[k e0] l IH]; intros [e Hin]; cbn in Hin; cbn.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + injection Heq as Hgk _.
      subst k.
      destruct (K_eq g g) as [_|Hn]; [reflexivity | contradiction].
    + destruct (K_eq g k) as [Hgk|Hne].
      * rewrite Hgk. reflexivity.
      * apply IH. exists e. exact Hin.
Qed.

(* Every entry of the right list has a key of the left list. *)
Lemma sf_keys_in {G E E' : Type} (P : G * E -> G * E' -> Prop)
  (l : list (G * E)) (l' : list (G * E')) :
  Forall2 P l l' -> (forall p p', P p p' -> fst p' = fst p) ->
  forall x e', In (x, e') l' -> exists e, In (x, e) l.
Proof.
  intros HF Hk. induction HF as [|p p' l1 l2 Hp HF IH]; intros x e' Hin.
  - contradiction.
  - destruct p as [a b]; destruct p' as [a' b'].
    pose proof (Hk _ _ Hp) as Hk1. cbn in Hk1. subst a'.
    cbn in Hin. destruct Hin as [Heq | Hin].
    + injection Heq as Hx _. subst x. exists b. left. reflexivity.
    + destruct (IH x e' Hin) as [e He]. exists e. right. exact He.
Qed.

Lemma sf_in_pair {A B : Type} (p : A * B) (l : list (A * B)) :
  In p l -> In (fst p, snd p) l.
Proof.
  destruct p as [a b]. exact (fun H => H).
Qed.

(* ------------------------------------------------------------------ *)
(* Sigma of presentations and tables is determined.                    *)
(* ------------------------------------------------------------------ *)

(* The same lookup, with the types as the goals state them (the value type
   of assoc_lookup is inst_term, the mapped list is over term). *)
Lemma sf_look_gen {V Ty Sym Fk1 Att1 Gen Sk Obj En1 : Type}
  (Gen_eq : forall x y : Gen, {x = y} + {x <> y})
  (l : list (Gen * En1)) (g : Gen) :
  (exists e, In (g, e) l) ->
  @assoc_lookup Gen (Spec.base_instance.inst_term V Ty Sym Fk1 Att1 Gen Sk Obj) Gen_eq g
    (@map (Gen * En1) (Gen * Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)
       (fun p => (fst p, @Spec.base_term.t_gen V Ty Sym Fk1 Att1 Gen Sk Obj (fst p))) l)
  = Some (@Spec.base_term.t_gen V Ty Sym Fk1 Att1 Gen Sk Obj g).
Proof.
  induction l as [|[k e0] l IH]; intros [e Hin]; cbn in Hin; cbn.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + injection Heq as Hgk _. subst k.
      destruct (Gen_eq g g) as [_|Hn]; [reflexivity | contradiction].
    + destruct (Gen_eq g k) as [Hgk|Hne].
      * subst k. destruct (Gen_eq g g) as [_|Hn]; [reflexivity | contradiction].
      * apply IH. exists e. exact Hin.
Qed.

Lemma sf_look_sk {V Ty Sym Fk1 Att1 Gen Sk Obj Ty1 : Type}
  (Sk_eq : forall x y : Sk, {x = y} + {x <> y})
  (l : list (Sk * Ty1)) (s : Sk) :
  (exists e, In (s, e) l) ->
  @assoc_lookup Sk (Spec.base_instance.inst_term V Ty Sym Fk1 Att1 Gen Sk Obj) Sk_eq s
    (@map (Sk * Ty1) (Sk * Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)
       (fun p => (fst p, @Spec.base_term.t_sk V Ty Sym Fk1 Att1 Gen Sk Obj (fst p))) l)
  = Some (@Spec.base_term.t_sk V Ty Sym Fk1 Att1 Gen Sk Obj s).
Proof.
  induction l as [|[k e0] l IH]; intros [e Hin]; cbn in Hin; cbn.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + injection Heq as Hgk _. subst k.
      destruct (Sk_eq s s) as [_|Hn]; [reflexivity | contradiction].
    + destruct (Sk_eq s k) as [Hgk|Hne].
      * subst k. destruct (Sk_eq s s) as [_|Hn]; [reflexivity | contradiction].
      * apply IH. exists e. exact Hin.
Qed.

Section Id.

Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.

Context {V_eq_dec : forall x y : V, {x = y} + {x <> y}}.
Context {En1_eq_dec : forall x y : En1, {x = y} + {x <> y}}.
Context {Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}}.
Context {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}.
Context {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}.
Context {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}.
Context {En2_eq_dec : forall x y : En2, {x = y} + {x <> y}}.
Context {Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}}.
Context {Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}}.
Context {Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}}.
Context {Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}}.
Context {Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}}.

(* A successful table run has the presentation sigma_pres gives. *)
Lemma sf_tables_pres (o : Spec.base_diverge_guard.diverge_opts)
  (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
         (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
  (fuel : nat)
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (s : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) :
  Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec o d fuel M I = Spec.sigma_tables.sgt_ok s ->
  Spec.sigma_pres.sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    M I = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres s).
Proof.
  unfold Spec.sigma_tables.sigma_tables.
  repeat match goal with
  | |- context [match ?x with _ => _ end] => destruct x eqn:?
  end.
  all: intro H; cbn in H; try discriminate.
  all: try (injection H as <-; reflexivity).
Qed.

(* The parts of a successful sigma_pres: the labelled nulls are
   unchanged and the generators are sigma_gens of I's. *)
Lemma sf_pres_parts
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj) :
  Spec.sigma_pres.sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    M I = Spec.sigma_pres.sp_ok J ->
  Spec.base_instance.inst_sks J = Spec.base_instance.inst_sks I /\
  exists gs, Spec.sigma_pres.sigma_gens (Sk := Sk) En1_eq_dec M
               (Spec.base_instance.inst_gens I) = inl gs /\
             Spec.base_instance.inst_gens J = gs.
Proof.
  unfold Spec.sigma_pres.sigma_pres.
  repeat match goal with
  | |- context [match ?x with _ => _ end] => destruct x eqn:?
  end.
  all: intro H; cbn in H; try discriminate.
  all: injection H as <-.
  all: cbn.
  all: split; [reflexivity | eexists; split; [reflexivity | reflexivity]].
Qed.

(* ------------------------------------------------------------------ *)
(* Sigma on the identity transform: the generator and labelled-null   *)
(* steps.                                                              *)
(* ------------------------------------------------------------------ *)

Lemma sf_gen_id
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (p : Gen * En2) (b : Gen * Spec.base_instance.inst_term V Ty Sym Fk2 Att2 Gen Sk Obj) :
  Spec.sigma_trans.sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
    M (Spec.base_transform_id_comp.tf_id I) p = Spec.sigma_trans.str_ok b ->
  b = (fst p, Spec.base_term.t_gen (fst p)).
Proof.
  unfold Spec.sigma_trans.sigma_trans_gen. cbn zeta.
  destruct (Spec.base_transform.tf_gen_img Gen_eq_dec
              (Spec.base_transform_id_comp.tf_id I) (fst p)) as [v|] eqn:Hg; cbn.
  - destruct (Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec
                M v) as [u|te] eqn:Hm; cbn.
    + intro H.
      unfold Spec.base_transform.tf_gen_img, Spec.base_transform_id_comp.tf_id in Hg.
      cbn in Hg.
      pose proof (sf_assoc_map Gen_eq_dec
                    (fun g : Gen => @Spec.base_term.t_gen V Ty Sym Fk1 Att1 Gen Sk Obj g)
                    (Spec.base_instance.inst_gens I) (fst p) v Hg) as Hv.
      rewrite Hv in Hm. cbn in Hm.
      injection Hm as <-.
      injection H as <-.
      reflexivity.
    + intro H. discriminate H.
  - intro H. discriminate H.
Qed.

Lemma sf_sk_id
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (p : Sk * Ty) (b : Sk * Spec.base_instance.inst_term V Ty Sym Fk2 Att2 Gen Sk Obj) :
  Spec.sigma_trans.sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec
    M (Spec.base_transform_id_comp.tf_id I) p = Spec.sigma_trans.str_ok b ->
  b = (fst p, Spec.base_term.t_sk (fst p)).
Proof.
  unfold Spec.sigma_trans.sigma_trans_sk. cbn zeta.
  destruct (Spec.base_transform.tf_sk_img Sk_eq_dec
              (Spec.base_transform_id_comp.tf_id I) (fst p)) as [v|] eqn:Hg; cbn.
  - destruct (Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec
                M v) as [u|te] eqn:Hm; cbn.
    + intro H.
      unfold Spec.base_transform.tf_sk_img, Spec.base_transform_id_comp.tf_id in Hg.
      cbn in Hg.
      pose proof (sf_assoc_map Sk_eq_dec
                    (fun s : Sk => @Spec.base_term.t_sk V Ty Sym Fk1 Att1 Gen Sk Obj s)
                    (Spec.base_instance.inst_sks I) (fst p) v Hg) as Hv.
      rewrite Hv in Hm. cbn in Hm.
      injection Hm as <-.
      injection H as <-.
      reflexivity.
    + intro H. discriminate H.
  - intro H. discriminate H.
Qed.

(* Identity on the generators: the list of images is the list of
   identity images of the source list. *)
Lemma sf_st_map_gen_id
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (l : list (Gen * En2)) (gs : list (Gen * Spec.base_instance.inst_term V Ty Sym Fk2 Att2 Gen Sk Obj)) :
  Spec.sigma_trans.st_map
    (Spec.sigma_trans.sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
       M (Spec.base_transform_id_comp.tf_id I)) l = Spec.sigma_trans.str_ok gs ->
  gs = map (fun p => (fst p, Spec.base_term.t_gen (fst p))) l.
Proof.
  induction l as [|p l IH] in gs |- *.
  - cbn. intro H. injection H as <-. reflexivity.
  - cbn [Spec.sigma_trans.st_map].
    destruct (Spec.sigma_trans.sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                M (Spec.base_transform_id_comp.tf_id I) p) as [b|w] eqn:Hp.
    + destruct (Spec.sigma_trans.st_map
                  (Spec.sigma_trans.sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                     M (Spec.base_transform_id_comp.tf_id I)) l) as [bs|w'] eqn:Hl.
      * intro H. cbn in H. injection H as <-.
        cbn [map]. rewrite (sf_gen_id M I p b Hp).
        rewrite (IH bs eq_refl). reflexivity.
      * intro H. cbn in H. discriminate H.
    + intro H. cbn in H. discriminate H.
Qed.

Lemma sf_st_map_sk_id
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (l : list (Sk * Ty)) (ss : list (Sk * Spec.base_instance.inst_term V Ty Sym Fk2 Att2 Gen Sk Obj)) :
  Spec.sigma_trans.st_map
    (Spec.sigma_trans.sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec
       M (Spec.base_transform_id_comp.tf_id I)) l = Spec.sigma_trans.str_ok ss ->
  ss = map (fun p => (fst p, Spec.base_term.t_sk (fst p))) l.
Proof.
  induction l as [|p l IH] in ss |- *.
  - cbn. intro H. injection H as <-. reflexivity.
  - cbn [Spec.sigma_trans.st_map].
    destruct (Spec.sigma_trans.sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec
                M (Spec.base_transform_id_comp.tf_id I) p) as [b|w] eqn:Hp.
    + destruct (Spec.sigma_trans.st_map
                  (Spec.sigma_trans.sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec
                     M (Spec.base_transform_id_comp.tf_id I)) l) as [bs|w'] eqn:Hl.
      * intro H. cbn in H. injection H as <-.
        cbn [map]. rewrite (sf_sk_id M I p b Hp).
        rewrite (IH bs eq_refl). reflexivity.
      * intro H. cbn in H. discriminate H.
    + intro H. cbn in H. discriminate H.
Qed.

(* Existence: when every generator of the list is a generator of I,
   the identity images go through. *)
Lemma sf_st_map_gen_ok
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (l : list (Gen * En2)) :
  (forall p, In p l -> exists e, In (fst p, e) (Spec.base_instance.inst_gens I)) ->
  Spec.sigma_trans.st_map
    (Spec.sigma_trans.sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
       M (Spec.base_transform_id_comp.tf_id I)) l
  = Spec.sigma_trans.str_ok (map (fun p => (fst p, Spec.base_term.t_gen (fst p))) l).
Proof.
  induction l as [|p l IH]; intro Hk.
  - reflexivity.
  - cbn [Spec.sigma_trans.st_map map].
    assert (Hp : Spec.sigma_trans.sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                   M (Spec.base_transform_id_comp.tf_id I) p
                 = Spec.sigma_trans.str_ok (fst p, Spec.base_term.t_gen (fst p))).
    { unfold Spec.sigma_trans.sigma_trans_gen. cbn zeta.
      unfold Spec.base_transform.tf_gen_img.
      cbn [Spec.base_transform_id_comp.tf_id Spec.base_transform.tf_gens].
      rewrite (sf_look_gen Gen_eq_dec (Spec.base_instance.inst_gens I) (fst p) (Hk p (or_introl eq_refl))).
      cbn. reflexivity. }
    rewrite Hp. cbn [Spec.sigma_trans.st_bind].
    rewrite (IH (fun q Hq => Hk q (or_intror Hq))). reflexivity.
Qed.

Lemma sf_st_map_sk_ok
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (l : list (Sk * Ty)) :
  (forall p, In p l -> exists e, In (fst p, e) (Spec.base_instance.inst_sks I)) ->
  Spec.sigma_trans.st_map
    (Spec.sigma_trans.sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec
       M (Spec.base_transform_id_comp.tf_id I)) l
  = Spec.sigma_trans.str_ok (map (fun p => (fst p, Spec.base_term.t_sk (fst p))) l).
Proof.
  induction l as [|p l IH]; intro Hk.
  - reflexivity.
  - cbn [Spec.sigma_trans.st_map map].
    assert (Hp : Spec.sigma_trans.sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec
                   M (Spec.base_transform_id_comp.tf_id I) p
                 = Spec.sigma_trans.str_ok (fst p, Spec.base_term.t_sk (fst p))).
    { unfold Spec.sigma_trans.sigma_trans_sk. cbn zeta.
      unfold Spec.base_transform.tf_sk_img.
      cbn [Spec.base_transform_id_comp.tf_id Spec.base_transform.tf_sks].
      rewrite (sf_look_sk Sk_eq_dec (Spec.base_instance.inst_sks I) (fst p) (Hk p (or_introl eq_refl))).
      cbn. reflexivity. }
    rewrite Hp. cbn [Spec.sigma_trans.st_bind].
    rewrite (IH (fun q Hq => Hk q (or_intror Hq))). reflexivity.
Qed.

End Id.

(* ------------------------------------------------------------------ *)
(* The identity law.                                                   *)
(* ------------------------------------------------------------------ *)

Lemma sigma_functor_id_proof : Spec.sigma_functor.sigma_functor_id.
Proof.
  unfold Spec.sigma_functor.sigma_functor_id.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    o1 d1 fuel1 o2 d2 fuel2 M I o.
  unfold Spec.sigma_trans.sigma_trans.
  cbn [Spec.base_transform_id_comp.tf_id Spec.base_transform.tf_src
       Spec.base_transform.tf_dst].
  destruct (Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 d1 fuel1 M I) as [s1|w1] eqn:E1.
  - cbn.
    destruct (Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec o2 d2 fuel2 M I) as [s2|w2] eqn:E2.
    + cbn.
      destruct (Spec.sigma_trans.st_map
                  (Spec.sigma_trans.sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec
                     Gen_eq_dec M (Spec.base_transform_id_comp.tf_id I))
                  (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)))
        as [gs|w3] eqn:Eg.
      * cbn.
        destruct (Spec.sigma_trans.st_map
                    (Spec.sigma_trans.sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec
                       Sk_eq_dec M (Spec.base_transform_id_comp.tf_id I))
                    (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)))
          as [ss|w4] eqn:Es.
        -- cbn. intro H. injection H as <-.
           pose proof (sf_tables_pres _ _ _ _ _ _ E1) as Q1.
           pose proof (sf_tables_pres _ _ _ _ _ _ E2) as Q2.
           injection (eq_trans (eq_sym Q1) Q2) as HP.
           pose proof (sf_st_map_gen_id _ _ _ _ Eg) as Gs.
           pose proof (sf_st_map_sk_id _ _ _ _ Es) as Ss.
           subst gs ss.
           unfold Spec.base_transform_id_comp.tf_same.
           cbn.
           split; [reflexivity|].
           split; [symmetry; exact HP|].
           split.
           ++ intros g _. unfold Spec.base_transform.tf_gen_img. cbn. reflexivity.
           ++ intros s _. unfold Spec.base_transform.tf_sk_img. cbn. reflexivity.
        -- cbn. intro H. discriminate H.
      * cbn. intro H. discriminate H.
    + cbn. intro H. discriminate H.
  - cbn. intro H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* The identity law is not empty.                                      *)
(* ------------------------------------------------------------------ *)

Lemma sigma_functor_id_defined_proof : Spec.sigma_functor.sigma_functor_id_defined.
Proof.
  unfold Spec.sigma_functor.sigma_functor_id_defined.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    o1 d1 fuel1 o2 d2 fuel2 M I s1 s2 H1 H2.
  pose proof (sf_tables_pres _ _ _ _ _ _ H1) as Q1.
  pose proof (sf_pres_parts _ _ _ Q1) as [Hsk [gs' [Hg Hgj]]].
  pose proof (Proofs.sigma_pres.sigma_gens_fwd _ _ _ _ Hg) as Hf.
  assert (Hkg : forall p, In p (Spec.base_instance.inst_gens
                                  (Spec.sigma_tables.sgt_out_pres s1)) ->
                 exists e, In (fst p, e) (Spec.base_instance.inst_gens I)).
  { intros p Hp. rewrite Hgj in Hp.
    exact (sf_keys_in _ _ _ Hf (fun q q' h => proj1 h) (fst p) (snd p)
             (sf_in_pair p gs' Hp)). }
  assert (Hks : forall p, In p (Spec.base_instance.inst_sks
                                  (Spec.sigma_tables.sgt_out_pres s1)) ->
                 exists e, In (fst p, e) (Spec.base_instance.inst_sks I)).
  { intros p Hp. rewrite Hsk in Hp.
    exact (ex_intro _ (snd p) (sf_in_pair p _ Hp)). }
  exists (Spec.sigma_trans.mk_sigma_trans_out s1 s2
            (Spec.base_transform.Build_transform
               (Spec.sigma_tables.sgt_out_pres s1) (Spec.sigma_tables.sgt_out_pres s2)
               (map (fun p => (fst p, Spec.base_term.t_gen (fst p)))
                  (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)))
               (map (fun p => (fst p, Spec.base_term.t_sk (fst p)))
                  (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1))))).
  split; [|split; reflexivity].
  unfold Spec.sigma_trans.sigma_trans.
  cbn [Spec.base_transform_id_comp.tf_id Spec.base_transform.tf_src
       Spec.base_transform.tf_dst].
  rewrite H1. rewrite H2. cbn [Spec.sigma_trans.st_bind].
  rewrite (sf_st_map_gen_ok _ _ _ Hkg).
  cbn [Spec.sigma_trans.st_bind].
  rewrite (sf_st_map_sk_ok _ _ _ Hks).
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Applying a transform: lists, paths, lifted schema terms.            *)
(* ------------------------------------------------------------------ *)

Section ApplyFacts.
Context {V Ty En Sym Fk Att G1 S1 G2 S2 Obj : Type}.
Variables (G1d : EqD G1) (S1d : EqD S1).
Variable T : transform V Ty En Sym Fk Att G1 S1 G2 S2 Obj.

Lemma sf_tfa_list_map {A : Type} (F : A -> inst_term V Ty Sym Fk Att G1 S1 Obj)
  (F' : A -> inst_term V Ty Sym Fk Att G2 S2 Obj) (l : list A) :
  (forall a, In a l -> tf_apply G1d S1d T (F a) = inl (F' a)) ->
  tfa_list G1d S1d T (map F l) = inl (map F' l).
Proof.
  induction l as [|a l IH]; intro H; cbn [map].
  - reflexivity.
  - apply tfa_list_cons_cong.
    + apply H. left. reflexivity.
    + apply IH. intros b Hb. apply H. right. exact Hb.
Qed.

Lemma sf_tfa_list_map_inv {A : Type} (F : A -> inst_term V Ty Sym Fk Att G1 S1 Obj)
  (l : list A) (ys : list (inst_term V Ty Sym Fk Att G2 S2 Obj)) :
  tfa_list G1d S1d T (map F l) = inl ys ->
  forall a, In a l -> exists y, tf_apply G1d S1d T (F a) = inl y.
Proof.
  revert ys. induction l as [|a0 l IH]; intros ys H a Ha; cbn [map] in H.
  - contradiction.
  - destruct (tfa_list_cons_inv _ _ _ _ _ _ H) as [y [ys' [_ [H1 H2]]]].
    destruct Ha as [<-|Ha].
    + exists y. exact H1.
    + exact (IH ys' H2 a Ha).
Qed.

Lemma sf_ap_path_inv (p : list Fk) (x : inst_term V Ty Sym Fk Att G1 S1 Obj)
  (q : inst_term V Ty Sym Fk Att G2 S2 Obj) :
  tf_apply G1d S1d T (apply_path p x) = inl q ->
  exists qa, tf_apply G1d S1d T x = inl qa /\ q = apply_path p qa.
Proof.
  revert x. induction p as [|k p IH]; intros x H.
  - exists q. split; [exact H | reflexivity].
  - change (tf_apply G1d S1d T (apply_path p (t_fk k x)) = inl q) in H.
    destruct (IH _ H) as [qa' [Hq ->]].
    destruct (tfa_fk_inv _ _ _ _ _ _ Hq) as [b [Hb ->]].
    exists b. split; [exact Hb | reflexivity].
Qed.

Lemma sf_ap_path_cong (p : list Fk) (x : inst_term V Ty Sym Fk Att G1 S1 Obj)
  (qa : inst_term V Ty Sym Fk Att G2 S2 Obj) :
  tf_apply G1d S1d T x = inl qa ->
  tf_apply G1d S1d T (apply_path p x) = inl (apply_path p qa).
Proof.
  revert x qa. induction p as [|k p IH]; intros x qa H.
  - exact H.
  - change (tf_apply G1d S1d T (apply_path p (t_fk k x)) = inl (apply_path p (t_fk k qa))).
    apply IH. apply tfa_fk_cong. exact H.
Qed.

Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.

(* A lifted schema term holds no generator or null: applying leaves it. *)
Lemma sf_lft_apply (L : term V Ty Sym Fk Att Empty_set Empty_set Obj) :
  tf_apply G1d S1d T (sch_term_lift (Gen := G1) (Sk := S1) L)
  = inl (sch_term_lift (Gen := G2) (Sk := S2) L).
Proof.
  induction L as [x|f args IH|a arg IH|k arg IH|g|s|o ty] using term_ind2.
  - reflexivity.
  - cbn [sch_term_lift]. apply tfa_sym_cong. apply sf_tfa_list_map. exact IH.
  - cbn [sch_term_lift]. apply tfa_att_cong. exact IH.
  - cbn [sch_term_lift]. apply tfa_fk_cong. exact IH.
  - destruct g.
  - destruct s.
  - reflexivity.
Qed.

Lemma sf_lft_subst_apply (x : V) (ra : inst_term V Ty Sym Fk Att G1 S1 Obj)
  (qa : inst_term V Ty Sym Fk Att G2 S2 Obj)
  (L : term V Ty Sym Fk Att Empty_set Empty_set Obj) :
  tf_apply G1d S1d T ra = inl qa ->
  tf_apply G1d S1d T (term_subst1 V_eq_dec x ra (sch_term_lift (Gen := G1) (Sk := S1) L))
  = inl (term_subst1 V_eq_dec x qa (sch_term_lift (Gen := G2) (Sk := S2) L)).
Proof.
  intro Hra.
  induction L as [y|f args IH|a arg IH|k arg IH|g|s|o ty] using term_ind2.
  - cbn [sch_term_lift term_subst1]. destruct (V_eq_dec x y); [exact Hra | reflexivity].
  - cbn [sch_term_lift term_subst1]. rewrite !map_map.
    apply tfa_sym_cong. apply sf_tfa_list_map. exact IH.
  - cbn [sch_term_lift term_subst1]. apply tfa_att_cong. exact IH.
  - cbn [sch_term_lift term_subst1]. apply tfa_fk_cong. exact IH.
  - destruct g.
  - destruct s.
  - reflexivity.
Qed.

Lemma sf_lft_subst_free {G3 S3 : Type} (x : V) (ra : inst_term V Ty Sym Fk Att G1 S1 Obj)
  (q : inst_term V Ty Sym Fk Att G2 S2 Obj)
  (L : term V Ty Sym Fk Att Empty_set Empty_set Obj) :
  (forall qa, tf_apply G1d S1d T ra <> inl qa) ->
  tf_apply G1d S1d T (term_subst1 V_eq_dec x ra (sch_term_lift (Gen := G1) (Sk := S1) L)) = inl q ->
  forall u : inst_term V Ty Sym Fk Att G3 S3 Obj,
    term_subst1 V_eq_dec x u (sch_term_lift (Gen := G3) (Sk := S3) L)
    = sch_term_lift (Gen := G3) (Sk := S3) L.
Proof.
  intros Hn.
  revert q.
  induction L as [y|f args IH|a arg IH|k arg IH|g|s|o ty] using term_ind2;
    intros q H u.
  - cbn [sch_term_lift term_subst1] in *. destruct (V_eq_dec x y).
    + exfalso. exact (Hn q H).
    + reflexivity.
  - cbn [sch_term_lift term_subst1] in *. rewrite !map_map in *.
    destruct (tfa_sym_inv _ _ _ _ _ _ H) as [ys [Hys _]].
    f_equal. apply map_ext_in. intros a Ha.
    destruct (sf_tfa_list_map_inv _ _ _ Hys a Ha) as [y Hy].
    exact (IH a Ha y Hy u).
  - cbn [sch_term_lift term_subst1] in *.
    destruct (tfa_att_inv _ _ _ _ _ _ H) as [b [Hb _]].
    f_equal. exact (IH b Hb u).
  - cbn [sch_term_lift term_subst1] in *.
    destruct (tfa_fk_inv _ _ _ _ _ _ H) as [b [Hb _]].
    f_equal. exact (IH b Hb u).
  - destruct g.
  - destruct s.
  - reflexivity.
Qed.

End ApplyFacts.

(* ------------------------------------------------------------------ *)
(* Translating a term: the equations as iffs.                          *)
(* ------------------------------------------------------------------ *)

Section TransFacts.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj : Type}.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Local Notation tm1 := (term V Ty Sym Fk1 Att1 G S Obj).
Local Notation tm2 := (term V Ty Sym Fk2 Att2 G S Obj).
Local Notation mt t :=
  (map_trans_term (Gen := G) (Sk := S) V_eq_dec Fk1_eq_dec Att1_eq_dec M t).

Fixpoint sf_trl (l : list tm1) : sum (list tm2) (trans_error Fk1 Att1) :=
  match l with
  | [] => inl []
  | x :: l' =>
      match mt x with
      | tr_err e => inr e
      | tr_ok r =>
          match sf_trl l' with
          | inr e => inr e
          | inl rs => inl (r :: rs)
          end
      end
  end.

Lemma sf_trl_fix (l : list tm1) :
  (fix trans_args (l0 : list tm1) {struct l0}
     : sum (list tm2) (trans_error Fk1 Att1) :=
     match l0 with
     | [] => inl []
     | x :: l' =>
         match mt x with
         | tr_err e => inr e
         | tr_ok r =>
             match trans_args l' with
             | inr e => inr e
             | inl rs => inl (r :: rs)
             end
         end
     end) l = sf_trl l.
Proof.
  induction l as [|x l IH]; cbn [sf_trl].
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma sf_trl_ok (l : list tm1) (rs : list tm2) :
  sf_trl l = inl rs <-> Forall2 (fun a b => mt a = tr_ok b) l rs.
Proof.
  revert rs. induction l as [|x l IH]; intro rs; cbn [sf_trl].
  - split.
    + intro H. injection H as <-. constructor.
    + intro H. inversion H. reflexivity.
  - destruct (mt x) as [r|e] eqn:E.
    + case_eq (sf_trl l); [intros rs' E2|intros e E2].
      * split.
        -- intro H. injection H as <-. constructor; [exact E | exact (proj1 (IH rs') E2)].
        -- intro H. inversion H as [|a b l1 l2 Hab Hl]; subst.
           cbn in Hab. rewrite E in Hab. injection Hab as <-.
           pose proof (proj2 (IH l2) Hl) as H2. rewrite E2 in H2. injection H2 as <-.
           reflexivity.
      * split.
        -- intro H. discriminate H.
        -- intro H. inversion H as [|a b l1 l2 Hab Hl]; subst.
           rewrite (proj2 (IH l2) Hl) in E2. discriminate E2.
    + split.
      * intro H. discriminate H.
      * intro H. inversion H as [|a b l1 l2 Hab Hl]; subst.
        cbn in Hab. rewrite E in Hab. discriminate Hab.
Qed.

Lemma sf_mt_sym f (args : list tm1) r :
  mt (t_sym f args) = tr_ok r <->
  exists rs, r = t_sym f rs /\ Forall2 (fun a b => mt a = tr_ok b) args rs.
Proof.
  cbn [map_trans_term]. rewrite sf_trl_fix. split.
  - destruct (sf_trl args) as [rs|e] eqn:E; intro H; [|discriminate H].
    injection H as H1. exists rs. split; [symmetry; exact H1|].
    exact (proj1 (sf_trl_ok _ _) E).
  - intros [rs [-> HF]]. rewrite (proj2 (sf_trl_ok _ _) HF). reflexivity.
Qed.

Lemma sf_mt_fk k (a : tm1) r :
  mt (t_fk k a) = tr_ok r <->
  exists ra e path, mt a = tr_ok ra /\ map_fk_img Fk1_eq_dec M k = Some (e, path)
                    /\ r = apply_path path ra.
Proof.
  cbn [map_trans_term]. split.
  - destruct (mt a) as [ra|e] eqn:Ea; [|intro H; discriminate H].
    destruct (map_fk_img Fk1_eq_dec M k) as [[e0 path]|] eqn:Ek;
      [|intro H; discriminate H].
    intro H. injection H as H1. exists ra, e0, path. repeat split; auto.
  - intros [ra [e [path [Ha [Hk ->]]]]]. rewrite Ha, Hk. reflexivity.
Qed.

Lemma sf_mt_att a (x : tm1) r :
  mt (t_att a x) = tr_ok r <->
  exists ra img, mt x = tr_ok ra /\ map_att_img Att1_eq_dec M a = Some img
                 /\ r = term_subst1 V_eq_dec (ai_var img) ra
                          (sch_term_lift (Gen := G) (Sk := S) (ai_term img)).
Proof.
  cbn [map_trans_term]. split.
  - destruct (mt x) as [ra|e] eqn:Ea; [|intro H; discriminate H].
    destruct (map_att_img Att1_eq_dec M a) as [img|] eqn:Ek;
      [|intro H; discriminate H].
    intro H. injection H as H1. exists ra, img. repeat split; auto.
  - intros [ra [img [Ha [Hk ->]]]]. rewrite Ha, Hk. reflexivity.
Qed.

Lemma sf_mt_gen g : mt (t_gen g) = tr_ok (t_gen g).
Proof. reflexivity. Qed.
Lemma sf_mt_sk s : mt (t_sk s) = tr_ok (t_sk s).
Proof. reflexivity. Qed.
Lemma sf_mt_var x : mt (t_var x) = tr_ok (t_var x).
Proof. reflexivity. Qed.
Lemma sf_mt_obj o ty : mt (t_obj o ty) = tr_ok (t_obj o ty).
Proof. reflexivity. Qed.

End TransFacts.


(* ------------------------------------------------------------------ *)
(* The key lemma: translating commutes with applying a transform.      *)
(* ------------------------------------------------------------------ *)

Section KeyLemma.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Ga Sa Gb Sb Obj : Type}.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variables (Gad : EqD Ga) (Sad : EqD Sa).
Variable u : transform V Ty En1 Sym Fk1 Att1 Ga Sa Gb Sb Obj.
Variable su : transform V Ty En2 Sym Fk2 Att2 Ga Sa Gb Sb Obj.
Local Notation mta t :=
  (map_trans_term (Gen := Ga) (Sk := Sa) V_eq_dec Fk1_eq_dec Att1_eq_dec M t).
Local Notation mtb t :=
  (map_trans_term (Gen := Gb) (Sk := Sb) V_eq_dec Fk1_eq_dec Att1_eq_dec M t).
Variable HUg : forall g y, tf_gen_img Gad su g = Some y ->
  exists v, tf_gen_img Gad u g = Some v /\ mtb v = tr_ok y.
Variable HUs : forall s y, tf_sk_img Sad su s = Some y ->
  exists v, tf_sk_img Sad u s = Some v /\ mtb v = tr_ok y.

Lemma sf_key_list (P : inst_term V Ty Sym Fk1 Att1 Ga Sa Obj -> Prop) args :
  (forall a, In a args -> P a) ->
  (forall a, P a -> forall r s' r' q, mta a = tr_ok r -> tf_apply Gad Sad u a = inl s' ->
     mtb s' = tr_ok r' -> tf_apply Gad Sad su r = inl q -> q = r') ->
  forall rs ys rs' ys2,
    Forall2 (fun a b => mta a = tr_ok b) args rs ->
    tfa_list Gad Sad u args = inl ys ->
    Forall2 (fun a b => mtb a = tr_ok b) ys rs' ->
    tfa_list Gad Sad su rs = inl ys2 -> ys2 = rs'.
Proof.
  intros HP Hk. induction args as [|a args IH]; intros rs ys rs' ys2 H1 H2 H3 H4.
  - inversion H1; subst. rewrite (tfa_list_nil_inv _ _ _ _ H2) in H3.
    inversion H3; subst. exact (tfa_list_nil_inv _ _ _ _ H4).
  - inversion H1 as [|a' r1 l1 rs1 Hr Hrs]; subst.
    destruct (tfa_list_cons_inv _ _ _ _ _ _ H2) as [y [ys1 [-> [Hy Hys]]]].
    inversion H3 as [|y' r1' l2 rs1' Hr' Hrs']; subst.
    destruct (tfa_list_cons_inv _ _ _ _ _ _ H4) as [y2 [ys2' [-> [Hy2 Hys2]]]].
    f_equal.
    + exact (Hk a (HP a (or_introl eq_refl)) _ _ _ _ Hr Hy Hr' Hy2).
    + apply (IH (fun a Ha => HP a (or_intror Ha)) rs1 ys1 rs1' ys2' Hrs Hys Hrs' Hys2).
Qed.

Lemma sf_key (s : inst_term V Ty Sym Fk1 Att1 Ga Sa Obj) :
  forall r s' r' q, mta s = tr_ok r -> tf_apply Gad Sad u s = inl s' ->
    mtb s' = tr_ok r' -> tf_apply Gad Sad su r = inl q -> q = r'.
Proof.
  induction s as [x|f args IH|a arg IH|k arg IH|g|s|o ty] using term_ind2;
    intros r s' r' q Hr Hs Hr' Hq.
  - cbn in Hr, Hs, Hr', Hq. injection Hr as <-. injection Hs as <-.
    injection Hr' as <-. injection Hq as <-. reflexivity.
  - destruct (proj1 (sf_mt_sym _ _ _ _ _ _ _) Hr) as [rs [-> Hrs]].
    destruct (tfa_sym_inv _ _ _ _ _ _ Hs) as [ys [Hys ->]].
    destruct (proj1 (sf_mt_sym _ _ _ _ _ _ _) Hr') as [rs' [-> Hrs']].
    destruct (tfa_sym_inv _ _ _ _ _ _ Hq) as [ys2 [Hys2 ->]].
    f_equal.
    exact (sf_key_list (fun a => forall r s' r' q, mta a = tr_ok r ->
       tf_apply Gad Sad u a = inl s' -> mtb s' = tr_ok r' ->
       tf_apply Gad Sad su r = inl q -> q = r') args IH
       (fun a Pa => Pa) rs ys rs' ys2 Hrs Hys Hrs' Hys2).
  - destruct (proj1 (sf_mt_att _ _ _ _ _ _ _) Hr)
      as [ra [img [Ha [Himg ->]]]].
    destruct (tfa_att_inv _ _ _ _ _ _ Hs) as [b [Hb ->]].
    destruct (proj1 (sf_mt_att _ _ _ _ _ _ _) Hr')
      as [rb [img' [Hb' [Himg' ->]]]].
    rewrite Himg in Himg'. injection Himg' as <-.
    destruct (tf_apply Gad Sad su ra) as [qa|e] eqn:Hqa.
    + pose proof (IH ra b rb qa Ha Hb Hb' Hqa) as Hq1.
      pose proof (sf_lft_subst_apply Gad Sad su V_eq_dec (ai_var img) ra qa
                    (ai_term img) Hqa) as H2.
      rewrite H2 in Hq. injection Hq as <-. rewrite Hq1. reflexivity.
    + assert (Hn : forall qa, tf_apply Gad Sad su ra <> inl qa).
      { intros qa H. rewrite Hqa in H. discriminate H. }
      pose proof (sf_lft_subst_free Gad Sad su V_eq_dec (G3 := Ga) (S3 := Sa)
                    (ai_var img) ra q (ai_term img) Hn Hq) as Hf1.
      pose proof (sf_lft_subst_free Gad Sad su V_eq_dec (G3 := Gb) (S3 := Sb)
                    (ai_var img) ra q (ai_term img) Hn Hq) as Hf2.
      rewrite Hf1 in Hq. rewrite Hf2.
      rewrite (sf_lft_apply Gad Sad su (ai_term img)) in Hq.
      injection Hq as <-. reflexivity.
  - destruct (proj1 (sf_mt_fk _ _ _ _ _ _ _) Hr)
      as [ra [e [path [Ha [Hk ->]]]]].
    destruct (tfa_fk_inv _ _ _ _ _ _ Hs) as [b [Hb ->]].
    destruct (proj1 (sf_mt_fk _ _ _ _ _ _ _) Hr')
      as [rb [e' [path' [Hb' [Hk' ->]]]]].
    rewrite Hk in Hk'. injection Hk' as <- <-.
    destruct (sf_ap_path_inv Gad Sad su _ _ _ Hq) as [qa [Hqa ->]].
    rewrite (IH ra b rb qa Ha Hb Hb' Hqa). reflexivity.
  - cbn in Hr, Hr'. injection Hr as <-.
    pose proof (tfa_gen_inv _ _ _ _ _ Hs) as Hu.
    pose proof (tfa_gen_inv _ _ _ _ _ Hq) as Hsu.
    destruct (HUg _ _ Hsu) as [v [Hv Hmv]].
    rewrite Hu in Hv. injection Hv as <-.
    rewrite Hr' in Hmv. injection Hmv as <-. reflexivity.
  - cbn in Hr, Hr'. injection Hr as <-.
    pose proof (tfa_sk_inv _ _ _ _ _ Hs) as Hu.
    pose proof (tfa_sk_inv _ _ _ _ _ Hq) as Hsu.
    destruct (HUs _ _ Hsu) as [v [Hv Hmv]].
    rewrite Hu in Hv. injection Hv as <-.
    rewrite Hr' in Hmv. injection Hmv as <-. reflexivity.
  - cbn in Hr, Hs, Hr', Hq. injection Hr as <-. injection Hs as <-.
    injection Hr' as <-. injection Hq as <-. reflexivity.
Qed.
End KeyLemma.

(* ------------------------------------------------------------------ *)
(* Lookups in a list related key by key to another list.               *)
(* ------------------------------------------------------------------ *)

Section F2.
Context {K A B : Type}.
Variable K_eq : forall x y : K, {x = y} + {x <> y}.
Variable R : (K * A) -> (K * B) -> Prop.
Variables (L : list (K * A)) (L' : list (K * B)).
Variable HF : Forall2 (fun p q => fst q = fst p /\ R p q) L L'.

Lemma sf_f2_keys : forall g, has_key L g <-> has_key L' g.
Proof.
  induction HF as [|[a b] [a' b'] l1 l2 [Hk Hr] HF' IH]; intro g; split.
  - intros [v Hv]. contradiction.
  - intros [v Hv]. contradiction.
  - intros [v [Hv|Hv]].
    + injection Hv as <- <-. cbn in Hk. subst a'. exists b'. left. reflexivity.
    + destruct ((proj1 (IH HF' g)) (ex_intro _ v Hv)) as [w Hw]. exists w. right. exact Hw.
  - intros [v [Hv|Hv]].
    + injection Hv as <- <-. cbn in Hk. subst a'. exists b. left. reflexivity.
    + destruct ((proj2 (IH HF' g)) (ex_intro _ v Hv)) as [w Hw]. exists w. right. exact Hw.
Qed.

Lemma sf_f2_has : forall g, has_key L g -> exists w, assoc_lookup K_eq g L' = Some w.
Proof.
  induction HF as [|[a b] [a' b'] l1 l2 [Hk Hr] HF' IH]; intros g [v Hv].
  - contradiction.
  - cbn in Hk. subst a'. cbn. destruct (K_eq g a) as [e|n].
    + exists b'. reflexivity.
    + apply (IH HF'). destruct Hv as [Hv|Hv].
      * injection Hv as Hg _. exfalso. apply n. symmetry. exact Hg.
      * exists v. exact Hv.
Qed.

Lemma sf_f2_look : forall g w, assoc_lookup K_eq g L' = Some w ->
  exists p, In p L /\ fst p = g /\ R p (g, w).
Proof.
  induction HF as [|[a b] [a' b'] l1 l2 [Hk Hr] HF' IH]; intros g w Hl.
  - discriminate Hl.
  - cbn in Hk. subst a'. cbn in Hl. destruct (K_eq g a) as [e|n].
    + injection Hl as <-. subst a. exists (g, b). cbn. repeat split; [left; reflexivity | exact Hr].
    + destruct (IH HF' g w Hl) as [p [Hp [Hf Hrp]]]. exists p. repeat split; [right; exact Hp | exact Hf | exact Hrp].
Qed.

End F2.

Section Back.
Context {K A B D T : Type}.
Variable K_eq : forall x y : K, {x = y} + {x <> y}.
Variable img : K -> option D.
Variable W : D -> T -> Prop.
Variables (L : list (K * A)) (L' : list (K * T)).
Variable HF : Forall2 (fun p q => fst q = fst p /\
    exists v, img (fst p) = Some v /\ W v (snd q)) L L'.

Lemma sf_back_look : forall g w, assoc_lookup K_eq g L' = Some w ->
  exists v, img g = Some v /\ W v w.
Proof.
  intros g w H.
  destruct (sf_f2_look K_eq _ L L' HF g w H) as [p [_ [Hf Hr]]].
  cbn in Hr. rewrite Hf in Hr. exact Hr.
Qed.

Lemma sf_back_has : forall g, has_key L g ->
  exists w, assoc_lookup K_eq g L' = Some w /\ exists v, img g = Some v /\ W v w.
Proof.
  intros g Hk. destruct (sf_f2_has K_eq _ L L' HF g Hk) as [w Hw].
  exists w. split; [exact Hw|]. exact (sf_back_look g w Hw).
Qed.
End Back.


(* ------------------------------------------------------------------ *)
(* Names are preserved by translating; images exist.                   *)
(* ------------------------------------------------------------------ *)

Section NamesFacts.
Context {V Ty Sym En Fk Att Gen Sk Obj : Type}.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.

Lemma sf_names_path (gs : list (Gen * En)) (ss : list (Sk * Ty)) (p : list Fk)
  (r : inst_term V Ty Sym Fk Att Gen Sk Obj) :
  tm_names_in gs ss r -> tm_names_in gs ss (apply_path p r).
Proof.
  revert r. induction p as [|k p IH]; intros r H.
  - exact H.
  - cbn [apply_path]. apply IH. apply tm_fk_intro. exact H.
Qed.

Lemma sf_names_subst (gs : list (Gen * En)) (ss : list (Sk * Ty)) (x : V)
  (ra : inst_term V Ty Sym Fk Att Gen Sk Obj)
  (L : term V Ty Sym Fk Att Empty_set Empty_set Obj) :
  tm_names_in gs ss ra ->
  tm_names_in gs ss (term_subst1 V_eq_dec x ra (sch_term_lift (Gen := Gen) (Sk := Sk) L)).
Proof.
  intro Hra.
  induction L as [y|f args IH|a arg IH|k arg IH|g|s|o ty] using term_ind2.
  - cbn [sch_term_lift term_subst1]. destruct (V_eq_dec x y); [exact Hra | exact I].
  - cbn [sch_term_lift term_subst1]. rewrite !map_map.
    apply tm_sym_intro. intros y Hy. apply in_map_iff in Hy.
    destruct Hy as [a [<- Ha]]. exact (IH a Ha).
  - cbn [sch_term_lift term_subst1]. apply tm_att_intro. exact IH.
  - cbn [sch_term_lift term_subst1]. apply tm_fk_intro. exact IH.
  - destruct g.
  - destruct s.
  - exact I.
Qed.
End NamesFacts.

Section Names3.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj : Type}.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variables (GJ : list (G * En1)) (SJ : list (S * Ty))
          (GJ' : list (G * En2)) (SJ' : list (S * Ty)).
Variable HG : forall g, has_key GJ g -> has_key GJ' g.
Variable HS : forall s, has_key SJ s -> has_key SJ' s.

Lemma sf_names_trans (s : inst_term V Ty Sym Fk1 Att1 G S Obj) :
  forall r, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M s = tr_ok r ->
    tm_names_in GJ SJ s -> tm_names_in GJ' SJ' r.
Proof.
  induction s as [x|f args IH|a arg IH|k arg IH|g|s|o ty] using term_ind2;
    intros r Hr Hn.
  - cbn in Hr. injection Hr as <-. exact I.
  - destruct (proj1 (sf_mt_sym _ _ _ _ _ _ _) Hr) as [rs [-> Hrs]].
    apply tm_sym_intro. intros y Hy.
    assert (Hall : forall args0 : list (inst_term V Ty Sym Fk1 Att1 G S Obj),
      (forall a, In a args0 -> forall r, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a = tr_ok r ->
         tm_names_in GJ SJ a -> tm_names_in GJ' SJ' r) ->
      (forall a, In a args0 -> tm_names_in GJ SJ a) ->
      forall rs0, Forall2 (fun a b => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a = tr_ok b) args0 rs0 ->
      forall y0, In y0 rs0 -> tm_names_in GJ' SJ' y0).
    { clear Hr Hrs Hy rs y IH Hn. intro args0.
      induction args0 as [|a args0 IH2]; intros IHa Hna rs0 HF y0 Hy0.
      - inversion HF; subst. contradiction.
      - inversion HF as [|a' b l1 l2 Hab Hl]; subst. destruct Hy0 as [<-|Hy0].
        + exact (IHa a (or_introl eq_refl) _ Hab (Hna a (or_introl eq_refl))).
        + exact (IH2 (fun x Hx => IHa x (or_intror Hx)) (fun x Hx => Hna x (or_intror Hx)) _ Hl y0 Hy0). }
    exact (Hall args IH (tm_sym_all _ _ _ _ Hn) rs Hrs y Hy).
  - destruct (proj1 (sf_mt_att _ _ _ _ _ _ _) Hr) as [ra [img [Ha [Himg ->]]]].
    apply sf_names_subst. exact (IH ra Ha (tm_att_in _ _ _ _ Hn)).
  - destruct (proj1 (sf_mt_fk _ _ _ _ _ _ _) Hr) as [ra [e [path [Ha [Hk ->]]]]].
    apply sf_names_path. exact (IH ra Ha (tm_fk_in _ _ _ _ Hn)).
  - cbn in Hr. injection Hr as <-. exact (HG g Hn).
  - cbn in Hr. injection Hr as <-. exact (HS s Hn).
  - cbn in Hr. injection Hr as <-. exact I.
Qed.
End Names3.

Lemma sf_f2_exists {K A B : Type} (L : list (K * A)) (Q : K -> B -> Prop) :
  (forall p, In p L -> exists b, Q (fst p) b) ->
  exists L', Forall2 (fun p q => fst q = fst p /\ Q (fst p) (snd q)) L L'.
Proof.
  induction L as [|[k a] L IH]; intro H.
  - exists []. constructor.
  - destruct (H (k, a) (or_introl eq_refl)) as [b Hb].
    destruct (IH (fun p Hp => H p (or_intror Hp))) as [L' HL'].
    exists ((k, b) :: L'). constructor; [split; [reflexivity | exact Hb] | exact HL'].
Qed.

Section Key2.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Ga Sa Gb Sb Obj : Type}.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variables (Gad : EqD Ga) (Sad : EqD Sa).
Variable u : transform V Ty En1 Sym Fk1 Att1 Ga Sa Gb Sb Obj.
Variable su : transform V Ty En2 Sym Fk2 Att2 Ga Sa Gb Sb Obj.
Variables (GJ : list (Ga * En1)) (SJ : list (Sa * Ty)).
Local Notation mta t :=
  (map_trans_term (Gen := Ga) (Sk := Sa) V_eq_dec Fk1_eq_dec Att1_eq_dec M t).
Local Notation mtb t :=
  (map_trans_term (Gen := Gb) (Sk := Sb) V_eq_dec Fk1_eq_dec Att1_eq_dec M t).
Variable HDg : forall g, has_key GJ g ->
  exists v y, tf_gen_img Gad u g = Some v /\ mtb v = tr_ok y /\
              tf_gen_img Gad su g = Some y.
Variable HDs : forall s, has_key SJ s ->
  exists v y, tf_sk_img Sad u s = Some v /\ mtb v = tr_ok y /\
              tf_sk_img Sad su s = Some y.

Lemma sf_key2 (s : inst_term V Ty Sym Fk1 Att1 Ga Sa Obj) :
  forall r, mta s = tr_ok r -> tm_names_in GJ SJ s ->
  exists w r' q, tf_apply Gad Sad u s = inl w /\ mtb w = tr_ok r' /\
                 tf_apply Gad Sad su r = inl q.
Proof.
  induction s as [x|f args IH|a arg IH|k arg IH|g|s|o ty] using term_ind2;
    intros r Hr Hn.
  - cbn in Hr. injection Hr as <-. exists (t_var x), (t_var x), (t_var x). repeat split; reflexivity.
  - destruct (proj1 (sf_mt_sym _ _ _ _ _ _ _) Hr) as [rs [-> Hrs]].
    assert (Hall : forall args, (forall a, In a args -> mta a = mta a /\
        forall r, mta a = tr_ok r -> tm_names_in GJ SJ a ->
          exists w r' q, tf_apply Gad Sad u a = inl w /\ mtb w = tr_ok r' /\ tf_apply Gad Sad su r = inl q) ->
      forall rs, Forall2 (fun a b => mta a = tr_ok b) args rs ->
      (forall a, In a args -> tm_names_in GJ SJ a) ->
      exists ws rs' qs, tfa_list Gad Sad u args = inl ws /\
        Forall2 (fun a b => mtb a = tr_ok b) ws rs' /\ tfa_list Gad Sad su rs = inl qs).
    { clear. intros args. induction args as [|a args IH2]; intros IHa rs HF Hna.
      - inversion HF; subst. exists [], [], []. refine (conj eq_refl (conj _ eq_refl)). constructor.
      - inversion HF as [|a' b l1 l2 Hab Hl]; subst.
        destruct (proj2 (IHa a (or_introl eq_refl)) b Hab (Hna a (or_introl eq_refl)))
          as [w [r' [q [H1 [H2 H3]]]]].
        destruct (IH2 (fun x Hx => IHa x (or_intror Hx)) l2 Hl
                   (fun x Hx => Hna x (or_intror Hx))) as [ws [rs' [qs [K1 [K2 K3]]]]].
        exists (w :: ws), (r' :: rs'), (q :: qs).
        refine (conj _ (conj _ _)).
        + apply tfa_list_cons_cong; assumption.
        + constructor; assumption.
        + apply tfa_list_cons_cong; assumption. }
    destruct (Hall args (fun a Ha => conj eq_refl (IH a Ha)) rs Hrs
                (tm_sym_all _ _ _ _ Hn)) as [ws [rs' [qs [K1 [K2 K3]]]]].
    exists (t_sym f ws), (t_sym f rs'), (t_sym f qs). repeat split.
    + apply tfa_sym_cong. exact K1.
    + apply (proj2 (sf_mt_sym _ _ _ _ _ _ _)). exists rs'. split; [reflexivity | exact K2].
    + apply tfa_sym_cong. exact K3.
  - destruct (proj1 (sf_mt_att _ _ _ _ _ _ _) Hr) as [ra [img [Ha [Himg ->]]]].
    destruct (IH ra Ha (tm_att_in _ _ _ _ Hn)) as [w [rb [qa [H1 [H2 H3]]]]].
    exists (t_att a w).
    exists (term_subst1 V_eq_dec (ai_var img) rb (sch_term_lift (Gen := Gb) (Sk := Sb) (ai_term img))).
    exists (term_subst1 V_eq_dec (ai_var img) qa (sch_term_lift (Gen := Gb) (Sk := Sb) (ai_term img))).
    repeat split.
    + apply tfa_att_cong. exact H1.
    + apply (proj2 (sf_mt_att _ _ _ _ _ _ _)). exists rb, img. repeat split; assumption.
    + exact (sf_lft_subst_apply Gad Sad su V_eq_dec (ai_var img) ra qa (ai_term img) H3).
  - destruct (proj1 (sf_mt_fk _ _ _ _ _ _ _) Hr) as [ra [e [path [Ha [Hk ->]]]]].
    destruct (IH ra Ha (tm_fk_in _ _ _ _ Hn)) as [w [rb [qa [H1 [H2 H3]]]]].
    exists (t_fk k w), (apply_path path rb), (apply_path path qa). repeat split.
    + apply tfa_fk_cong. exact H1.
    + apply (proj2 (sf_mt_fk _ _ _ _ _ _ _)). exists rb, e, path. repeat split; assumption.
    + exact (sf_ap_path_cong Gad Sad su path ra qa H3).
  - cbn in Hr. injection Hr as <-.
    destruct (HDg g Hn) as [v [y [H1 [H2 H3]]]].
    exists v, y, y. repeat split.
    + exact (tfa_gen_of _ _ _ _ _ H1).
    + exact H2.
    + exact (tfa_gen_of _ _ _ _ _ H3).
  - cbn in Hr. injection Hr as <-.
    destruct (HDs s Hn) as [v [y [H1 [H2 H3]]]].
    exists v, y, y. repeat split.
    + exact (tfa_sk_of _ _ _ _ _ H1).
    + exact H2.
    + exact (tfa_sk_of _ _ _ _ _ H3).
  - cbn in Hr. injection Hr as <-.
    exists (t_obj o ty), (t_obj o ty), (t_obj o ty). repeat split; reflexivity.
Qed.
End Key2.

(* ------------------------------------------------------------------ *)
(* Composition law.                                                    *)
(* ------------------------------------------------------------------ *)

Lemma sigma_functor_comp_proof : sigma_functor_comp.
Proof.
  unfold sigma_functor_comp.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenI SkI GenJ SkJ GenK SkK Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec
    GenK_eq_dec SkK_eq_dec Obj_eq_dec PresJS_eq_dec PresJT_eq_dec
    oI oJ oJ' oK oI' oK' dI dI' dJ dJ' dK dK' fI fJ fJ' fK fI' fK' M t u c ot ou oc c'
    Hc Ht Hu Hcc Hc'.
  destruct (proj1 (sigma_trans_ok_iff_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ot) Ht)
    as [Ht1 [Ht2 [Ht3 [Ht4 [Ht5 Ht6]]]]].
  destruct (proj1 (sigma_trans_ok_iff_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ou) Hu)
    as [Hu1 [Hu2 [Hu3 [Hu4 [Hu5 Hu6]]]]].
  destruct (proj1 (sigma_trans_ok_iff_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ oc) Hcc)
    as [Hc1 [Hc2 [Hc3 [Hc4 [Hc5 Hc6]]]]].
  pose proof (sf_tables_pres _ _ _ _ _ _ Ht1) as Pt1.
  pose proof (sf_tables_pres _ _ _ _ _ _ Hc1) as Pc1.
  pose proof (sf_tables_pres _ _ _ _ _ _ Hu2) as Pu2.
  pose proof (sf_tables_pres _ _ _ _ _ _ Hc2) as Pc2.
  destruct (tfc_src_dst GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec
              PresJS_eq_dec t u c Hc) as [Hcs Hcd].
  destruct (tfc_inv GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec
              PresJS_eq_dec t u c Hc) as [Hdt _].
  rewrite Hcs in Pc1. rewrite Hcd in Pc2.
  assert (Esrc : sgt_out_pres (sto_src ot) = sgt_out_pres (sto_src oc)).
  { rewrite Pt1 in Pc1. injection Pc1 as H. exact H. }
  assert (Edst : sgt_out_pres (sto_dst ou) = sgt_out_pres (sto_dst oc)).
  { rewrite Pu2 in Pc2. injection Pc2 as H. exact H. }
  destruct (tf_comp_images_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc') as [Hs' [Hd' [Hig His]]].
  (* keys of the sigma presentation are those of I *)
  destruct (sf_pres_parts M _ _ Pt1) as [Hsk [gs [Hgs Hgg]]].
  pose proof (sigma_gens_fwd (Sk := SkI) En1_eq_dec M _ _ Hgs) as Hfw.
  assert (Hkeys : forall g, has_key (inst_gens (sgt_out_pres (sto_src ot))) g <->
                            has_key (inst_gens (tf_src t)) g).
  { intro g. rewrite Hgg. split; intro Hk.
    - exact (proj2 (sf_f2_keys _ _ _ Hfw g) Hk).
    - exact (proj1 (sf_f2_keys _ _ _ Hfw g) Hk). }
  assert (Hkeys' : forall s, has_key (inst_sks (sgt_out_pres (sto_src ot))) s <->
                            has_key (inst_sks (tf_src t)) s).
  { intro s. rewrite Hsk. split; intro Hk; exact Hk. }
  assert (HUg : forall g y, tf_gen_img GenJ_eq_dec (sto_trans ou) g = Some y ->
    exists v, tf_gen_img GenJ_eq_dec u g = Some v /\
      map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok y).
  { intros g y H.
    exact (sf_back_look GenJ_eq_dec (tf_gen_img GenJ_eq_dec u)
      (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
      Hu5 g y H). }
  assert (HUs : forall s y, tf_sk_img SkJ_eq_dec (sto_trans ou) s = Some y ->
    exists v, tf_sk_img SkJ_eq_dec u s = Some v /\
      map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok y).
  { intros g y H.
    exact (sf_back_look SkJ_eq_dec (tf_sk_img SkJ_eq_dec u)
      (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
      Hu6 g y H). }
  refine (conj _ (conj _ (conj _ _))).
  - rewrite Hc3, Hs', Ht3. symmetry. exact Esrc.
  - rewrite Hc4, Hd', Hu4. symmetry. exact Edst.
  - intros g Hk. rewrite Hc3 in Hk.
    destruct (sf_back_has GenI_eq_dec (tf_gen_img GenI_eq_dec c)
      (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
      Hc5 g Hk) as [w1 [Hw1 [vc [Hvc Hmc]]]].
    assert (Hk1 : has_key (inst_gens (tf_src t)) g).
    { apply Hkeys. rewrite Esrc. exact Hk. }
    assert (Hk2 : has_key (inst_gens (tf_src (sto_trans ot))) g).
    { rewrite Ht3. rewrite Esrc. exact Hk. }
    destruct (Hig g Hk2) as [vv [w' [Hvv [Hw' Hc'g]]]].
    destruct (sf_back_look GenI_eq_dec (tf_gen_img GenI_eq_dec t)
      (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
      Ht5 g vv Hvv) as [v0 [Hv0 Hm0]].
    destruct (tfc_img_gen GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec
              PresJS_eq_dec t u c g Hc Hk1) as [v1 [w1c [Hv1 [Hw1c Hcg]]]].
    rewrite Hv1 in Hv0. injection Hv0 as <-.
    rewrite Hcg in Hvc. injection Hvc as <-.
    pose proof (sf_key V_eq_dec Fk1_eq_dec Att1_eq_dec M GenJ_eq_dec SkJ_eq_dec u
      (sto_trans ou) HUg HUs v1 vv w1c w1 w' Hm0 Hw1c Hmc Hw') as Heq.
    transitivity (Some w1); [exact Hw1|].
    rewrite Hc'g, Heq. reflexivity.
  - intros s Hk. rewrite Hc3 in Hk.
    destruct (sf_back_has SkI_eq_dec (tf_sk_img SkI_eq_dec c)
      (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
      Hc6 s Hk) as [w1 [Hw1 [vc [Hvc Hmc]]]].
    assert (Hk1 : has_key (inst_sks (tf_src t)) s).
    { apply Hkeys'. rewrite Esrc. exact Hk. }
    assert (Hk2 : has_key (inst_sks (tf_src (sto_trans ot))) s).
    { rewrite Ht3. rewrite Esrc. exact Hk. }
    destruct (His s Hk2) as [vv [w' [Hvv [Hw' Hc'g]]]].
    destruct (sf_back_look SkI_eq_dec (tf_sk_img SkI_eq_dec t)
      (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
      Ht6 s vv Hvv) as [v0 [Hv0 Hm0]].
    destruct (tfc_img_sk GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec
              PresJS_eq_dec t u c s Hc Hk1) as [v1 [w1c [Hv1 [Hw1c Hcg]]]].
    rewrite Hv1 in Hv0. injection Hv0 as <-.
    rewrite Hcg in Hvc. injection Hvc as <-.
    pose proof (sf_key V_eq_dec Fk1_eq_dec Att1_eq_dec M GenJ_eq_dec SkJ_eq_dec u
      (sto_trans ou) HUg HUs v1 vv w1c w1 w' Hm0 Hw1c Hmc Hw') as Heq.
    transitivity (Some w1); [exact Hw1|].
    rewrite Hc'g, Heq. reflexivity.
Qed.

(* The keys of a computed Sigma presentation are those of the source. *)
Lemma sf_keys_of {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj) :
  sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I = sp_ok J ->
  (forall g, has_key (inst_gens J) g <-> has_key (inst_gens I) g) /\
  (forall s, has_key (inst_sks J) s <-> has_key (inst_sks I) s) /\
  inst_sks J = inst_sks I.
Proof.
  intro H.
  destruct (sf_pres_parts M _ _ H) as [Hsk [gs [Hgs Hgg]]].
  pose proof (sigma_gens_fwd (Sk := Sk) En1_eq_dec M _ _ Hgs) as Hfw.
  refine (conj _ (conj _ Hsk)).
  - intro g. rewrite Hgg. split; intro Hk.
    + exact (proj2 (sf_f2_keys _ _ _ Hfw g) Hk).
    + exact (proj1 (sf_f2_keys _ _ _ Hfw g) Hk).
  - intro s. rewrite Hsk. split; intro Hk; exact Hk.
Qed.

Lemma sigma_functor_comp_defined_proof : sigma_functor_comp_defined.
Proof.
  unfold sigma_functor_comp_defined.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenI SkI GenJ SkJ GenK SkK Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec
    GenK_eq_dec SkK_eq_dec Obj_eq_dec PresJS_eq_dec PresJT_eq_dec
    oI oJ oJ' oK dI dJ dJ' dK fI fJ fJ' fK M t u c ot ou
    Hc Hn Ht Hu.
  destruct (proj1 (sigma_trans_ok_iff_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ot) Ht)
    as [Ht1 [Ht2 [Ht3 [Ht4 [Ht5 Ht6]]]]].
  destruct (proj1 (sigma_trans_ok_iff_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ou) Hu)
    as [Hu1 [Hu2 [Hu3 [Hu4 [Hu5 Hu6]]]]].
  pose proof (sf_tables_pres _ _ _ _ _ _ Ht1) as Pt1.
  pose proof (sf_tables_pres _ _ _ _ _ _ Ht2) as Pt2.
  pose proof (sf_tables_pres _ _ _ _ _ _ Hu1) as Pu1.
  pose proof (sf_tables_pres _ _ _ _ _ _ Hu2) as Pu2.
  destruct (tfc_src_dst GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec
              PresJS_eq_dec t u c Hc) as [Hcs Hcd].
  destruct (tfc_inv GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec
              PresJS_eq_dec t u c Hc) as [Hdt _].
  assert (Emid : sgt_out_pres (sto_dst ot) = sgt_out_pres (sto_src ou)).
  { rewrite Hdt in Pt2. rewrite Pt2 in Pu1. injection Pu1 as H. exact H. }
  destruct (sf_keys_of _ _ _ _ _ _ _ Pt1) as [KtG [KtS _]].
  destruct (sf_keys_of _ _ _ _ _ _ _ Pt2) as [KjG [KjS KjE]].
  destruct (sf_keys_of _ _ _ _ _ _ _ Pu1) as [KuG [KuS _]].
  set (Wt := fun v (w : inst_term V Ty Sym Fk2 Att2 GenJ SkJ Obj) =>
    map_trans_term (Gen := GenJ) (Sk := SkJ) V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w).
  assert (HDg : forall g, has_key (inst_gens (tf_src u)) g ->
    exists v y, tf_gen_img GenJ_eq_dec u g = Some v /\
      map_trans_term (Gen := GenK) (Sk := SkK) V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok y /\
      tf_gen_img GenJ_eq_dec (sto_trans ou) g = Some y).
  { intros g Hk.
    destruct (sf_back_has GenJ_eq_dec (tf_gen_img GenJ_eq_dec u)
      (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
      Hu5 g (proj2 (KuG g) Hk)) as [y [Hy [v [Hv Hm]]]].
    exists v, y. exact (conj Hv (conj Hm Hy)). }
  assert (HDs : forall s, has_key (inst_sks (tf_src u)) s ->
    exists v y, tf_sk_img SkJ_eq_dec u s = Some v /\
      map_trans_term (Gen := GenK) (Sk := SkK) V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok y /\
      tf_sk_img SkJ_eq_dec (sto_trans ou) s = Some y).
  { intros g Hk.
    destruct (sf_back_has SkJ_eq_dec (tf_sk_img SkJ_eq_dec u)
      (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
      Hu6 g (proj2 (KuS g) Hk)) as [y [Hy [v [Hv Hm]]]].
    exists v, y. exact (conj Hv (conj Hm Hy)). }
  destruct Hn as [HnG HnS].
  (* every declared generator of I has a translated image in the composite *)
  assert (Himg : forall g, has_key (inst_gens (tf_src t)) g ->
    exists v, tf_gen_img GenI_eq_dec c g = Some v /\
      exists r, map_trans_term (Gen := GenK) (Sk := SkK) V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok r).
  { intros g Hk.
    destruct (tfc_img_gen GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec
              PresJS_eq_dec t u c g Hc Hk) as [v1 [w1c [Hv1 [Hw1c Hcg]]]].
    destruct (sf_back_has GenI_eq_dec (tf_gen_img GenI_eq_dec t)
      (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
      Ht5 g (proj2 (KtG g) Hk)) as [vv [Hvv [v0 [Hv0 Hm0]]]].
    rewrite Hv1 in Hv0. injection Hv0 as <-.
    pose proof (HnG g v1 Hk Hv1) as Hnm. rewrite Hdt in Hnm.
    destruct (sf_key2 V_eq_dec Fk1_eq_dec Att1_eq_dec M GenJ_eq_dec SkJ_eq_dec u
      (sto_trans ou) (inst_gens (tf_src u)) (inst_sks (tf_src u)) HDg HDs
      v1 vv Hm0 Hnm) as [w [r' [q [H1 [H2 _]]]]].
    rewrite Hw1c in H1. injection H1 as <-.
    exists w1c. split; [exact Hcg | exists r'; exact H2]. }
  assert (Himgs : forall s, has_key (inst_sks (tf_src t)) s ->
    exists v, tf_sk_img SkI_eq_dec c s = Some v /\
      exists r, map_trans_term (Gen := GenK) (Sk := SkK) V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok r).
  { intros g Hk.
    destruct (tfc_img_sk GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec
              PresJS_eq_dec t u c g Hc Hk) as [v1 [w1c [Hv1 [Hw1c Hcg]]]].
    destruct (sf_back_has SkI_eq_dec (tf_sk_img SkI_eq_dec t)
      (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
      Ht6 g (proj2 (KtS g) Hk)) as [vv [Hvv [v0 [Hv0 Hm0]]]].
    rewrite Hv1 in Hv0. injection Hv0 as <-.
    pose proof (HnS g v1 Hk Hv1) as Hnm. rewrite Hdt in Hnm.
    destruct (sf_key2 V_eq_dec Fk1_eq_dec Att1_eq_dec M GenJ_eq_dec SkJ_eq_dec u
      (sto_trans ou) (inst_gens (tf_src u)) (inst_sks (tf_src u)) HDg HDs
      v1 vv Hm0 Hnm) as [w [r' [q [H1 [H2 _]]]]].
    rewrite Hw1c in H1. injection H1 as <-.
    exists w1c. split; [exact Hcg | exists r'; exact H2]. }
  (* the composite of the two Sigma transforms *)
  assert (Htot_t : tf_total GenI_eq_dec SkI_eq_dec (sto_trans ot)).
  { split.
    - intros g Hk. rewrite Ht3 in Hk.
      destruct (sf_back_has GenI_eq_dec (tf_gen_img GenI_eq_dec t)
        (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
        Ht5 g Hk) as [y [Hy _]].
      exists y. exact Hy.
    - intros g Hk. rewrite Ht3 in Hk.
      destruct (sf_back_has SkI_eq_dec (tf_sk_img SkI_eq_dec t)
        (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
        Ht6 g Hk) as [y [Hy _]].
      exists y. exact Hy. }
  assert (Htot_u : tf_total GenJ_eq_dec SkJ_eq_dec (sto_trans ou)).
  { split.
    - intros g Hk. rewrite Hu3 in Hk.
      destruct (sf_back_has GenJ_eq_dec (tf_gen_img GenJ_eq_dec u)
        (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
        Hu5 g Hk) as [y [Hy _]].
      exists y. exact Hy.
    - intros g Hk. rewrite Hu3 in Hk.
      destruct (sf_back_has SkJ_eq_dec (tf_sk_img SkJ_eq_dec u)
        (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
        Hu6 g Hk) as [y [Hy _]].
      exists y. exact Hy. }
  assert (Hnam_t : tf_names_in_dst GenI_eq_dec SkI_eq_dec (sto_trans ot)).
  { split.
    - intros g v Hk Hv. rewrite Ht3 in Hk.
      destruct (sf_back_look GenI_eq_dec (tf_gen_img GenI_eq_dec t)
        (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
        Ht5 g v Hv) as [v0 [Hv0 Hm0]].
      pose proof (HnG g v0 (proj1 (KtG g) Hk) Hv0) as Hnm.
      rewrite Ht4.
      exact (sf_names_trans V_eq_dec Fk1_eq_dec Att1_eq_dec M
        (inst_gens (tf_dst t)) (inst_sks (tf_dst t))
        (inst_gens (sgt_out_pres (sto_dst ot))) (inst_sks (sgt_out_pres (sto_dst ot)))
        (fun g H => proj2 (KjG g) H) (fun s H => proj2 (KjS s) H) v0 v Hm0 Hnm).
    - intros g v Hk Hv. rewrite Ht3 in Hk.
      destruct (sf_back_look SkI_eq_dec (tf_sk_img SkI_eq_dec t)
        (fun v w => map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w) _ _
        Ht6 g v Hv) as [v0 [Hv0 Hm0]].
      pose proof (HnS g v0 (proj1 (KtS g) Hk) Hv0) as Hnm.
      rewrite Ht4.
      exact (sf_names_trans V_eq_dec Fk1_eq_dec Att1_eq_dec M
        (inst_gens (tf_dst t)) (inst_sks (tf_dst t))
        (inst_gens (sgt_out_pres (sto_dst ot))) (inst_sks (sgt_out_pres (sto_dst ot)))
        (fun g H => proj2 (KjG g) H) (fun s H => proj2 (KjS s) H) v0 v Hm0 Hnm). }
  assert (Hdm : tf_dst (sto_trans ot) = tf_src (sto_trans ou)).
  { rewrite Ht4, Hu3. exact Emid. }
  destruct (tf_comp_defined_proof _ _ _ _ _ _ _ _ _ _ _ _ _ GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec PresJT_eq_dec _ _ Hdm Htot_t Hnam_t Htot_u) as [c' [Hc' _]].
  (* the translated composite *)
  destruct (sf_f2_exists (inst_gens (sgt_out_pres (sto_src ot)))
    (fun g w => exists v, tf_gen_img GenI_eq_dec c g = Some v /\
       map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w)) as [L1 HL1].
  { intros [g e] Hin. cbn.
    destruct (Himg g (proj1 (KtG g) (ex_intro _ e Hin))) as [v [Hv [r Hr]]].
    exists r, v. exact (conj Hv Hr). }
  destruct (sf_f2_exists (inst_sks (sgt_out_pres (sto_src ot)))
    (fun g w => exists v, tf_sk_img SkI_eq_dec c g = Some v /\
       map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok w)) as [L2 HL2].
  { intros [g e] Hin. cbn.
    destruct (Himgs g (proj1 (KtS g) (ex_intro _ e Hin))) as [v [Hv [r Hr]]].
    exists r, v. exact (conj Hv Hr). }
  set (oc := mk_sigma_trans_out
    (sto_src ot) (sto_dst ou)
    (Build_transform
       (sgt_out_pres (sto_src ot)) (sgt_out_pres (sto_dst ou)) L1 L2)).
  assert (Hcc : sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenI_eq_dec SkI_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
      oI dI fI oK dK fK M c = str_ok oc).
  { apply (proj2 (sigma_trans_ok_iff_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ oc)).
    refine (conj _ (conj _ (conj eq_refl (conj eq_refl (conj _ _))))).
    - rewrite Hcs. exact Ht1.
    - rewrite Hcd. exact Hu2.
    - exact HL1.
    - exact HL2. }
  exists oc, c'.
  refine (conj Hcc (conj Hc' _)).
  exact (sigma_functor_comp_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    GenI SkI GenJ SkJ GenK SkK Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenI_eq_dec SkI_eq_dec
    GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec PresJS_eq_dec PresJT_eq_dec
    oI oJ oJ' oK oI oK dI dI dJ dJ' dK dK fI fJ fJ' fK fI fK M t u c ot ou oc c'
    Hc Ht Hu Hcc Hc').
Qed.
