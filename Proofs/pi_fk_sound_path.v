(* Helpers for pi_fk_sound (piece pi-fk-sound).
   Generic facts about paths of T used by the path-equation case:
   - pfs_maps_to_lookup: maps_to gives key_lookup (first entry);
   - pfs_end_snoc: pfc_path_end one key further;
   - pfs_classify: an entity-sorted term in the context of an equation
     (x: t) is a path of x whose keys go from t to its sort;
   - pfs_omap_ext, pfs_omap_fst: pfc_omap is extensional, and when f
     keeps its argument as first component the output covers the input.
   All Qed, no axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_schema Spec.base_saturate
  Spec.base_term_type Spec.base_schema_check Spec.pi_fk_path_comp.

Lemma pfs_maps_to_lookup :
  forall (K X : Type) (dec : forall x y : K, {x = y} + {x <> y})
         (l : list (K * X)) (k : K) (v : X),
    Spec.base_term_type.maps_to l k v ->
    Spec.base_saturate.key_lookup dec k l = Some v.
Proof.
  intros K X dec l k v (l1 & l2 & -> & Hn).
  induction l1 as [| [k' v'] l1 IH]; cbn [app Spec.base_saturate.key_lookup].
  - destruct (dec k k) as [_ | Hne]; [reflexivity | contradiction].
  - destruct (dec k k') as [<- | _].
    + exfalso. apply (Hn v'). left. reflexivity.
    + apply IH. intros w Hw. apply (Hn w). right. exact Hw.
Qed.

Lemma pfs_end_snoc :
  forall (V Ty En Sym Fk Att Obj : Type)
         (En_eq_dec : forall x y : En, {x = y} + {x <> y})
         (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
         (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (ks : list Fk) (t en1 en2 : En) (k : Fk),
    Spec.pi_fk_path_comp.pfc_path_end En_eq_dec Fk_eq_dec sc t ks = Some en1 ->
    Spec.base_saturate.key_lookup Fk_eq_dec k (Spec.base_schema.sch_fks sc)
      = Some (en1, en2) ->
    Spec.pi_fk_path_comp.pfc_path_end En_eq_dec Fk_eq_dec sc t (ks ++ [k])
      = Some en2.
Proof.
  intros V Ty En Sym Fk Att Obj En_eq_dec Fk_eq_dec sc ks.
  induction ks as [| k0 ks IH]; intros t en1 en2 k H Hk.
  - cbn in H. injection H as <-. cbn [app Spec.pi_fk_path_comp.pfc_path_end].
    rewrite Hk. destruct (En_eq_dec t t) as [_ | Hne]; [reflexivity | contradiction].
  - cbn [app Spec.pi_fk_path_comp.pfc_path_end] in H |- *.
    destruct (Spec.base_saturate.key_lookup Fk_eq_dec k0 (Spec.base_schema.sch_fks sc))
      as [[s t''] |]; [| discriminate H].
    destruct (En_eq_dec s t) as [_ | _]; [| discriminate H].
    exact (IH t'' en1 en2 k H Hk).
Qed.

Lemma pfs_classify :
  forall (V Ty En Sym Fk Att Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (En_eq_dec : forall x y : En, {x = y} + {x <> y})
         (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (x : V) (t : En) (u : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) (en : En),
    Spec.base_term_type.has_sort obj_test
      (Spec.base_schema_check.sch_decls java_tys S) [] [(x, t)] u
      (Spec.base_term_type.s_en en) ->
    exists ks,
      Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec x u = Some ks
      /\ Spec.pi_fk_path_comp.pfc_path_end En_eq_dec Fk_eq_dec S t ks = Some en.
Proof.
  intros V Ty En Sym Fk Att Obj Cls V_eq_dec En_eq_dec Fk_eq_dec java_tys obj_test S x t u.
  induction u as [v | f args | a arg IH | k arg IH | g | s | c ty]; intros en H.
  - inversion H as [| v0 en0 Hm Hnk Hsd | | | | | |]; subst.
    destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [| p l1].
    + cbn in Hl. injection Hl as Hxv Hten _. subst.
      exists []. cbn. destruct (V_eq_dec v v) as [_ | Hne]; [| contradiction].
      split; reflexivity.
    + cbn in Hl. injection Hl as _ Hl. destruct l1; discriminate Hl.
  - inversion H.
  - inversion H.
  - inversion H; subst.
    match goal with
    | Hm : Spec.base_term_type.maps_to _ k (?e1, en),
      Ha : Spec.base_term_type.has_sort _ _ _ _ arg (Spec.base_term_type.s_en ?e1) |- _ =>
        destruct (IH e1 Ha) as (ks & Hks & Hend);
        pose proof (pfs_maps_to_lookup _ _ Fk_eq_dec _ _ _ Hm) as Hk
    end.
    exists (ks ++ [k]). cbn [Spec.pi_fk_path_comp.pfc_path_fks]. rewrite Hks.
    split; [reflexivity |].
    exact (pfs_end_snoc _ _ _ _ _ _ _ En_eq_dec Fk_eq_dec S ks t _ en k Hend Hk).
  - destruct g.
  - destruct s.
  - inversion H.
Qed.

Lemma pfs_omap_ext :
  forall (A B : Type) (f g : A -> option B) (l : list A),
    (forall a, f a = g a) ->
    Spec.pi_fk_path_comp.pfc_omap f l = Spec.pi_fk_path_comp.pfc_omap g l.
Proof.
  intros A B f g l H. induction l as [| a l IH]; cbn [Spec.pi_fk_path_comp.pfc_omap].
  - reflexivity.
  - rewrite H, IH. reflexivity.
Qed.

Lemma pfs_omap_fst :
  forall (A C : Type) (f : A -> option (A * C)) (l : list A) (l' : list (A * C)) (a : A),
    (forall a0 b, f a0 = Some b -> fst b = a0) ->
    Spec.pi_fk_path_comp.pfc_omap f l = Some l' ->
    In a l ->
    exists c, In (a, c) l'.
Proof.
  intros A C f l. induction l as [| a0 l IH]; intros l' a Hf Hm Hin.
  - destruct Hin.
  - cbn [Spec.pi_fk_path_comp.pfc_omap] in Hm.
    destruct (f a0) as [b |] eqn:Hb; [| discriminate Hm].
    destruct (Spec.pi_fk_path_comp.pfc_omap f l) as [bs |] eqn:Hbs; [| discriminate Hm].
    injection Hm as <-.
    destruct Hin as [<- | Hin].
    + pose proof (Hf _ _ Hb) as Hfst. destruct b as [a1 c]. cbn in Hfst. subst a1.
      exists c. left. reflexivity.
    + destruct (IH bs a Hf eq_refl Hin) as (c & Hc). exists c. right. exact Hc.
Qed.

Print Assumptions pfs_classify.
Print Assumptions pfs_omap_fst.
