(* Helper for eval-coeval-chain: tf_apply of a generator under
   ccc_transform returns the image F g, for every g listed in the
   presentation's generators. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_instance
  Spec.base_transform Spec.eval_coeval_chain.
From CqlCoq Require Spec.base_term_type.

Lemma assoc_lookup_map_fst {K X Y : Type}
    (Kdec : forall x y : K, {x = y} + {x <> y}) (f : K -> Y)
    (l : list (K * X)) (g : K) (en : X) :
  In (g, en) l ->
  Spec.base_term_type.assoc_lookup Kdec g
    (map (fun p => (fst p, f (fst p))) l) = Some (f g).
Proof.
  induction l as [|[k x] l IH]; simpl; [intros []|].
  intros [H|H].
  - inversion H; subst. simpl. destruct (Kdec g g) as [_|n]; [reflexivity|congruence].
  - simpl. destruct (Kdec g k) as [e|n].
    + subst. reflexivity.
    + apply IH, H.
Qed.

Lemma ccc_tf_apply_gen {V Ty En Sym Fk Att G1 K1 G2 K2 Obj : Type}
    (G1_eq_dec : forall x y : G1, {x = y} + {x <> y})
    (K1_eq_dec : forall x y : K1, {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att G1 K1 Obj)
    (P' : inst_pres V Ty En Sym Fk Att G2 K2 Obj)
    (F : G1 -> term V Ty Sym Fk Att G2 K2 Obj) (g : G1) (en : En) :
  In (g, en) (inst_gens P) ->
  tf_apply G1_eq_dec K1_eq_dec (ccc_transform P P' F)
    (t_gen V Ty Sym Fk Att G1 K1 Obj g) = inl (F g).
Proof.
  intro H. simpl.
  unfold tf_gen_img, ccc_transform; simpl.
  pose proof (assoc_lookup_map_fst G1_eq_dec F _ g en H) as E.
  cbn in E |- *. destruct (Spec.base_term_type.assoc_lookup G1_eq_dec g _) eqn:E2; [|congruence]. inversion E; subst. reflexivity.
Qed.
