(* Piece eval-comp-law: proof of the generic step ecl_cv_map_valid
   (Proofs/eval_comp_law_coeval_iface.v). The step is stated there and
   not changed here. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require Spec.base_term_type Spec.base_transform
  Spec.base_transform_check Spec.base_instance Spec.base_saturate_correct
  Spec.eval_coeval_chain Spec.prov_eq_transform_cong.

(* A maps_to fact gives membership in the list. *)
Lemma cv_map_valid_maps_in :
  forall (K X : Type) (l : list (K * X)) (k : K) (v : X),
    Spec.base_term_type.maps_to l k v -> In (k, v) l.
Proof.
  intros K X l k v [l1 [l2 [Hl _]]].
  rewrite Hl. apply in_or_app. right. left. reflexivity.
Qed.

(* Looking up a key in the image list of a map gives the image of the key,
   provided the key occurs in the list (every entry for g has value F g). *)
Lemma cv_map_valid_assoc :
  forall (G En X : Type) (G_eq_dec : forall x y : G, {x = y} + {x <> y})
         (F : G -> X) (l : list (G * En)) (g : G) (en : En),
    In (g, en) l ->
    Spec.base_term_type.assoc_lookup G_eq_dec g
      (map (fun p => (fst p, F (fst p))) l) = Some (F g).
Proof.
  intros G En X G_eq_dec F l.
  induction l as [| p rest IH]; intros g en Hin.
  - destruct Hin.
  - cbn [map Spec.base_term_type.assoc_lookup].
    destruct (G_eq_dec g (fst p)) as [e | ne].
    + rewrite e. reflexivity.
    + destruct Hin as [Heq | Hin].
      * subst p. exfalso. apply ne. reflexivity.
      * exact (IH g en Hin).
Qed.

Theorem ecl_cv_map_valid_proof : ecl_cv_map_valid.
Proof.
  unfold ecl_cv_map_valid.
  intros V Ty En Sym Fk Att G1 K1 G2 K2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec
    En_eq_dec P P' F Hsks Hmap.
  destruct Hmap as [Hgen Heq].
  unfold Spec.prov_eq_transform_cong.ptc_valid.
  split.
  - (* generators *)
    intros g en Hm.
    assert (HIn : In (g, en) (Spec.base_instance.inst_gens P)).
    { apply cv_map_valid_maps_in. exact Hm. }
    exists (F g). split.
    + unfold Spec.base_transform.tf_gen_img, Spec.eval_coeval_chain.ccc_transform.
      cbn [Spec.base_transform.tf_gens].
      exact (cv_map_valid_assoc _ _ _ G1_eq_dec F _ g en HIn).
    + exact (Hgen g en HIn).
  - split.
    + (* labelled nulls: P has none *)
      intros s ty Hm.
      unfold Spec.eval_coeval_chain.ccc_transform in Hm.
      cbn [Spec.base_transform.tf_src] in Hm.
      rewrite Hsks in Hm.
      destruct Hm as [l1 [l2 [Hl _]]].
      destruct l1; cbn in Hl; discriminate Hl.
    + (* equations *)
      unfold Spec.base_transform_check.tf_respects_eqs.
      intros e He.
      unfold Spec.eval_coeval_chain.ccc_transform in He.
      cbn [Spec.base_transform.tf_src] in He.
      destruct (Heq e He) as (l & r & Hl & Hr & Hp).
      exists l, r. split.
      * unfold Spec.base_transform_check.tfc_images,
          Spec.base_transform_check.tfc_trans.
        exact (conj Hl Hr).
      * exact Hp.
Qed.

Print Assumptions ecl_cv_map_valid_proof.
