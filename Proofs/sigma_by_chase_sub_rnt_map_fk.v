(* Piece rnt_map_fk of Proofs/sigma_by_chase_rnt_iface.v (row
   sigma-by-chase): from map_check ok (map_wf), a source
   fk in dedup_keys has its image typed in T.  dedup_keys keeps the
   first entry, as maps_to reads. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_mapping Spec.rel_sigma_eds Proofs.sigma_by_chase_rnt_iface.
From CqlCoq Require Spec.base_mapping_check Proofs.base_mapping_check
  Proofs.base_term_type.
Set Warnings "-register-all,-notation-for-abbreviation".

Lemma rmf_dedup_maps_to {K X : Type}
    (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v w :
  maps_to l k w -> In (k, v) (dedup_keys K_eq_dec l) -> v = w.
Proof.
  unfold dedup_keys.
  induction l as [|[k1 v1] l IH]; intros Hm Hin.
  - destruct Hm as (l1 & l2 & H & _). destruct l1; discriminate.
  - cbn [dedup_by] in Hin.
    destruct Hm as (l1 & l2 & H & Hn).
    destruct l1 as [|p l1].
    + cbn in H. inversion H; subst; clear H.
      destruct Hin as [Hh|Hf].
      * inversion Hh; subst; reflexivity.
      * apply filter_In in Hf. destruct Hf as (_ & Hf). cbn in Hf.
        destruct (K_eq_dec k k) as [_|n]; [discriminate|contradiction].
    + cbn in H.
      pose proof (f_equal (@tl _) H) as Ht. cbn in Ht.
      pose proof (f_equal (@hd_error _) H) as Hh0. cbn in Hh0.
      assert (Hp : (k1, v1) = p) by (injection Hh0 as E; exact E). subst p.
      clear Hh0 H. rename Ht into H.
      assert (Hne : k1 <> k).
      { intro e. subst k1. apply (Hn v1). left. reflexivity. }
      destruct Hin as [Hh|Hf].
      * inversion Hh; subst; contradiction.
      * apply filter_In in Hf. destruct Hf as (Hf & _).
        apply (IH (ex_intro _ l1 (ex_intro _ l2 (conj H
          (fun u Hu => Hn u (or_intror Hu)))))). exact Hf.
Qed.

Theorem rnt_map_fk_proof : Proofs.sigma_by_chase_rnt_iface.rnt_map_fk.
Proof.
  unfold rnt_map_fk.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test x
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M k s b st path Hchk Hin Himg.
  pose proof (proj1 (Proofs.base_mapping_check.map_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hchk) as Hwf.
  destruct Hwf as (_ & _ & _ & Hens & Hfk & _).
  assert (Hmap : In (k, (st, path)) (map_fks M)).
  { unfold map_fk_img in Himg. clear -Himg.
    induction (map_fks M) as [|[k' v'] l IH]; cbn in Himg; [discriminate|].
    destruct (Fk1_eq_dec k k') as [->|n].
    - injection Himg as ->. left. reflexivity.
    - right. exact (IH Himg). }
  destruct (Hfk _ _ _ Hmap) as (s1 & t1 & t2 & Hm1 & Hm2 & Hm3 & Hsort).
  pose proof (rmf_dedup_maps_to Fk1_eq_dec _ _ _ _ Hm1 Hin) as E.
  injection E as <- <-.
  split; [exact (Proofs.base_term_type.maps_to_lookup En1_eq_dec _ _ _ Hm2)|].
  split; [exact (proj2 (Hens _ _ (Proofs.base_term_type.maps_to_in _ _ _ Hm2)))|].
  exists t2. split; [exact (Proofs.base_term_type.maps_to_lookup En1_eq_dec _ _ _ Hm3)|].
  split; [exact (proj2 (Hens _ _ (Proofs.base_term_type.maps_to_in _ _ _ Hm3)))|].
  exact Hsort.
Qed.

Print Assumptions rnt_map_fk_proof.
