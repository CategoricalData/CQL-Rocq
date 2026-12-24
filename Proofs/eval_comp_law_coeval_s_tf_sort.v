(* Piece eval-comp-law: proof of ecl_cv_tf_sort.
   Route: an entity-sorted term of P (sort in the symbol table of P's
   collage) is a generator or a chain of foreign keys over one; the
   foreign key entries come from the common schema, a generator's image
   is F g, which is entity-sorted in P' by the premise. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_instance
  Spec.base_collage Spec.base_saturate.
From CqlCoq Require Spec.base_decide_cong Spec.base_transform
  Spec.base_term_type Spec.base_saturate_correct Spec.eval_coeval_chain.
From CqlCoq Require Import Proofs.base_inst_model_sound_lookup.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

Lemma cv_tf_sort_key_lookup_in {K X : Type}
    (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  key_lookup K_eq_dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (K_eq_dec k k') as [<-|N]; intro H.
  - injection H as <-. left. reflexivity.
  - right. exact (IH H).
Qed.

Lemma cv_tf_sort_assoc {K X Y : Type}
    (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (f : K -> Y) (k : K) (l : list (K * X)) (v : X) :
  In (k, v) l ->
  Spec.base_term_type.assoc_lookup K_eq_dec k
    (map (fun p => (fst p, f (fst p))) l) = Some (f k).
Proof.
  induction l as [|[k' v'] l IH]; cbn; [intro H; destruct H|].
  destruct (K_eq_dec k k') as [<-|N]; intro H.
  - reflexivity.
  - destruct H as [H|H]; [injection H as <- _; congruence|]. exact (IH H).
Qed.

Lemma cv_tf_sort_main
    {V Ty En Sym Fk Att G1 K1 G2 K2 Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (G1_eq_dec  : forall x y : G1,  {x = y} + {x <> y})
    (K1_eq_dec  : forall x y : K1,  {x = y} + {x <> y})
    (G2_eq_dec  : forall x y : G2,  {x = y} + {x <> y})
    (K2_eq_dec  : forall x y : K2,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att G1 K1 Obj)
    (P' : inst_pres V Ty En Sym Fk Att G2 K2 Obj)
    (F : G1 -> term V Ty Sym Fk Att G2 K2 Obj)
    (Hsch : inst_sch P = inst_sch P')
    (HF : forall (g : G1) (en : En), In (g, en) (inst_gens P) ->
       Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec
         P' en (F g)) :
  forall (t : term V Ty Sym Fk Att G1 K1 Obj) (en : En),
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec
      (kb_syms_of (inst_collage P)) [] t = Some (inr en) ->
    exists u : term V Ty Sym Fk Att G2 K2 Obj,
      Spec.base_transform.tf_apply G1_eq_dec K1_eq_dec
        (Spec.eval_coeval_chain.ccc_transform P P' F) t = inl u /\
      Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec
        (kb_syms_of (inst_collage P')) [] u = Some (inr en).
Proof.
  intros t. induction t as [x|f args|a v IH|k v IH|g|s|o ty]; intros en H.
  - cbn in H. discriminate.
  - apply (ks_sym_iff V Ty En Sym Fk Att G1 K1 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec
      En_eq_dec) in H.
    destruct H as [ss [H _]].
    rewrite (sym_lk V Ty En Sym Fk Att G1 K1 Obj Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec) in H.
    destruct (key_lookup Sym_eq_dec f _); cbn in H; [|discriminate].
    injection H as _ H. discriminate.
  - destruct (ks_att_inv V Ty En Sym Fk Att G1 K1 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec
      En_eq_dec _ _ a v _ H) as [s0 [H1 H2]].
    rewrite (att_lk V Ty En Sym Fk Att G1 K1 Obj Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec) in H1.
    destruct (key_lookup Att_eq_dec a _) as [[e1 e2]|]; cbn in H1;
      [|discriminate].
    injection H1 as _ H1. discriminate.
  - destruct (ks_fk_inv V Ty En Sym Fk Att G1 K1 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec
      En_eq_dec _ _ k v _ H) as [s0 [H1 H2]].
    rewrite (fk_lk V Ty En Sym Fk Att G1 K1 Obj Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec) in H1.
    destruct (key_lookup Fk_eq_dec k _) as [[e1 e2]|] eqn:EK;
      cbn in H1; [|discriminate].
    injection H1 as Hs0 He2. subst s0.
    assert (He : e2 = en) by congruence. subst e2.
    destruct (IH e1 H2) as [u [Hu Hu2]].
    exists (t_fk k u). split.
    + cbn [Spec.base_transform.tf_apply]. rewrite Hu. reflexivity.
    + apply (ks_fk_intro V Ty En Sym Fk Att G2 K2 Obj V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec
        En_eq_dec _ _ k u (inr e1) (inr en)); [|exact Hu2].
      rewrite (fk_lk V Ty En Sym Fk Att G2 K2 Obj Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec).
      assert (Hfk : col_fks (inst_collage P') = col_fks (inst_collage P))
        by (unfold inst_collage; cbn; rewrite Hsch; reflexivity).
      rewrite Hfk, EK. reflexivity.
  - apply (ks_gen_iff V Ty En Sym Fk Att G1 K1 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec
      En_eq_dec) in H.
    rewrite (gen_lk V Ty En Sym Fk Att G1 K1 Obj Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec) in H.
    destruct (key_lookup G1_eq_dec g _) as [e|] eqn:EK; cbn in H;
      [|discriminate].
    injection H as He. assert (e = en) by congruence. subst e.
    cbn in EK.
    pose proof (cv_tf_sort_key_lookup_in G1_eq_dec g _ en EK) as Hin.
    exists (F g). split.
    + cbn [Spec.base_transform.tf_apply]. unfold Spec.base_transform.tf_gen_img.
      cbn. unfold inst_term.
      rewrite (cv_tf_sort_assoc G1_eq_dec F g _ en Hin). reflexivity.
    + exact (HF g en Hin).
  - apply (ks_sk_iff V Ty En Sym Fk Att G1 K1 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec
      En_eq_dec) in H.
    rewrite (sk_lk V Ty En Sym Fk Att G1 K1 Obj Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec) in H.
    destruct (key_lookup K1_eq_dec s _); cbn in H; [|discriminate].
    injection H as H. discriminate.

  - apply (ks_obj_iff V Ty En Sym Fk Att G1 K1 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec
      En_eq_dec) in H.
    destruct (obj_lk_some V Ty En Sym Fk Att G1 K1 Obj Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec _ o ty _ H)
      as [E _].
    discriminate E.
Qed.

Theorem ecl_cv_tf_sort_proof : ecl_cv_tf_sort.
Proof.
  unfold ecl_cv_tf_sort.
  intros V Ty En Sym Fk Att G1 K1 G2 K2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec
    En_eq_dec P P' F Hsch _ HF en t Ht.
  exact (cv_tf_sort_main V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec P P' F Hsch
    HF t en Ht).
Qed.

Print Assumptions ecl_cv_tf_sort_proof.
