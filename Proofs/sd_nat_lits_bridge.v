(* sd-natural (lits): bridges from the first form's
   literal-free judgments to the lits judgments of Spec/sd_natural_lits.v.
   Every lemma is closed; nothing is assumed.
   - sdnl_eq_with_of_plain: pres_provable P u v -> pu_eq_with... P [] u v
   - sdnl_sort_with_of_plain: a sort in P's collage is a pu_sort_with sort
   - sdnl_tf_valid_lits_of_plain: sdn_tf_valid h -> sdn_tf_valid_lits h
   - sdnl_prov_same_lits_of_plain: tf_prov_same T T' -> tf_prov_same_lits T T'
   All four come from Proofs.declare_monotone (declaring more literals keeps
   every sort and every provable equation). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.sd_natural_lits.
From CqlCoq Require Spec.sd_natural Spec.pi_universal Spec.declare_monotone
  Proofs.declare_monotone.

Set Warnings "-register-all".

Section Bridges.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj Cls : Type}.
  Context (java_tys : list (Ty * Cls))
          (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
          (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
          (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
          (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
          (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
          (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
          (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
          (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
          (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
          (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
          (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
          (En_eq_dec  : forall x y : En,  {x = y} + {x <> y}).

  Lemma sdnl_eq_with_of_plain
      (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) :
    Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P u v ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P [] u v.
  Proof.
    intros H.
    pose proof Proofs.declare_monotone.declare_monotone_th_with_provable_proof
      as TH.
    unfold Spec.declare_monotone.declare_monotone_th_with_provable in TH.
    exact (TH _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P [] [] [] [u; v] [] u v (incl_nil_l _) H).
  Qed.

  Lemma sdnl_sort_with_of_plain
      (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) (s : (Ty + En)%type) :
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage P)) [] u = Some s ->
    Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P [] u = Some s.
  Proof.
    intros H.
    pose proof Proofs.declare_monotone.declare_monotone_th_with_sort_proof
      as TH.
    unfold Spec.declare_monotone.declare_monotone_th_with_sort in TH.
    exact (TH _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P [] [] [] [u] [] u s (incl_nil_l _) H).
  Qed.

  Lemma sdnl_tf_valid_lits_of_plain
      (h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj) :
    Spec.sd_natural.sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec h ->
    sdn_tf_valid_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En_eq_dec h.
  Proof.
    intros [Ht [Hn [Hg [Hs He]]]].
    refine (conj Ht (conj Hn (conj _ (conj _ _)))).
    - intros g en v Hm Hv. apply sdnl_sort_with_of_plain. exact (Hg g en v Hm Hv).
    - intros s ty v Hm Hv. apply sdnl_sort_with_of_plain. exact (Hs s ty v Hm Hv).
    - intros e Hin. destruct (He e Hin) as [l [r [Hi Hp]]].
      exists l, r. split; [exact Hi|]. apply sdnl_eq_with_of_plain. exact Hp.
  Qed.

  Lemma sdnl_prov_same_lits_of_plain
      (T T' : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj) :
    Spec.sd_natural.tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec T T' ->
    tf_prov_same_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En_eq_dec T T'.
  Proof.
    intros [Es [Ed [Hg Hs]]].
    refine (conj Es (conj Ed (conj _ _))).
    - intros g Hk. destruct (Hg g Hk) as [v [v' [A [B C]]]].
      exists v, v'. split; [exact A|]. split; [exact B|].
      apply sdnl_eq_with_of_plain. exact C.
    - intros s Hk. destruct (Hs s Hk) as [v [v' [A [B C]]]].
      exists v, v'. split; [exact A|]. split; [exact B|].
      apply sdnl_eq_with_of_plain. exact C.
  Qed.
End Bridges.

Print Assumptions sdnl_tf_valid_lits_of_plain.
Print Assumptions sdnl_prov_same_lits_of_plain.
