(* Piece pi-universal-nodup, step s13: pun_step_nat_on.
   Pieces proved here, all with Qed, closed under the global context:
     - pun_forall2_on: a list of terms each with a sort satisfies a
       predicate, given the sort-indexed form for each term.
     - pun_sym_on: a symbol applied to such terms satisfies it.
     - pun_has_sort_on: a ground term with a sort over a term_decls D
       uses only generators and labelled nulls declared in D.
     - pun_ic_eq_on: an equation that is ic_eq_wf over I (inst_wf's
       fifth conjunct) has both sides on I's generators and nulls.
     - pun_step_nat_on_proof: pun_step_nat_on, from pu_setting_K's
       inst_wf KP. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_instance Spec.base_instance_check Spec.pi_universal
  Proofs.pi_universal Proofs.pi_universal_nodup_iface.

Lemma pun_forall2_on {A B C : Type} (f : B -> C) (R : A -> C -> Prop)
    (Q : A -> Prop) (l : list A) (dom : list B) :
  Forall (fun u => forall c, R u c -> Q u) l ->
  Forall2 (fun u d => R u (f d)) l dom ->
  Forall Q l.
Proof.
  intros HA HF. revert HA.
  induction HF as [|u d l' dl Hu HF' IHl]; intro HA.
  - constructor.
  - inversion HA as [|x l'' Hx HA']; subst.
    constructor.
    + exact (Hx (f d) Hu).
    + exact (IHl HA').
Qed.

Lemma pun_sym_on {V Ty Sym Fk Att Gen Sk Obj : Type}
    (PG : Gen -> Prop) (PS : Sk -> Prop) (f : Sym)
    (args : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)) :
  Forall (Proofs.pi_universal.pu_tm_on PG PS) args ->
  Proofs.pi_universal.pu_tm_on PG PS (Spec.base_term.t_sym f args).
Proof.
  intro H. cbn [Proofs.pi_universal.pu_tm_on].
  induction H as [|u l Hu Hl IHl].
  - exact I.
  - cbn. split; [exact Hu | exact IHl].
Qed.

(* Every ground term with a sort over D uses only D's generators and
   labelled nulls. *)
Lemma pun_has_sort_on {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (D : Spec.base_term_type.term_decls Ty En Sym Fk Att Gen Sk Cls) :
  forall (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) (s : Spec.base_term_type.sort Ty En),
    Spec.base_term_type.has_sort obj_test D [] [] t s ->
    Proofs.pi_universal.pu_tm_on
      (fun g => exists en, Spec.base_term_type.maps_to (Spec.base_term_type.td_gens D) g en)
      (fun k => exists ty, Spec.base_term_type.maps_to (Spec.base_term_type.td_sks D) k ty) t.
Proof.
  intro t.
  induction t as [x|f args IH|a u IH|k u IH|g|sk|ob ty] using Proofs.pi_universal.pu_term_ind;
    intros sr Hsort.
  - cbn [Proofs.pi_universal.pu_tm_on]. exact I.
  - inversion Hsort; subst.
    apply pun_sym_on.
    exact (pun_forall2_on (fun d => Spec.base_term_type.s_ty d)
             (Spec.base_term_type.has_sort obj_test D [] []) _ _ _ IH H2).
  - inversion Hsort; subst.
    cbn [Proofs.pi_universal.pu_tm_on].
    eapply IH; eassumption.
  - inversion Hsort; subst.
    cbn [Proofs.pi_universal.pu_tm_on].
    eapply IH; eassumption.
  - inversion Hsort; subst.
    cbn [Proofs.pi_universal.pu_tm_on].
    eexists; eassumption.
  - inversion Hsort; subst.
    cbn [Proofs.pi_universal.pu_tm_on].
    eexists; eassumption.
  - cbn [Proofs.pi_universal.pu_tm_on]. exact I.
Qed.

(* An equation well formed over I has both sides on I's generators
   and labelled nulls. *)
Lemma pun_ic_eq_on {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) (e : Spec.base_instance.inst_eq V Ty Sym Fk Att Gen Sk Obj) :
  Spec.base_instance_check.ic_eq_wf java_tys obj_test I e ->
  Proofs.pi_universal.pu_tm_on
    (fun g => exists en, Spec.base_term_type.maps_to (Spec.base_instance.inst_gens I) g en)
    (fun s => exists ty, Spec.base_term_type.maps_to (Spec.base_instance.inst_sks I) s ty) (Spec.base_instance.ieq_lhs e)
  /\ Proofs.pi_universal.pu_tm_on
    (fun g => exists en, Spec.base_term_type.maps_to (Spec.base_instance.inst_gens I) g en)
    (fun s => exists ty, Spec.base_term_type.maps_to (Spec.base_instance.inst_sks I) s ty) (Spec.base_instance.ieq_rhs e).
Proof.
  intros (s & Hl & Hr).
  unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls in Hl, Hr.
  split.
  - exact (pun_has_sort_on obj_test _ _ _ Hl).
  - exact (pun_has_sort_on obj_test _ _ _ Hr).
Qed.

Lemma pun_step_nat_on_proof : Proofs.pi_universal_nodup_iface.pun_step_nat_on.
Proof.
  unfold Proofs.pi_universal_nodup_iface.pun_step_nat_on.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
    fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ dK fuelK KP KT KA DK
    HK e He.
  unfold Spec.pi_universal.pu_setting_K in HK.
  destruct HK as [_ [Hwf _]].
  destruct Hwf as [_ [_ [_ [_ Heq]]]].
  exact (pun_ic_eq_on java_tys obj_test KP e (Heq e He)).
Qed.

Print Assumptions pun_step_nat_on_proof.
