(* sd-natural: step sdnl-g3-eq_names.
   Proves Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_eq_names (step 6 of the
   G3L split): each side of an equation of a well-formed instance names only
   the generators and labelled nulls of that instance.
   Route: induction on terms (Proofs.base_term.term_induction_proof), with
   inversion of the has_sort derivation (through ic_has_sort). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_instance Spec.base_instance_check Spec.base_transform_id_comp.
From CqlCoq Require Import Proofs.base_term.
From CqlCoq Require Proofs.sd_nat_lits_g3_iface.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

(* A key of a list with a pair maps_to a value is a key that has_key. *)
Lemma sdnl_eqn_maps_has_key {K X : Type} (l : list (K * X)) (k : K) (v : X) :
  maps_to l k v -> has_key l k.
Proof.
  intros (l1 & l2 & Heq & _). exists v. rewrite Heq.
  apply in_or_app. right. left. reflexivity.
Qed.

(* Lift a pointwise property along Forall2 of a relation to a Forall. *)
Lemma sdnl_eqn_forall2_aux {X Y : Type} (P Q : X -> Prop) (R : X -> Y -> Prop) :
  (forall u d, R u d -> P u -> Q u) ->
  forall l m, Forall2 R l m -> Forall P l -> Forall Q l.
Proof.
  intros Hpq l m HR. induction HR as [|u d l' m' Hu HR IH]; intros HP.
  - constructor.
  - inversion HP as [|? ? HPu HPl]; subst.
    constructor.
    + exact (Hpq u d Hu HPu).
    + exact (IH HPl).
Qed.

Lemma sdnl_eqn_fold_and (ps : list Prop) :
  Forall (fun p => p) ps -> fold_right and True ps.
Proof.
  induction 1 as [|p ps Hp Hps IH]; simpl.
  - exact Logic.I.
  - split; [exact Hp | exact IH].
Qed.

Section NamesOfSort.

  Variables V Ty En Sym Fk Att Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  (* Every ground sort derivation over I names only I's generators and
     labelled nulls. *)
  Lemma sdnl_eqn_sort_names
        (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) :
    forall (t : inst_term V Ty Sym Fk Att Gen Sk Obj),
    forall (s : Spec.base_term_type.sort Ty En),
      Spec.base_instance_check.ic_has_sort java_tys obj_test I t s ->
      Spec.base_transform_id_comp.tm_names_in (inst_gens I) (inst_sks I) t.
  Proof.
    intros t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, Spec.base_instance_check.ic_has_sort java_tys obj_test I t s ->
         Spec.base_transform_id_comp.tm_names_in (inst_gens I) (inst_sks I) t)
      _ _ _ _ _ _ _ t).
    - (* variable: the two contexts are empty *)
      intros x s H.
      unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls in H.
      inversion H; subst;
        match goal with
        | Hm : maps_to _ _ _ |- _ =>
            destruct Hm as (l1 & l2 & Heq & _); destruct l1; simpl in Heq; discriminate
        end.
    - (* typeside symbol *)
      intros f args HF s H.
      unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls in H.
      inversion H; subst.
      unfold Spec.base_transform_id_comp.tm_names_in. simpl.
      apply sdnl_eqn_fold_and.
      apply Forall_map.
      match goal with
      | Hr : Forall2 _ args dom |- _ =>
          exact (sdnl_eqn_forall2_aux
               (fun u => forall s, Spec.base_instance_check.ic_has_sort java_tys obj_test I u s ->
                  Spec.base_transform_id_comp.tm_names_in (inst_gens I) (inst_sks I) u)
               (fun u => Spec.base_transform_id_comp.tm_names_in (inst_gens I) (inst_sks I) u)
               (fun u d => Spec.base_instance_check.ic_has_sort java_tys obj_test I u
                             (Spec.base_term_type.s_ty d))
               (fun u d H1 H2 => H2 _ H1)
               args dom Hr HF)
      end.
    - (* attribute *)
      intros a arg IH s H.
      unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls in H.
      inversion H; subst.
      unfold Spec.base_transform_id_comp.tm_names_in. simpl.
      refine (IH _ _); unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls; eassumption.
    - (* foreign key *)
      intros k arg IH s H.
      unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls in H.
      inversion H; subst.
      unfold Spec.base_transform_id_comp.tm_names_in. simpl.
      refine (IH _ _); unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls; eassumption.
    - (* generator *)
      intros g s H.
      unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls in H.
      inversion H; subst.
      unfold Spec.base_transform_id_comp.tm_names_in. simpl.
      eapply sdnl_eqn_maps_has_key; eassumption.
    - (* labelled null *)
      intros k s H.
      unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls in H.
      inversion H; subst.
      unfold Spec.base_transform_id_comp.tm_names_in. simpl.
      eapply sdnl_eqn_maps_has_key; eassumption.
    - (* external value *)
      intros o ty s H.
      unfold Spec.base_transform_id_comp.tm_names_in. simpl. exact Logic.I.
  Qed.

End NamesOfSort.

Lemma sdnl_g3_step_eq_names_proof : Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_eq_names.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test I q Hwf Hin.
  unfold Spec.base_instance_check.inst_wf in Hwf.
  destruct Hwf as (_ & _ & _ & _ & Heqs).
  destruct (Heqs q Hin) as (s & Hl & Hr).
  split.
  - exact (sdnl_eqn_sort_names V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test I _ s Hl).
  - exact (sdnl_eqn_sort_names V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test I _ s Hr).
Qed.

Print Assumptions sdnl_g3_step_eq_names_proof.
