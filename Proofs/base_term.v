(* Proofs for piece base-term. Statements: Spec/base_term.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Every proof is complete and closed under the global context. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.

(* Induction with `Forall P args` in the function-symbol case. Written as a
   term: an outer fixpoint on the term and an inner one on the list of
   arguments, so that the guard checker sees each argument as a subterm. *)
Definition term_induction_proof : term_induction :=
  fun V Ty Sym Fk Att Gen Sk Obj P Hvar Hsym Hatt Hfk Hgen Hsk Hobj =>
    fix F (t : term V Ty Sym Fk Att Gen Sk Obj) : P t :=
      match t as t0 return P t0 with
      | t_var _ _ _ _ _ _ _ _ x => Hvar x
      | t_sym _ _ _ _ _ _ _ _ f args =>
          Hsym f args
            ((fix G (l : list (term V Ty Sym Fk Att Gen Sk Obj)) : Forall P l :=
                match l as l0 return Forall P l0 with
                | [] => Forall_nil P
                | a :: l' => Forall_cons a (F a) (G l')
                end) args)
      | t_att _ _ _ _ _ _ _ _ a arg => Hatt a arg (F arg)
      | t_fk _ _ _ _ _ _ _ _ k arg => Hfk k arg (F arg)
      | t_gen _ _ _ _ _ _ _ _ g => Hgen g
      | t_sk _ _ _ _ _ _ _ _ s => Hsk s
      | t_obj _ _ _ _ _ _ _ _ o ty => Hobj o ty
      end.

Lemma term_eqb_correct_proof : term_eqb_correct.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd.
  refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
            (fun t => forall u,
               term_eqb Vd Tyd Symd Fkd Attd Gend Skd Objd t u = true <-> t = u)
            _ _ _ _ _ _ _).
  - (* variable *)
    intros x u; destruct u; simpl; try (split; discriminate).
    destruct (Vd x x0); split; congruence.
  - (* function symbol *)
    intros f args HF u; destruct u as [|g us| | | | |]; simpl;
      try (split; discriminate).
    destruct (Symd f g) as [e|n]; [subst g | split; congruence].
    revert us.
    induction HF as [|a l Ha HF IH]; intros [|b us']; simpl;
      try (split; congruence).
    pose proof (Ha b) as Hab.
    destruct (term_eqb Vd Tyd Symd Fkd Attd Gend Skd Objd a b).
    + assert (a = b) as Eab by (apply Hab; reflexivity).
      subst b.
      destruct (IH us') as [I1 I2].
      split; intro H.
      * pose proof (I1 H) as H'. congruence.
      * apply I2. congruence.
    + split; intro H; [discriminate H|].
      assert (a = b) as Eab by congruence.
      destruct Hab as [_ H2]. specialize (H2 Eab). discriminate H2.
  - (* attribute *)
    intros a arg IH u; destruct u; simpl; try (split; discriminate).
    destruct (Attd a a0) as [e|n]; [subst a0 | split; congruence].
    destruct (IH u) as [I1 I2].
    split; intro H.
    + rewrite (I1 H). reflexivity.
    + apply I2. congruence.
  - (* foreign key *)
    intros k arg IH u; destruct u; simpl; try (split; discriminate).
    destruct (Fkd k k0) as [e|n]; [subst k0 | split; congruence].
    destruct (IH u) as [I1 I2].
    split; intro H.
    + rewrite (I1 H). reflexivity.
    + apply I2. congruence.
  - (* generator *)
    intros g u; destruct u; simpl; try (split; discriminate).
    destruct (Gend g g0); split; congruence.
  - (* labelled null *)
    intros s u; destruct u; simpl; try (split; discriminate).
    destruct (Skd s s0); split; congruence.
  - (* external value *)
    intros o ty u; destruct u; simpl; try (split; discriminate).
    destruct (Tyd ty ty0); destruct (Objd o o0); split; congruence.
Qed.

Lemma term_of_head_args_proof : term_of_head_args.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj t h H.
  destruct t; simpl in H; try discriminate H;
    injection H as H; subst h; reflexivity.
Qed.

Lemma term_head_none_iff_var_proof : term_head_none_iff_var.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj t.
  destruct t; simpl; split; intro H; try reflexivity; discriminate H.
Qed.

Lemma term_size_args_proof : term_size_args.
Proof.
  intros V Ty Sym Fk Att Gen Sk Obj t.
  destruct t; simpl; try reflexivity; rewrite <- plus_n_O; reflexivity.
Qed.
