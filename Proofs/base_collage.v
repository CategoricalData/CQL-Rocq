(* Proofs for piece base-collage. Statements: Spec/base_collage.v.
   For each proposition <thm> of the spec, a term <thm>_proof: <thm>. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide_free Spec.base_collage.

Definition col_to_kb_tys_iff_proof : col_to_kb_tys_iff.
Proof.
  unfold col_to_kb_tys_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj C s.
  unfold col_to_kb, kb_tys_of; simpl.
  rewrite in_app_iff, !in_map_iff.
  split.
  - intros [[x [<- Hx]] | [x [<- Hx]]].
    + left. exists x. split; [reflexivity | exact Hx].
    + right. exists x. split; [reflexivity | exact Hx].
  - intros [[x [-> Hx]] | [x [-> Hx]]].
    + left. exists x. split; [reflexivity | exact Hx].
    + right. exists x. split; [reflexivity | exact Hx].
Qed.

Definition col_to_kb_arities_proof : col_to_kb_arities.
Proof.
  unfold col_to_kb_arities.
  intros V Ty En Sym Fk Att Gen Sk Obj C h ss r H.
  unfold col_to_kb, kb_syms_of in H; simpl in H.
  unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
         kb_gen_entries, kb_sk_entries in H.
  repeat rewrite in_app_iff in H.
  destruct H as [H | [H | [H | [H | [H | H]]]]];
    apply in_map_iff in H; destruct H as [p [Heq _]].
  - destruct p as [o ty]. inversion Heq; subst. cbn. reflexivity.
  - destruct p as [f [args res]]. inversion Heq; subst. exact I.
  - destruct p as [k [e1 e2]]. inversion Heq; subst. cbn. reflexivity.
  - destruct p as [a [e1 t]]. inversion Heq; subst. cbn. reflexivity.
  - destruct p as [g e]. inversion Heq; subst. cbn. reflexivity.
  - destruct p as [s t]. inversion Heq; subst. cbn. reflexivity.
Qed.

Definition col_to_kb_objs_declared_proof : col_to_kb_objs_declared.
Proof.
  unfold col_to_kb_objs_declared.
  intros V Ty En Sym Fk Att Gen Sk Obj C e o ty He Hobj.
  unfold col_to_kb, kb_syms_of; simpl.
  apply in_app_iff. left.
  unfold kb_obj_entries.
  apply in_map_iff.
  exists (o, ty). split.
  - reflexivity.
  - apply in_flat_map. exists e. split; [exact He | exact Hobj].
Qed.
