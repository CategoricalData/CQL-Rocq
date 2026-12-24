(* Step bwd_apply_id of piece eval-simp-raw-iso (interface:
   Proofs/eval_simp_raw_iso_steps.v). esr_bwd P2 P1 is the identity on
   terms whose names are declared in P2. *)
From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.eval_simp_raw_iso Proofs.eval_simp_raw_iso_steps.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_transform
  Proofs.base_term.
Set Warnings "-register-all".

Lemma ebai_lookup {K X Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (f : K -> X) (l : list (K * Y)) k :
  existsb (fun p : K * Y => if dec k (fst p) then true else false) l = true ->
  Spec.base_term_type.assoc_lookup dec k
    (map (fun p : K * Y => (fst p, f (fst p))) l) = Some (f k).
Proof.
  induction l as [|[k' y] l IH]; cbn [existsb map fst Spec.base_term_type.assoc_lookup].
  - discriminate.
  - destruct (dec k k') as [->|Hne]; [reflexivity|]. exact IH.
Qed.

Lemma step_bwd_apply_id_proof : step_bwd_apply_id.
Proof.
  intros V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P2 P1 t.
  revert t.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros x _. reflexivity.
  - intros f args IH H. cbn [esr_names_ok] in H. cbn [Spec.base_transform.tf_apply].
    enough (E : forall xs, Forall (fun t => esr_names_ok V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P2 t = true ->
        Spec.base_transform.tf_apply
          (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
             Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec)
          (esr_bwd P2 P1) t = inl t) xs ->
      (fix go (ts : list _) : bool :=
          match ts with
          | [] => true
          | u :: us => esr_names_ok V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P2 u && go us
          end) xs = true ->
      (fix go (xs : list _) :=
          match xs with
          | [] => inl []
          | x :: xs' =>
              match Spec.base_transform.tf_apply
                (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                   Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec)
                (esr_bwd P2 P1) x with
              | inr e => inr e
              | inl y => match go xs' with inl ys => inl (y :: ys) | inr e => inr e end
              end
          end) xs = inl xs).
    { rewrite (E args IH H). reflexivity. }
    induction xs as [|x xs IHx]; intros HF Hg; [reflexivity|].
    inversion HF as [|? ? Hx HF']; subst.
    apply andb_prop in Hg as [Hg1 Hg2].
    rewrite (Hx Hg1), (IHx HF' Hg2). reflexivity.
  - intros a arg IH H. cbn [esr_names_ok] in H. cbn [Spec.base_transform.tf_apply].
    rewrite (IH H). reflexivity.
  - intros k arg IH H. cbn [esr_names_ok] in H. cbn [Spec.base_transform.tf_apply].
    rewrite (IH H). reflexivity.
  - intros g H. cbn [esr_names_ok] in H. unfold esr_has_gen in H.
    cbn [Spec.base_transform.tf_apply]. unfold Spec.base_transform.tf_gen_img.
    cbn [esr_bwd Spec.base_transform.tf_gens].
    rewrite (ebai_lookup _ (fun r => Spec.base_term.t_gen _ _ _ _ _ _ _ _ r) _ g H).
    reflexivity.
  - intros y H. cbn [esr_names_ok] in H. unfold esr_has_sk in H.
    cbn [Spec.base_transform.tf_apply]. unfold Spec.base_transform.tf_sk_img.
    cbn [esr_bwd Spec.base_transform.tf_sks].
    rewrite (ebai_lookup _ (fun y => Spec.base_term.t_sk _ _ _ _ _ _ _ _ y) _ y H).
    reflexivity.
  - intros o ty _. reflexivity.
Qed.
