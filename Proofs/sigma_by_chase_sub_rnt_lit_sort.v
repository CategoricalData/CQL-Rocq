(* Piece rnt_lit_sort of Proofs/sigma_by_chase_rnt_iface.v (row
   sigma-by-chase): a literal o: ty declared by
   the equation o = o of Q has the sort ty in Q's theory. The equation
   puts the entry (h_obj o ty, ([], inl ty)) in the symbol table, and
   every entry with that head is that one. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_instance Spec.base_collage
  Proofs.sigma_by_chase_rnt_iface.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_decide_free Proofs.dlt_h_ax_ent_core.
Set Warnings "-register-all,-notation-for-abbreviation".

Theorem rnt_lit_sort_proof : rnt_lit_sort.
Proof.
  unfold rnt_lit_sort.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q o ty c Hin.
  set (Cl := inst_collage Q).
  assert (Hent : In (h_obj Ty Sym Fk Att Gen Sk Obj o ty, ([], @inl Ty En ty))
                   (kb_syms_of Cl)).
  { unfold kb_syms_of, kb_obj_entries. apply in_or_app. left. apply in_map_iff.
    exists (o, ty). split; [reflexivity|]. apply in_flat_map.
    exists (inst_eq_to_col (Build_inst_eq (t_obj V Ty Sym Fk Att Gen Sk Obj o ty)
                                          (t_obj V Ty Sym Fk Att Gen Sk Obj o ty))).
    split.
    - unfold Cl, inst_collage. cbn [col_eqs]. apply in_or_app. right.
      apply in_map. exact Hin.
    - cbn. left. reflexivity. }
  assert (Hall : forall e, In (h_obj Ty Sym Fk Att Gen Sk Obj o ty, e) (kb_syms_of Cl) ->
                   e = ([], inl ty)).
  { intros e He.
    unfold kb_syms_of, kb_obj_entries, kb_sym_entries, kb_fk_entries,
      kb_att_entries, kb_gen_entries, kb_sk_entries in He.
    rewrite !in_app_iff, !in_map_iff in He.
    destruct He as [(p & Hp & _)|[(p & Hp & _)|[(p & Hp & _)|[(p & Hp & _)|[(p & Hp & _)|(p & Hp & _)]]]]];
      try discriminate Hp.
    destruct p as [o' ty']. cbn in Hp. injection Hp. intros; subst. reflexivity. }
  assert (Hlk : forall l,
    In (h_obj Ty Sym Fk Att Gen Sk Obj o ty, ([], @inl Ty En ty)) l ->
    (forall e, In (h_obj Ty Sym Fk Att Gen Sk Obj o ty, e) l -> e = ([], inl ty)) ->
    Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (h_obj Ty Sym Fk Att Gen Sk Obj o ty) l = Some ([], inl ty)).
  { induction l as [|[h e] l IH]; intros H1 H2; [destruct H1|].
    cbn [Spec.base_decide_cong.sym_lookup].
    destruct (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec
                Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                (h_obj Ty Sym Fk Att Gen Sk Obj o ty) h) eqn:E.
    - apply (Proofs.dlt_h_ax_ent_core.head_eqb_true _ _ _ _ _ _ _ _ _) in E.
      subst h. f_equal. apply H2. left. reflexivity.
    - destruct H1 as [H1|H1].
      + injection H1 as Hh _. subst h. exfalso. revert E. cbn.
        destruct (Ty_eq_dec ty ty) as [_|n]; [|contradiction].
        destruct (Obj_eq_dec o o) as [_|n]; [intros E; discriminate E|contradiction].
      + apply IH; [exact H1|]. intros e' He'. apply H2. right. exact He'. }
  unfold Spec.base_decide_sound.sort_of. cbn [Spec.base_decide_cong.kb_sort].
  change (Spec.base_decide_free.kb_syms (Spec.base_saturate_correct.col_theory Cl))
    with (kb_syms_of Cl).
  rewrite (Hlk _ Hent Hall). reflexivity.
Qed.

Print Assumptions rnt_lit_sort_proof.
