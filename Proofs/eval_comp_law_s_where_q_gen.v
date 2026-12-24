(* Helper for ecl_s_where_q: the generic
   reading part. Over decls D with no type sorts (empty typeside) whose
   foreign keys are I's, a well-sorted term reads (ev_trans1, all FROM
   variables done) on a row that fits the FROM clause, and its image has
   the term's sort in I's theory. Nothing here is assumed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_sig Spec.base_schema Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_instance_check
  Spec.pi_inst.
From CqlCoq Require Proofs.sort_with_check_agree Proofs.check_sort_to_sort_of
  Proofs.eval_inst_valid_parta Proofs.eval_inst_valid_rows.
From CqlCoq Require Import Proofs.eval_comp_law_iface.
Module E := Spec.eval_inst.
Set Warnings "-register-all".

Lemma ecl_s_where_q_combine_map {A B C : Type} (f : B -> C) (l : list A) :
  forall xs, combine l (map f xs) = map (fun p => (fst p, f (snd p))) (combine l xs).
Proof.
  induction l as [|a l IH]; intros [|x xs]; cbn; try reflexivity.
  rewrite IH. reflexivity.
Qed.

Lemma ecl_s_where_q_forall2_find {A B : Type} (P : A -> B -> Prop) (l : list A) :
  forall xs, Forall2 P l xs -> forall a, In a l -> exists x, In (a, x) (combine l xs) /\ P a x.
Proof.
  intros xs H. induction H as [|a x l xs Hp _ IH]; intros a' Hin; [destruct Hin|].
  destruct Hin as [<-|Hin].
  - exists x. split; [left; reflexivity|exact Hp].
  - destruct (IH a' Hin) as (y & Hy & Hpy). exists y. split; [right; exact Hy|exact Hpy].
Qed.

Section Gen.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
          (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
          (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
          (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
          (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
          (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
          (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
          (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
          (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
          (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}).
  Context (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).

  Local Abbreviation so := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
     (Spec.base_saturate_correct.col_theory (inst_collage I)) []).
  Local Abbreviation tr r done := (E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
     V_eq_dec T r done).
  Local Abbreviation osw := (@Proofs.check_sort_to_sort_of.csso_osw Ty En1).

  Lemma ecl_s_where_q_gen_trans (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
      (done : list V) (D : term_decls Ty En1 Sym Fk1 Att1 V V Cls)
      (Hnosort : forall ty, ~ In ty (Spec.base_sig.sig_sorts (td_sig D)))
      (Hfks : td_fks D = Spec.base_schema.sch_fks (inst_sch I))
      (Hg : forall g en, maps_to (td_gens D) g en ->
              exists u, tr r done (t_gen g) = E.ev_ok (Some u) /\ so u = Some (inr en)) :
    forall t s, has_sort obj_test D [] [] t s ->
      exists u, tr r done t = E.ev_ok (Some u) /\ so u = Some (osw s).
  Proof.
    pose proof (Proofs.check_sort_to_sort_of.csso_tbl_inst java_tys Ty_eq_dec
                  Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec I [])
      as (_ & _ & Hfk & _).
    intros t s H. induction H.
    - destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ H).
    - destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ H).
    - exfalso. exact (Hnosort ty H1).
    - exfalso. exact (Hnosort cod H1).
    - exfalso. exact (Hnosort ty H1).
    - destruct IHhas_sort as (u & Hu & Hs).
      exists (t_fk k u). split.
      + cbn [E.ev_trans1]. rewrite Hu. reflexivity.
      + rewrite Hfks in H.
        specialize (Hfk k en1 en2 H).
        unfold Spec.base_decide_sound.sort_of in Hs |- *.
        change (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                  Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                  (kb_syms_of (Spec.pi_inst.pi_dec_collage I [])) [] u
                = Some (inr en1)) in Hs.
        change (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                  Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                  (kb_syms_of (Spec.pi_inst.pi_dec_collage I [])) [] (t_fk k u)
                = Some (osw (s_en en2))).
        set (syms := kb_syms_of (Spec.pi_inst.pi_dec_collage I [])) in *.
        clearbody syms.
        simpl. rewrite Hfk, Hs. simpl.
        destruct (En1_eq_dec en1 en1) as [_|Hn]; [reflexivity|congruence].
    - exact (Hg g en H).
    - exfalso. exact (Hnosort ty H0).
  Qed.

  (* A FROM variable g: en reads, on a row that fits the FROM clause, to
     a term of sort en. *)
  Lemma ecl_s_where_q_gen_fits (from : list (V * (En1 + Ty))) (e : En2)
      (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) :
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I T ->
    NoDup (map fst from) -> ecl_fits En1_eq_dec T from e r ->
    forall g en, In (g, inl en) from ->
      exists u, tr r (rev (map fst from)) (t_gen g) = E.ev_ok (Some u)
        /\ so u = Some (inr en).
  Proof.
    intros (Hnd & Hen & _) Hnd' (xs & HF & ->) g en Hin.
    destruct (ecl_s_where_q_forall2_find _ _ _ HF _ Hin) as (x & Hc & en' & Esn & Hx).
    cbn in Esn. injection Esn as <-.
    destruct (Proofs.eval_inst_valid_parta.evp_sat_en_row En1_eq_dec T en x Hx)
      as [u Hrow].
    exists u. split; [|exact (Hen _ _ _ Hrow)].
    assert (Hlen : length xs = length (map fst from)).
    { rewrite length_map. symmetry. exact (Forall2_length HF). }
    pose proof (Proofs.eval_inst_valid_rows.evr_cells_lookup
                  (Ty:=Ty) (Sym:=Sym) (Fk1:=Fk1) (Att1:=Att1) (Gen:=Gen) (Sk:=Sk)
                  (Obj:=Obj) V_eq_dec (map fst from) xs g x Hnd' Hlen
                  (Proofs.eval_inst_valid_parta.evp_combine_fst from xs g (inl en) x Hc))
      as Hl.
    unfold Proofs.eval_inst_valid_rows.evr_cells in Hl.
    cbn [E.ev_trans1]. unfold E.ev_mem, E.ev_cell_row, E.ev_cell, E.ev_repr.
    rewrite (Proofs.eval_inst_valid_parta.evp_mem_in V_eq_dec g).
    2:{ apply -> in_rev. exact (in_map fst _ _ (in_combine_l _ _ _ _ Hc)). }
    cbn [E.er_cells].
    match goal with |- context [assoc_lookup V_eq_dec g ?l] =>
      replace (assoc_lookup V_eq_dec g l) with
        (Some (@inl nat (term V Ty Sym Fk1 Att1 Gen Sk Obj) x)) end.
    2:{ rewrite <- Hl. f_equal. f_equal. symmetry. apply ecl_s_where_q_combine_map. }
    cbn [E.ev_bind E.ev_of_option].
    rewrite (Proofs.eval_inst_valid_parta.evp_sat_repr T x en u Hnd Hrow).
    reflexivity.
  Qed.

  (* The corollary: every equation of eqs has both sides of one sort in
     decls D whose generators are entity FROM variables. *)
  Lemma ecl_s_where_q_gen_eqs (from : list (V * (En1 + Ty))) (e : En2)
      (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
      (eqs : list (q_eq V Ty Sym Fk1 Att1 Obj))
      (D : term_decls Ty En1 Sym Fk1 Att1 V V Cls) :
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I T ->
    NoDup (map fst from) -> ecl_fits En1_eq_dec T from e r ->
    (forall ty, ~ In ty (Spec.base_sig.sig_sorts (td_sig D))) ->
    td_fks D = Spec.base_schema.sch_fks (inst_sch I) ->
    (forall g en, maps_to (td_gens D) g en -> In (g, inl en) from) ->
    (forall eq, In eq eqs -> exists s,
        has_sort obj_test D [] [] (ieq_lhs eq) s
        /\ has_sort obj_test D [] [] (ieq_rhs eq) s) ->
    ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T
      (Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
         Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory (inst_collage I)) [])
      from eqs r.
  Proof.
    intros Hp Hnd Hf Hns Hfks Hgi Heqs w Hw.
    destruct (Heqs w Hw) as (s & Hl & Hr).
    assert (Hg : forall g en, maps_to (td_gens D) g en ->
              exists u, tr r (rev (map fst from)) (t_gen g) = E.ev_ok (Some u)
                /\ so u = Some (inr en)).
    { intros g en Hm. exact (ecl_s_where_q_gen_fits from e r Hp Hnd Hf g en (Hgi g en Hm)). }
    destruct (ecl_s_where_q_gen_trans r _ D Hns Hfks Hg _ _ Hl) as (ul & El & Sl).
    destruct (ecl_s_where_q_gen_trans r _ D Hns Hfks Hg _ _ Hr) as (ur & Er & Sr).
    exists ul, ur. split; [exact El|]. split; [exact Er|].
    split.
    - intros x s' [].
    - exists (osw s). split; assumption.
  Qed.

End Gen.
