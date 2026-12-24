(* Helper for step ecl_o12_dst_where of eval-comp-law:
   facts about ecl_o12_sem, the reading of a term in a view.
   - lift / none: a schema term read after col_sch_lift is read as
     itself; under the all-None environment it is None.
   - agree: a well-sorted term only reads the variables its context
     declares.
   - transfer: over decls with no type sorts, a well-sorted source term
     and its image under a transform read the same, when each generator
     reads as its image.
   Nothing here is assumed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_cong
  Spec.base_collage Spec.base_schema Spec.base_term_type Spec.eval_comp_law.
From CqlCoq Require Spec.base_sig Spec.base_transform.
From CqlCoq Require Import Proofs.eval_comp_law_o12_iface.
From CqlCoq Require Proofs.sort_with_check_agree.
Set Warnings "-register-all".

Section DwSem.
  Context {V Ty Sym Fk Att Obj En Att' R Val : Type}.
  Variable view : ecl_view En Fk Att' R Val.

  Lemma ecl_o12_dw_lift {G K : Type} (env : V -> option R) (genv : G -> option R) :
    forall t : sch_term V Ty Sym Fk Att Obj,
    ecl_o12_sem (K := K) view env genv (@col_sch_lift V Ty Sym Fk Att G K Obj t)
    = ecl_o12_sem view env (fun g : Empty_set => match g with end) t.
  Proof.
    intro t. induction t as [x|f args|a u IH|k u IH|g|g|o ty];
      unfold ecl_o12_sem in *; cbn [col_sch_lift term_fold]; try reflexivity.
    all: try (rewrite IH; reflexivity); try (destruct g).
  Qed.

  Lemma ecl_o12_dw_none :
    forall t : sch_term V Ty Sym Fk Att Obj,
    ecl_o12_sem view (fun _ => None) (fun g : Empty_set => match g with end) t = None.
  Proof.
    intro t. induction t as [x|f args|a u IH|k u IH|g|g|o ty];
      unfold ecl_o12_sem in *; cbn [term_fold]; try reflexivity.
    all: try (rewrite IH; reflexivity); try (destruct g).
  Qed.

  Lemma ecl_o12_dw_agree {G K En0 : Type}
      (Vd : forall x y : V, {x = y} + {x <> y})
      (Tyd : forall x y : Ty, {x = y} + {x <> y})
      (Symd : forall x y : Sym, {x = y} + {x <> y})
      (Fkd : forall x y : Fk, {x = y} + {x <> y})
      (Attd : forall x y : Att, {x = y} + {x <> y})
      (Gd : forall x y : G, {x = y} + {x <> y})
      (Kd : forall x y : K, {x = y} + {x <> y})
      (Objd : forall x y : Obj, {x = y} + {x <> y})
      (End : forall x y : En0, {x = y} + {x <> y})
      syms c (env env' : V -> option R) (genv : G -> option R)
      (Hag : forall x, ctx_lookup V Ty En0 Vd x c <> None -> env x = env' x) :
    forall (t : term V Ty Sym Fk Att G K Obj) s,
      kb_sort Vd Tyd Symd Fkd Attd Gd Kd Objd End syms c t = Some s ->
      ecl_o12_sem view env genv t = ecl_o12_sem view env' genv t.
  Proof.
    intro t. induction t as [x|f args|a u IH|k u IH|g|g|o ty]; intros s Hs;
      unfold ecl_o12_sem in *; cbn [term_fold]; try reflexivity.
    - apply Hag. cbn [kb_sort] in Hs. rewrite Hs. discriminate.
    - cbn [kb_sort] in Hs.
      assert (Hu : exists s', kb_sort Vd Tyd Symd Fkd Attd Gd Kd Objd End syms c u = Some s').
      { destruct (kb_sort Vd Tyd Symd Fkd Attd Gd Kd Objd End syms c u) as [s'|];
          [exists s'; reflexivity|].
        exfalso.
        destruct (sym_lookup Ty En0 Sym Fk Att G K Obj Tyd Symd Fkd Attd Gd Kd Objd
                    (h_fk Ty Sym Fk Att G K Obj k) syms) as [[[|s0 [|s1 ss]] r]|];
          discriminate. }
      destruct Hu as [s' Hu]. rewrite (IH s' Hu). reflexivity.
  Qed.

  Section Transfer.
    Context {En0 Cls : Type} (obj_test : Cls -> Obj -> obj_verdict).
    Variable Vd : forall x y : V, {x = y} + {x <> y}.
    Variable h : Spec.base_transform.transform V Ty En0 Sym Fk Att V V V V Obj.
    Variable D : term_decls Ty En0 Sym Fk Att V V Cls.
    Hypothesis Hns : forall ty, ~ In ty (Spec.base_sig.sig_sorts (td_sig D)).
    Variables (env : V -> option R) (genz gens : V -> option R).
    Hypothesis Hg : forall g en u, maps_to (td_gens D) g en ->
      assoc_lookup Vd g (Spec.base_transform.tf_gens h) = Some u ->
      genz g = ecl_o12_sem view env gens u.

    Lemma ecl_o12_dw_transfer :
      forall t s, has_sort obj_test D [] [] t s -> forall t',
        Spec.base_transform.tf_apply Vd Vd h t = inl t' ->
        ecl_o12_sem view env genz t = ecl_o12_sem view env gens t'.
    Proof.
      intros t s H. induction H; intros t' Ht.
      - destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ H).
      - destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ H).
      - exfalso. exact (Hns ty H1).
      - exfalso. exact (Hns cod H1).
      - exfalso. exact (Hns ty H1).
      - cbn in Ht.
        destruct (Spec.base_transform.tf_apply Vd Vd h arg) as [a'|er] eqn:E;
          [|discriminate Ht].
        injection Ht as <-.
        specialize (IHhas_sort a' eq_refl).
        unfold ecl_o12_sem in *. cbn [term_fold]. rewrite IHhas_sort. reflexivity.
      - cbn in Ht. unfold Spec.base_transform.tf_gen_img in Ht.
        destruct (assoc_lookup Vd g (Spec.base_transform.tf_gens h)) as [u|] eqn:E;
          [|discriminate Ht].
        injection Ht as <-. exact (Hg _ _ _ H E).
      - exfalso. exact (Hns ty H0).
    Qed.
  End Transfer.
End DwSem.

Print Assumptions ecl_o12_dw_transfer.
Print Assumptions ecl_o12_dw_agree.
Print Assumptions ecl_o12_dw_lift.
Print Assumptions ecl_o12_dw_none.
