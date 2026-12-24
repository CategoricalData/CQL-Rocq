(* Helper file for sub-step sbc4_back_hom (piece sigma-by-chase): a schema term typed by has_sort over a schema's
   declarations, with an entity context, has the same sort under kb_sort
   once lifted, against any symbol table whose first entries agree with
   the declarations (bs_ok), in any context giving the entity variables
   their entities. bs_inst_ok: an instance collage with literals added
   meets bs_ok for its schema's declarations. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_free Spec.base_decide_cong Spec.base_instance Spec.base_schema
  Spec.base_collage.
From CqlCoq Require Spec.base_sig Spec.base_typeside Spec.base_schema_check
  Spec.base_translate Proofs.base_term_type Proofs.lit_bridge_b3
  Proofs.sort_with_check_agree Proofs.check_sort_to_sort_of.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section Srt.
  Variables V Ty En Sym Fk Att Gen Sk Obj Cls : Type.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation stm := (term V Ty Sym Fk Att Empty_set Empty_set Obj).
  Local Abbreviation KS := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation SL := (@sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd
    Fkd Attd Gend Skd Objd).
  Local Abbreviation SE := (head Ty Sym Fk Att Gen Sk Obj *
    (list (Ty + En) * (Ty + En)))%type.
  Local Abbreviation lift := (@Spec.base_translate.sch_term_lift V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation ARGS := (Proofs.lit_bridge_b3.lb3_args V Ty En Sym Fk Att Gen Sk Obj
    Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Definition bs_ok (syms : list SE)
      (D : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls)
      (objs : list (Obj * Ty)) : Prop :=
    (forall f dom cod, maps_to (Spec.base_sig.sig_syms (td_sig D)) f (dom, cod) ->
        SL (h_sym f) syms = Some (map inl dom, inl cod))
    /\ (forall a en ty, maps_to (td_atts D) a (en, ty) ->
        SL (h_att a) syms = Some ([inr en], inl ty))
    /\ (forall k en1 en2, maps_to (td_fks D) k (en1, en2) ->
        SL (h_fk k) syms = Some ([inr en1], inr en2))
    /\ (forall o ty, In (o, ty) objs -> SL (h_obj o ty) syms = Some ([], inl ty)).

  Lemma bs_srt_refl (s : Ty + En) : srt_eqb Tyd End s s = true.
  Proof.
    destruct s as [a|a]; cbn; [destruct (Tyd a a)|destruct (End a a)]; congruence.
  Qed.

  Lemma bs_complete syms D objs (ctxe : list (V * En)) c :
    bs_ok syms D objs ->
    (forall x en, maps_to ctxe x en -> ctx_lookup V Ty En Vd x c = Some (inr en)) ->
    forall (t : stm) s, has_sort obj_test D [] ctxe t s ->
      incl (Spec.base_collage.term_objs t) objs ->
      KS syms c (lift t) = Some (Proofs.check_sort_to_sort_of.csso_osw s).
  Proof.
    intros (Hsym & Hatt & Hfk & Hobj) Hctx t.
    induction t as [x|f args IH|a u IH|k u IH|g|sk0|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros s H Hi.
    - inversion H; subst.
      + match goal with Hm : maps_to [] _ _ |- _ =>
          destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
      + cbn. match goal with Hm : maps_to ctxe x ?en |- _ => exact (Hctx x en Hm) end.
    - inversion H as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
      change (lift (t_sym f args)) with (t_sym (V:=V) (Gen:=Gen) (Sk:=Sk) f (map lift args)).
      rewrite Proofs.lit_bridge_b3.lb3_KS_sym, (Hsym f dom cod Hm).
      replace (ARGS syms c (map lift args) (map inl dom)) with true; [reflexivity|].
      symmetry. cbn in Hi. clear - IH HF Hi. revert dom HF Hi.
      induction IH as [|a0 args Ha _ IH']; intros dom HF Hi;
        inversion HF as [|a' d args' dom' Had HF']; subst; [reflexivity|].
      cbn [map ARGS Proofs.lit_bridge_b3.lb3_args]. cbn in Hi.
      rewrite (Ha _ Had (fun p Hp => Hi p (in_or_app _ _ _ (or_introl Hp)))).
      cbn [Proofs.check_sort_to_sort_of.csso_osw].
      rewrite bs_srt_refl. cbn [andb].
      exact (IH' dom' HF' (fun p Hp => Hi p (in_or_app _ _ _ (or_intror Hp)))).
    - inversion H; subst. cbn in Hi |- *.
      match goal with
      | Hm : maps_to _ a (?en, ?ty), Ha : has_sort _ _ _ _ u _ |- _ =>
        rewrite (Hatt a en ty Hm), (IH _ Ha Hi); cbn [Proofs.check_sort_to_sort_of.csso_osw];
        rewrite bs_srt_refl; reflexivity
      end.
    - inversion H; subst. cbn in Hi |- *.
      match goal with
      | Hm : maps_to _ k (?en1, ?en2), Ha : has_sort _ _ _ _ u _ |- _ =>
        rewrite (Hfk k en1 en2 Hm), (IH _ Ha Hi); cbn [Proofs.check_sort_to_sort_of.csso_osw];
        rewrite bs_srt_refl; reflexivity
      end.
    - destruct g.
    - destruct sk0.
    - inversion H; subst. cbn.
      rewrite (Hobj o ty (Hi (o, ty) (or_introl eq_refl))). reflexivity.
  Qed.

  Lemma bs_inst_ok (java_tys : list (Ty * Cls))
      (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (L : list (Obj * Ty)) :
    bs_ok (kb_syms_of (inst_collage X) ++ Proofs.lit_bridge_b3.lb3_lent Ty En Sym Fk Att Gen Sk Obj L)
      (Spec.base_schema_check.sch_decls java_tys (inst_sch X)) L.
  Proof.
    split; [|split; [|split]].
    - intros f dom cod Hm. rewrite Proofs.lit_bridge_b3.lb3_sl_app.
      rewrite Proofs.sort_with_check_agree.swc_lk_sym.
      cbn [col_sig inst_collage sch_collage].
      cbn [Spec.base_schema_check.sch_decls td_sig] in Hm.
      rewrite (Proofs.check_sort_to_sort_of.csso_sig_lookup Symd _ f _ Hm). reflexivity.
    - intros a en ty Hm. rewrite Proofs.lit_bridge_b3.lb3_sl_app.
      rewrite Proofs.sort_with_check_agree.swc_lk_att.
      cbn [col_atts inst_collage sch_collage].
      cbn [Spec.base_schema_check.sch_decls td_atts] in Hm.
      rewrite (Proofs.base_term_type.maps_to_lookup Attd _ _ _ Hm). reflexivity.
    - intros k en1 en2 Hm. rewrite Proofs.lit_bridge_b3.lb3_sl_app.
      rewrite Proofs.sort_with_check_agree.swc_lk_fk.
      cbn [col_fks inst_collage sch_collage].
      cbn [Spec.base_schema_check.sch_decls td_fks] in Hm.
      rewrite (Proofs.base_term_type.maps_to_lookup Fkd _ _ _ Hm). reflexivity.
    - intros o ty Hin. rewrite Proofs.lit_bridge_b3.lb3_sl_app.
      destruct (SL (h_obj o ty) (kb_syms_of (inst_collage X))) as [e|] eqn:E.
      + apply Proofs.sort_with_check_agree.swc_lk_obj in E. rewrite (proj1 E). reflexivity.
      + apply Proofs.lit_bridge_b3.lb3_sl_lent_in. exact Hin.
  Qed.

  (* Every literal of a well-sorted schema term is itself well sorted. *)
  Lemma bs_objs_lit D ctxt ctxe (t : stm) s :
    has_sort obj_test D ctxt ctxe t s ->
    forall o ty, In (o, ty) (Spec.base_collage.term_objs t) ->
      has_sort obj_test D (@nil (V * Ty)) (@nil (V * En)) (t_obj o ty : stm) (s_ty ty).
  Proof.
    revert s.
    induction t as [x|f args IH|a u IH|k u IH|g|sk0|o0 ty0]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros s H o ty Hin.
    - destruct Hin.
    - inversion H as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
      cbn in Hin. apply in_flat_map in Hin as (u & Hu & Hin).
      rewrite Forall_forall in IH.
      assert (Hex : exists d, has_sort obj_test D ctxt ctxe u (s_ty d)).
      { clear - HF Hu. induction HF as [|a0 d0 l1 l2 Had _ IHF];
          [destruct Hu|].
        destruct Hu as [<-|Hu]; [exists d0; exact Had | exact (IHF Hu)]. }
      destruct Hex as (d & Hd').
      exact (IH u Hu _ Hd' o ty Hin).
    - inversion H; subst. cbn in Hin. eapply IH; eassumption.
    - inversion H; subst. cbn in Hin. eapply IH; eassumption.
    - destruct g.
    - destruct sk0.
    - inversion H; subst. cbn in Hin. destruct Hin as [E|[]].
      injection E as <- <-. econstructor; eassumption.
  Qed.

End Srt.
