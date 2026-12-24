(* Gap G7 of sd-natural: a labelled null of the type algebra
   reads back (delta_reprT) as a term of its type.  Proof of
   Proofs.sd_gaps.sdg_reprT_sort.
   inl s: the read-back is t_sk s; its sort is s's first entry in the
   collage's labelled nulls (talg_gens_exact), and the symbol table's
   first h_sk s entry is that entry.
   inr (x, att): the read-back is t_att att r with r the representative
   of row x of en; r has sort en (sat_presents), and the symbol table's
   first h_att att entry is att's first schema entry att: en -> ty.
   No use of inst_wf: both lookups are first-entry lookups, so duplicate
   declarations do no harm. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_saturate_correct Spec.delta_inst Spec.talg_gens_exact.
From CqlCoq Require Proofs.sd_gaps Proofs.talg_gens_exact
  Proofs.sigma_pointwise.

Set Warnings "-register-all".

#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.

Section sdng7_Lookups.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (sum Ty En).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation SL := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
                          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                          Sk_eq_dec Obj_eq_dec).
  Local Abbreviation HE := (head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec
                          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                          Sk_eq_dec Obj_eq_dec).

  Lemma sdng7_sl_app (h : hd) l1 l2 :
    SL h (l1 ++ l2) = match SL h l1 with Some v => Some v | None => SL h l2 end.
  Proof.
    induction l1 as [|[h' v'] l1 IH]; simpl; [reflexivity|].
    destruct (HE h h'); [reflexivity|exact IH].
  Qed.

  Lemma sdng7_sl_map_none {A : Type} (h : hd) (F : A -> hd * (list srt * srt)) l :
    (forall a, HE h (fst (F a)) = false) -> SL h (map F l) = None.
  Proof.
    intro Hf. induction l as [|a l IH]; simpl; [reflexivity|].
    specialize (Hf a). destruct (F a) as [h' v]. simpl in Hf. rewrite Hf. exact IH.
  Qed.

  Lemma sdng7_sk_lookup (X : col) s :
    SL (h_sk s) (kb_syms_of X) =
    match key_lookup Sk_eq_dec s (col_sks X) with
    | Some ty => Some ([], @inl Ty En ty)
    | None => None
    end.
  Proof.
    unfold kb_syms_of. rewrite !sdng7_sl_app.
    unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
      kb_gen_entries.
    rewrite !sdng7_sl_map_none by (intros; reflexivity).
    unfold kb_sk_entries. induction (col_sks X) as [|[s' t'] l IH]; simpl;
      [reflexivity|].
    destruct (Sk_eq_dec s s'); [reflexivity|exact IH].
  Qed.

  Lemma sdng7_att_lookup (X : col) a :
    SL (h_att a) (kb_syms_of X) =
    match key_lookup Att_eq_dec a (col_atts X) with
    | Some (en, ty) => Some ([@inr Ty En en], @inl Ty En ty)
    | None => None
    end.
  Proof.
    unfold kb_syms_of. rewrite !sdng7_sl_app.
    unfold kb_obj_entries, kb_sym_entries, kb_fk_entries.
    rewrite !sdng7_sl_map_none by (intros; reflexivity).
    assert (Hk : SL (h_att a) (kb_att_entries X) =
      match key_lookup Att_eq_dec a (col_atts X) with
      | Some (en, ty) => Some ([@inr Ty En en], @inl Ty En ty)
      | None => None
      end).
    { unfold kb_att_entries. induction (col_atts X) as [|[a' [e' t']] l IH];
        simpl; [reflexivity|].
      destruct (Att_eq_dec a a'); [reflexivity|exact IH]. }
    rewrite Hk.
    destruct (key_lookup Att_eq_dec a (col_atts X)) as [[en ty]|]; [reflexivity|].
    unfold kb_gen_entries, kb_sk_entries.
    rewrite !sdng7_sl_map_none by (intros; reflexivity).
    reflexivity.
  Qed.
End sdng7_Lookups.

Lemma sdg_reprT_sort_proof : Proofs.sd_gaps.sdg_reprT_sort.
Proof.
  unfold Proofs.sd_gaps.sdg_reprT_sort.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En2_eq_dec java_tys obj_test JP JT JA y ty a
    _ Hpres HJA Hin Hrepr.
  destruct (Proofs.talg_gens_exact.talg_of_gens_exact_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HJA) as [Hdecl _].
  pose proof (Hdecl y ty Hin) as Hy. unfold talg_gen_declared in Hy.
  unfold sort_of, col_theory, col_to_kb. cbn [kb_syms].
  destruct y as [s|[x att]].
  - (* a labelled null of JP *)
    cbn [Spec.delta_inst.delta_reprT] in Hrepr. injection Hrepr as <-.
    destruct Hy as [_ Hk].
    cbn [kb_sort]. rewrite sdng7_sk_lookup. rewrite Hk. reflexivity.
  - (* an attribute of a row *)
    destruct Hy as [en [_ [Hx [_ Hk]]]].
    destruct Hpres as [Hnd [Hrows _]].
    destruct (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _) Hx) as [r Hrow].
    pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ Hnd Hrow) as Er.
    cbn [Spec.delta_inst.delta_reprT] in Hrepr. rewrite Er in Hrepr.
    cbn in Hrepr. injection Hrepr as <-.
    pose proof (Hrows x en r Hrow) as Hr.
    unfold pres_en_term, sort_of, col_theory, col_to_kb in Hr.
    cbn [kb_syms] in Hr.
    cbn [kb_sort]. rewrite sdng7_att_lookup.
    change (col_atts (inst_collage JP)) with (sch_atts (inst_sch JP)).
    rewrite Hk. rewrite Hr.
    unfold srt_eqb. destruct (En2_eq_dec en en) as [_|C]; [reflexivity|].
    exfalso. exact (C eq_refl).
Qed.
