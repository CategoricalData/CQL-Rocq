(* Helper for piece sigma-pw-onto: source-side copies of shapeL / SORT from
   Proofs/sigma_pw_trans_prov.v (which states them for map_dst M only).
   An entity-sorted term of the source schema theory with external values
   is also an entity-sorted term of I's collage, with the same sort. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.base_decide_sound
  Proofs.sigma_pw_trans_sort.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Src.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1, {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.

  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable Hsch : inst_sch I = map_src M.

  Local Abbreviation E0 := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Abbreviation stm1 := (term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation ksL1 := (kb_sort Vd Tyd Symd Fk1d Att1d E0 E0 Objd En1d).
  Local Abbreviation lift1 := (col_sch_lift (V := V) (Ty := Ty) (Sym := Sym)
                                (Fk := Fk1) (Att := Att1) (Obj := Obj)
                                (Gen := Gen) (Sk := Sk)).

  Lemma HLI : forall k a b, maps_to (sch_fks (map_src M)) k (a, b) ->
    sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Tyd Symd Fk1d Att1d Gend Skd Objd
      (h_fk Ty Sym Fk1 Att1 Gen Sk Obj k) S1 = Some ([inr a], inr b).
  Proof.
    intros k a b Hm. rewrite ks_fk.
    change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)).
    rewrite Hsch. apply (maps_to_lookup Fk1d) in Hm. rewrite Hm. reflexivity.
  Qed.

  Section Lits.
    Variable L : list (Obj * Ty).
    Local Abbreviation SL1 := (kb_syms (with_lits (sch_theory (map_src M)) L)).

    Lemma fk_res1 : forall k ss s,
      sym_lookup Ty En1 Sym Fk1 Att1 Empty_set Empty_set Obj Tyd Symd Fk1d Att1d E0 E0 Objd
        (h_fk Ty Sym Fk1 Att1 Empty_set Empty_set Obj k) SL1 = Some (ss, s) ->
      exists a b, ss = [inr a] /\ s = inr b /\ maps_to (sch_fks (map_src M)) k (a, b).
    Proof.
      intros k ss s H. cbn [with_lits kb_syms] in H. rewrite lk_app in H.
      unfold sch_theory in H. rewrite ks_fk in H.
      match type of H with
      | context [assoc_lookup ?dd ?kk ?ll] =>
          destruct (assoc_lookup dd kk ll) as [[a b]|] eqn:E
      end.
      - injection H as <- <-. exists a, b. split; [reflexivity|]. split; [reflexivity|].
        apply (lk_some Fk1d). exact E.
      - cbn beta iota in H. apply lk_in in H. apply in_map_iff in H as [p [Hp _]].
        discriminate.
    Qed.

    Lemma SORT1 : forall (t : stm1) c e, ksL1 SL1 c t = Some (inr e) ->
      ks1 S1 c (lift1 t) = Some (inr e).
    Proof.
      induction t as [x|f args|a arg IH|k arg IH|g|sk|o ty]; intros c e H.
      - cbn [col_sch_lift kb_sort] in *. exact H.
      - exfalso. destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 _]].
        apply lk_in in H1. cbn [with_lits kb_syms] in H1. unfold sch_theory in H1.
        apply in_app_iff in H1 as [H1|H1].
        + destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
        + apply in_map_iff in H1 as [p [Hp _]]. discriminate.
      - exfalso. destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [H1 _]].
        apply lk_in in H1. cbn [with_lits kb_syms] in H1. unfold sch_theory in H1.
        apply in_app_iff in H1 as [H1|H1].
        + destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
        + apply in_map_iff in H1 as [p [Hp _]]. discriminate.
      - destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 H2]].
        destruct (fk_res1 _ _ _ H1) as (a & b & E1 & Eb & Hm).
        injection E1 as ->. injection Eb as <-.
        cbn [col_sch_lift].
        eapply ksort_fk_intro; [exact (HLI _ _ _ Hm) | exact (IH _ _ H2)].
      - destruct g.
      - destruct sk.
      - exfalso. apply ksort_obj_inv in H.
        apply lk_in in H. cbn [with_lits kb_syms] in H. unfold sch_theory in H.
        apply in_app_iff in H as [H|H].
        + destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
        + apply in_map_iff in H as [p [Hp _]]. discriminate.
    Qed.
  End Lits.
End Src.
