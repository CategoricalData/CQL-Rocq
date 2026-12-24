(* Piece sigma-types-commute: the schema-equation case (sch_case of
   sigma_pw_trans_prov) from map_respects_eqs with target_equal (the
   form in sigma_types_setting), by lifting proofs over the target
   schema with external values declared (with_vals) into J's collage. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.base_decide_sound
  Proofs.sigma_pw_trans_sort Proofs.sigma_pw_trans_prov.
From CqlCoq Require Proofs.delta_inst_provable.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Vals.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1, {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Context {En2d : forall x y : En2, {x = y} + {x <> y}}.
  Context {Fk2d : forall x y : Fk2, {x = y} + {x <> y}}.
  Context {Att2d : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.

  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable HJ : inst_sch J = map_dst M.

  Local Abbreviation E0 := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation ksL := (kb_sort Vd Tyd Symd Fk2d Att2d E0 E0 Objd En2d).
  Local Abbreviation PVL := (provable Vd Tyd Symd Fk2d Att2d E0 E0 Objd En2d).
  Local Abbreviation PV2 := (provable Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation G := (col_to_kb (inst_collage J)).
  Local Abbreviation S2 := (kb_syms (col_to_kb (inst_collage J))).
  Local Abbreviation CL2 := (ctx_lookup V Ty En2 Vd).
  Local Abbreviation entV c := (ent (Vd := Vd) c).
  Local Abbreviation lift2 := (col_sch_lift (V := V) (Ty := Ty) (Sym := Sym)
                                (Fk := Fk2) (Att := Att2) (Obj := Obj)
                                (Gen := Gen) (Sk := Sk)).

  Section L.
    Variable l : list (Obj * Ty).
    Local Abbreviation TH := (col_to_kb (with_vals (sch_col (map_dst M)) l)).
    Local Abbreviation SL := (kb_syms (col_to_kb (with_vals (sch_col (map_dst M)) l))).

    Lemma fkV : forall k ss s,
      sym_lookup Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj Tyd Symd Fk2d Att2d E0 E0 Objd
        (h_fk Ty Sym Fk2 Att2 Empty_set Empty_set Obj k) SL = Some (ss, s) ->
      exists a b, ss = [inr a] /\ s = inr b /\ maps_to (sch_fks (map_dst M)) k (a, b).
    Proof.
      intros k ss s H. rewrite ks_fk in H.
      destruct (assoc_lookup Fk2d k _) as [[a b]|] eqn:E; [|discriminate].
      injection H as <- <-. exists a, b. split; [reflexivity|]. split; [reflexivity|].
      apply (lk_some Fk2d). exact E.
    Qed.

    Lemma shapeV : forall c (t : stm2) e, ksL SL c t = Some (inr e) ->
      (exists x, t = t_var x /\ CL2 x c = Some (inr e)) \/
      (exists k u a, t = t_fk k u /\ maps_to (sch_fks (map_dst M)) k (a, e) /\
         ksL SL c u = Some (inr a)).
    Proof.
      intros c t e H. destruct t as [x|f args|a arg|k arg|g|sk|o ty].
      - left. exists x. split; [reflexivity | exact H].
      - exfalso. destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 _]].
        apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
      - exfalso. destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [H1 _]].
        apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
      - right. destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 H2]].
        destruct (fkV _ _ _ H1) as (a & b & E1 & Eb & Hm).
        injection E1 as ->. injection Eb as <-.
        exists k, arg, a. split; [reflexivity|]. split; [exact Hm | exact H2].
      - destruct g.
      - destruct sk.
      - exfalso. apply ksort_obj_inv in H. apply lk_in in H.
        destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
    Qed.

    Lemma path_inrV : forall (t : stm2) c s, ispath t ->
      (forall x s0, CL2 x c = Some s0 -> exists e0, s0 = inr e0) ->
      ksL SL c t = Some s -> exists e0, s = inr e0.
    Proof.
      induction t as [x|f args|a arg IH|k arg IH|g|sk|o ty]; intros c s Hp Hc H;
        cbn [ispath] in Hp; try contradiction.
      - cbn [kb_sort] in H. exact (Hc x s H).
      - destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 _]].
        destruct (fkV _ _ _ H1) as (a & b & _ & -> & _). exists b. reflexivity.
    Qed.

    Lemma SORTV : forall (t : stm2) c c2 e, ksL SL c t = Some (inr e) ->
      (forall x e0, CL2 x c = Some (inr e0) -> CL2 x c2 = Some (inr e0)) ->
      ks2 S2 c2 (lift2 t) = Some (inr e).
    Proof.
      induction t as [x|f args|a arg IH|k arg IH|g|sk|o ty]; intros c c2 e H Hc;
        destruct (shapeV _ _ _ H) as [(x' & Ex & Hx)|(k' & u & a' & Ex & Hm & Hu)];
        try discriminate.
      - inversion Ex; subst x'. cbn [col_sch_lift kb_sort]. apply Hc. exact Hx.
      - inversion Ex; subst k' u. cbn [col_sch_lift].
        eapply ksort_fk_intro; [exact (HLJ M J HJ _ _ _ Hm) | exact (IH _ _ _ Hu Hc)].
    Qed.

    Lemma WSV c t t' : PVL TH c t t' ->
      ctx_declared TH c /\ exists s, ksL SL c t = Some s /\ ksL SL c t' = Some s.
    Proof.
      intro H. exact (well_sorted_gen _ _ _ _ _ _ _ _ _
        Vd Tyd Symd Fk2d Att2d E0 E0 Objd En2d _ _ _ _ H).
    Qed.

    Lemma decl_entV c : ctx_declared TH c -> ctx_declared G (entV c).
    Proof.
      intros Hd x s Hin. apply in_ent in Hin as [Hin [e0 ->]].
      pose proof (Hd x _ Hin) as H.
      cbn [col_to_kb kb_tys] in H |- *. unfold kb_tys_of in H |- *.
      apply in_app_iff in H as [H|H]; apply in_map_iff in H as [z [Hz Hz']];
        [discriminate|].
      injection Hz as ->. apply in_app_iff. right. apply in_map.
      change (col_ens (inst_collage J)) with (sch_ens (inst_sch J)). rewrite HJ.
      exact Hz'.
    Qed.

    Lemma ent_axV c l0 r e : In (c, l0, r) (kb_eqs TH) -> ksL SL c l0 = Some (inr e) ->
      entV c = c /\ In (c, l0, r) (kb_eqs (sch_theory (map_dst M))).
    Proof.
      intros Hin He. cbn [col_to_kb kb_eqs with_vals col_eqs] in Hin.
      rewrite map_app, in_app_iff in Hin. destruct Hin as [Hin|Hin].
      - split; [|exact Hin].
        simpl in Hin. apply in_map_iff in Hin as [q [Hq Hin]].
        apply in_app_iff in Hin as [Hin|Hin].
        + apply in_map_iff in Hin as [se [<- _]].
          unfold col_eq_to_kb, sch_eq_to_col in Hq. simpl in Hq. inversion Hq; subst c.
          reflexivity.
        + exfalso. apply in_map_iff in Hin as [te [<- _]].
          unfold col_eq_to_kb, ts_eq_to_col in Hq. simpl in Hq. inversion Hq; subst c l0 r.
          destruct (shapeV _ _ _ He) as [(x & Ex & Hx)|(k & u & a & Ex & _)];
            destruct (ts_eq_lhs te); cbn [col_ts_lift] in Ex;
            try match goal with z : Empty_set |- _ => destruct z end;
            try discriminate.
          inversion Ex; subst. exact (ts_var_not_inr2 _ _ _ Hx).
      - exfalso. rewrite map_map in Hin. apply in_map_iff in Hin as [[o ty] [Hq _]].
        unfold col_eq_to_kb, val_eq in Hq. cbn in Hq. inversion Hq; subst.
        destruct (shapeV _ _ _ He) as [(x & Ex & _)|(k & u & a & Ex & _)]; discriminate.
    Qed.

    Lemma LIFTV : forall c (t t' : stm2), PVL TH c t t' ->
      forall e, ksL SL c t = Some (inr e) -> PV2 G (entV c) (lift2 t) (lift2 t').
    Proof.
      intros c t t' H.
      induction H as [c t s Hd Hs | c t t' H IH | c t t' t'' H1 IH1 H2 IH2
                     | c l0 r s Hin Hd Hl Hr | c f ts us s Hd Hargs H1 H2
                     | c a u u' s H IH H1 H2 | c k u u' s H IH H1 H2
                     | gamma theta t t' sigma H IH Hd Hm];
        intros e He; unfold sort_of in *.
      - apply pv_refl with (s := inr e); [apply decl_entV; exact Hd |].
        unfold sort_of. eapply SORTV; [exact He | apply cl_ent_inr].
      - destruct (WSV _ _ _ H) as [_ [s [Hs1 Hs2]]].
        rewrite He in Hs2. injection Hs2 as <-.
        apply pv_symm. exact (IH e Hs1).
      - destruct (WSV _ _ _ H1) as [_ [s [Hs1 Hs2]]].
        rewrite He in Hs1. injection Hs1 as <-.
        eapply pv_trans; [exact (IH1 e He) | exact (IH2 e Hs2)].
      - rewrite He in Hl. injection Hl as <-.
        destruct (ent_axV c l0 r e Hin He) as [Hc Hin'].
        pose proof (decl_entV c Hd) as D. rewrite Hc in D. rewrite Hc.
        apply pv_ax with (s := inr e).
        + eapply Proofs.delta_inst_provable.eqs_lift. rewrite HJ. exact Hin'.
        + exact D.
        + unfold sort_of. eapply SORTV; [exact He | intros x e0 Hx; exact Hx].
        + unfold sort_of. eapply SORTV; [exact Hr | intros x e0 Hx; exact Hx].
      - exfalso. destruct (shapeV _ _ _ He) as [(x & Ex & _)|(k0 & u0 & a0 & Ex & _)];
          discriminate.
      - exfalso. destruct (shapeV _ _ _ He) as [(x & Ex & _)|(k0 & u0 & a0 & Ex & _)];
          discriminate.
      - destruct (shapeV _ _ _ He) as [(x & Ex & _)|(k0 & u0 & a0 & Ex & Hm0 & Hu)];
          [discriminate|].
        injection Ex as Ek Eu. subst k0 u0.
        rewrite He in H1. injection H1 as <-.
        cbn [col_sch_lift]. apply pv_fk with (s := inr e).
        + exact (IH a0 Hu).
        + unfold sort_of. exact (SORTV (t_fk k u) c (entV c) e He (cl_ent_inr c)).
        + unfold sort_of. exact (SORTV (t_fk k u') c (entV c) e H2 (cl_ent_inr c)).
      - destruct (WSV _ _ _ H) as [Hdt [s [Hs1 Hs2]]].
        pose proof (sort_subst _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fk2d Att2d E0 E0 Objd En2d
                      _ gamma theta sigma Hm t) as A.
        unfold sort_of in A. rewrite Hs1 in A.
        rewrite (A ltac:(discriminate)) in He. injection He as ->.
        rewrite !(Proofs.delta_inst_provable.lift_subst V Ty Sym Fk2 Att2 Gen Sk Obj).
        apply pv_subst with (theta := entV theta).
        + exact (IH e Hs1).
        + apply decl_entV. exact Hd.
        + intros x s2 Hx. unfold sort_of in *. cbn [kb_sort] in Hx. rewrite cl_ent in Hx.
          destruct (CL2 x theta) as [[ty|e0]|] eqn:Ex; try discriminate.
          injection Hx as <-. cbv beta.
          eapply SORTV; [apply (Hm x (inr e0)); exact Ex | apply cl_ent_inr].
    Qed.
  End L.

  (* The schema-equation case of sigma_pw_trans_prov's main, from
     map_respects_eqs with target_equal. *)
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable Hsch : inst_sch I = map_src M.

  Lemma sch_caseV
      (Hre : map_respects_eqs Vd En1d Fk1d Att1d
               (target_equal Vd Tyd Symd En2d Fk2d Att2d Objd M) M) :
    @sch_case V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M I J.
  Proof.
    intros se e en2 w w' Hin Hl Hr Hen Hw Hw'.
    destruct (Hre se Hin) as (en2' & l2 & r2 & Hen' & Hl2 & Hr2 & HP).
    rewrite Hen in Hen'. injection Hen' as <-.
    destruct (TRL M I Hsch _ _ _ _ Hl Hl2) as [Etl Pl].
    rewrite Etl in Hw. injection Hw as <-.
    destruct (TRL M I Hsch _ _ _ _ Hr Hr2) as [Etr _].
    rewrite Etr in Hw'. injection Hw' as <-.
    unfold target_equal, vals_eq, eq_ctx2 in HP. destruct HP as [L HP].
    destruct (WSV L _ _ _ HP) as [_ [s [Hs1 _]]].
    assert (HC : forall x s0, CL2 x [(sch_eq_var se, inr en2)] = Some s0 ->
                   exists e0, s0 = inr e0).
    { intros x s0 Hx. cbn [ctx_lookup] in Hx.
      destruct (Vd x (sch_eq_var se)); [|discriminate].
      injection Hx as <-. eexists; reflexivity. }
    destruct (path_inrV L l2 _ s Pl HC Hs1) as [e2 ->].
    exact (LIFTV L _ _ _ HP e2 Hs1).
  Qed.
End Vals.
