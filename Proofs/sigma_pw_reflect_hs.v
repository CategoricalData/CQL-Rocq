(* Helpers for piece sigma-pw-reflect (part B): the instance-equation
   and typeside cases of the obligation EQ of Proofs/sigma_pw_reflect_k.v
   (Section RK), relative to K1 (kept as a section Variable, exactly as in
   RK) and to the equation part of sigma_pres_ok_iff (Heqs).
     hd_inr        an entity-sorted term of a collage's theory is a
                   variable, a generator or a foreign key term;
     hs_en         has_sort over ic_decls I at an entity sort gives the
                   same sort in the kb symbol table of I's collage;
     ty_tr_not_inr the translation of a type-shaped I-term is never
                   entity-sorted in J (attribute case via att_shape_of_wf);
     EQ_inst       EQ for the equations of J coming from I's equations;
     EQ_ts         the typeside equations of J have no entity-sorted side;
     G_eqs_split   kb_eqs G is schema part ++ typeside part ++ instance part;
     EQ_of_sch     EQ, given EQ on the schema part only.
   No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_instance_check Spec.base_collage
  Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_mapping_eqs Spec.sigma_pointwise.
From CqlCoq Require Import Proofs.base_decide_sound Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pw_trans_sort
  Proofs.sigma_pw_reflect_sem Proofs.sigma_pw_reflect_tab Proofs.sigma_pw_reflect_m1
  Proofs.sigma_pw_reflect_j.
From CqlCoq Require Proofs.base_term_type Proofs.sigma_types_commute_helpers
  Proofs.sigma_types_commute_shape.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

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

Lemma F2_in_r {A B : Type} (R : A -> B -> Prop) : forall l1 l2,
  Forall2 R l1 l2 -> forall y, In y l2 -> exists x, In x l1 /\ R x y.
Proof.
  intros l1 l2 H. induction H as [|x y l1 l2 Hxy _ IH]; intros z Hz; [destruct Hz|].
  destruct Hz as [<-|Hz].
  - exists x. split; [left; reflexivity | exact Hxy].
  - destruct (IH z Hz) as [x' [Hx' Hr]]. exists x'. split; [right; exact Hx' | exact Hr].
Qed.

Section HdInr.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  (* An entity-sorted term of a collage's theory is a variable, a
     generator or a foreign key applied to a term. *)
  Lemma hd_inr : forall (C : col) c (t : tm) e,
    ksort (kb_syms (col_to_kb C)) c t = Some (inr e) ->
    (exists x, t = t_var x) \/ (exists g, t = t_gen g) \/
    (exists k u, t = t_fk k u).
  Proof.
    intros C c t e H. destruct t as [x|f args|a u|k u|g|sk|o ty].
    - left. exists x. reflexivity.
    - exfalso. destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 _]].
      apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
    - exfalso. destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [H1 _]].
      apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
    - right. right. exists k, u. reflexivity.
    - right. left. exists g. reflexivity.
    - exfalso. cbn [kb_sort] in H.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h_sk sk)
        (kb_syms (col_to_kb C))) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss; [|discriminate]. injection H as H.
      apply lk_in in E. subst r.
      destruct (mem_inr _ _ _ _ E) as [[g E1]|[k E1]]; discriminate.
    - exfalso. apply ksort_obj_inv in H. apply lk_in in H.
      destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.
End HdInr.

Section RH.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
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

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable v : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable Hwf : map_wf java_tys obj_test v M.
  Variable Hiwf : inst_wf java_tys obj_test I.

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation G := (col_to_kb (inst_collage J)).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation S2 := (kb_syms (col_to_kb (inst_collage J))).
  Local Abbreviation tr := (map_trans_term Vd Fk1d Att1d M).
  Local Abbreviation srtG := (sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d G).
  Local Notation PI a b :=
    (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F [] a b).
  Local Abbreviation elM := (@elJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd M I).
  Local Abbreviation GiM := (@GiJ V Ty Sym En1 Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd I).
  Local Abbreviation FiM := (@FiJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd java_tys obj_test v M I).
  Local Abbreviation denM := (den tm1 GiM FiM).
  Local Abbreviation validM := (@valid V Ty En2 Sym Fk2 Att2 Gen Sk Obj
    Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d G tm1 elM (fun a b => PI a b)).

  (* K1, exactly as in Section RK of Proofs/sigma_pw_reflect_k.v. *)
  Variable K1 : forall (u : tm1) s (w : tm2) rho a,
    ks1 S1 [] u = Some (inr s) -> tr u = tr_ok w -> denM rho w a -> PI a u.
  (* The equation part of sigma_pres_ok_iff_proof. *)
  Variable Heqs : Forall2
       (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
            (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
          tr (ieq_lhs q) = tr_ok (ieq_lhs q') /\ tr (ieq_rhs q) = tr_ok (ieq_rhs q'))
       (inst_eqs I) (inst_eqs J).

  (* The has_sort -> kb_sort bridge, at entity sorts. *)
  Lemma hs_en : forall (t : tm1) e,
    has_sort obj_test (ic_decls java_tys I) [] [] t (s_en e) ->
    ks1 S1 [] t = Some (inr e).
  Proof.
    induction t as [x|f args|a u IH|k u IH|g|sk|o ty]; intros e H;
      inversion H; subst.
    - match goal with Hm : maps_to [] _ _ |- _ =>
        destruct Hm as (l1 & l2 & E & _); destruct l1; discriminate end.
    - match goal with Ha : has_sort _ _ _ _ _ (s_en _) |- _ =>
        pose proof (IH _ Ha) as Ku end.
      eapply ksort_fk_intro; [|exact Ku].
      rewrite ks_fk.
      change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)).
      match goal with Hm : maps_to (td_fks _) _ _ |- _ =>
        cbn [ic_decls td_fks] in Hm;
        apply (Proofs.base_term_type.maps_to_lookup Fk1d) in Hm;
        rewrite Hm; reflexivity end.
    - match goal with Hm : maps_to (td_gens _) _ _ |- _ =>
        cbn [kb_sort]; rewrite ks_gen;
        change (col_gens (inst_collage I)) with (inst_gens I);
        cbn [ic_decls td_gens] in Hm;
        apply (Proofs.base_term_type.maps_to_lookup Gend) in Hm;
        rewrite Hm; reflexivity
      end.
  Qed.

  (* The translation of a type-shaped I-term is not entity-sorted in J. *)
  Lemma ty_tr_not_inr : forall (u : tm1) (w : tm2) c e,
    Proofs.sigma_types_commute_helpers.tyshape u -> tr u = tr_ok w ->
    ks2 S2 c w = Some (inr e) -> False.
  Proof.
    intros u w c e Hu Ht Hk.
    destruct Hu as [f args _|a arg|sk|o ty].
    - cbn [map_trans_term] in Ht.
      repeat match type of Ht with
             | context [match ?x with inl _ => _ | inr _ => _ end] => destruct x
             end; try discriminate.
      injection Ht as <-.
      destruct (hd_inr _ _ _ _ Hk) as [[? E]|[[? E]|[? [? E]]]]; discriminate.
    - cbn [map_trans_term] in Ht.
      destruct (tr arg) as [r|er] eqn:E1; [|discriminate].
      destruct (map_att_img Att1d M a) as [img|] eqn:E2; [|discriminate].
      injection Ht as <-.
      destruct (Proofs.sigma_types_commute_shape.att_shape_of_wf (Gen := Gen) (Sk := Sk)
                  Att1d java_tys obj_test v M Hwf a img E2) as [_ Hts].
      revert Hk Hts. generalize (sch_term_lift (Gen := Gen) (Sk := Sk) (ai_term img)) as T.
      intros T Hk Hts. destruct Hts as [f args _|a' arg'|sk|o ty]; cbn [term_subst1] in Hk;
        destruct (hd_inr _ _ _ _ Hk) as [[? E]|[[? E]|[? [? E]]]]; discriminate.
    - cbn [map_trans_term] in Ht. injection Ht as <-.
      destruct (hd_inr _ _ _ _ Hk) as [[? E]|[[? E]|[? [? E]]]]; discriminate.
    - cbn [map_trans_term] in Ht. injection Ht as <-.
      destruct (hd_inr _ _ _ _ Hk) as [[? E]|[[? E]|[? [? E]]]]; discriminate.
  Qed.

  (* EQ for the equations of J that come from I's equations. *)
  Lemma EQ_inst : forall c l r e rho a a',
    In (c, l, r) (map col_eq_to_kb (map inst_eq_to_col (inst_eqs J))) ->
    ctx_declared G c ->
    srtG c l = Some (inr e) -> srtG c r = Some (inr e) ->
    validM rho c -> denM rho l a -> denM rho r a' -> PI a a'.
  Proof.
    intros c l r e rho a a' Hin _ Hl Hr _ Ha Ha'.
    rewrite map_map in Hin. apply in_map_iff in Hin. destruct Hin as [q' [Eq Hq']].
    unfold col_eq_to_kb, inst_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
    injection Eq as <- <- <-.
    destruct (F2_in_r _ _ _ Heqs q' Hq') as [q [Hq [Tl Tr]]].
    pose proof Hiwf as W. unfold inst_wf in W. destruct W as (_ & _ & _ & _ & W).
    destruct (W q Hq) as [s [Hsl Hsr]]. unfold ic_has_sort in Hsl, Hsr.
    unfold sort_of in Hl, Hr.
    destruct s as [ty|e1].
    - exfalso. eapply ty_tr_not_inr;
        [exact (Proofs.sigma_types_commute_shape.tyshape_of_has_sort obj_test _ _ _ _ Hsl)
        | exact Tl | exact Hl].
    - pose proof (hs_en _ _ Hsl) as Kl. pose proof (hs_en _ _ Hsr) as Kr.
      pose proof (K1 _ _ _ rho a Kl Tl Ha) as P1.
      pose proof (K1 _ _ _ rho a' Kr Tr Ha') as P2.
      assert (Pax : PI (ieq_lhs q) (ieq_rhs q)).
      { eapply pv_ax with (s := inr e1).
        - change (kb_eqs F) with (map col_eq_to_kb (col_eqs (inst_collage I))).
          apply in_map_iff. exists (inst_eq_to_col q). split; [reflexivity|].
          unfold inst_collage. cbn [col_eqs]. apply in_or_app. right.
          apply in_map. exact Hq.
        - exact ltac:(apply ctx_decl_nil).
        - unfold sort_of. exact Kl.
        - unfold sort_of. exact Kr. }
      eapply pv_trans; [exact P1|]. eapply pv_trans; [exact Pax|].
      apply pv_symm. exact P2.
  Qed.

  (* The typeside equations of J: no side is entity-sorted. *)
  Lemma EQ_ts : forall c l r e,
    In (c, l, r) (map col_eq_to_kb (map ts_eq_to_col (ts_eqs (sch_ts (inst_sch J))))) ->
    srtG c l = Some (inr e) -> False.
  Proof.
    intros c l r e Hin Hl.
    rewrite map_map in Hin. apply in_map_iff in Hin. destruct Hin as [q [Eq _]].
    unfold col_eq_to_kb, ts_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
    injection Eq as <- <- <-.
    apply (ts_side_not_inr (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fkd := Fk2d) (Attd := Att2d) (Gend := Gend) (Skd := Skd) (Objd := Objd) (End := En2d) (inst_collage J) [] (ts_eq_ctx q) (ts_eq_lhs q) e objlits_nil).
    rewrite app_nil_r. exact Hl.
  Qed.

  (* The equations of G: schema part, typeside part, instance part. *)
  Lemma G_eqs_split : forall x, In x (kb_eqs G) ->
    In x (map col_eq_to_kb (map sch_eq_to_col (sch_eqs (inst_sch J)))) \/
    In x (map col_eq_to_kb (map ts_eq_to_col (ts_eqs (sch_ts (inst_sch J))))) \/
    In x (map col_eq_to_kb (map inst_eq_to_col (inst_eqs J))).
  Proof.
    intros x H.
    change (kb_eqs G) with (map col_eq_to_kb (col_eqs (inst_collage J))) in H.
    unfold inst_collage, sch_collage in H. cbn [col_eqs] in H.
    rewrite !map_app, !in_app_iff in H. tauto.
  Qed.

  (* EQ (as in Section RK), given EQ on the schema part. *)
  Lemma EQ_of_sch :
    (forall c l r e rho a a',
      In (c, l, r) (map col_eq_to_kb (map sch_eq_to_col (sch_eqs (inst_sch J)))) ->
      ctx_declared G c ->
      srtG c l = Some (inr e) -> srtG c r = Some (inr e) ->
      validM rho c -> denM rho l a -> denM rho r a' -> PI a a') ->
    forall c l r e rho a a',
      In (c, l, r) (kb_eqs G) -> ctx_declared G c ->
      srtG c l = Some (inr e) -> srtG c r = Some (inr e) ->
      validM rho c -> denM rho l a -> denM rho r a' -> PI a a'.
  Proof.
    intros Hsch c l r e rho a a' Hin Hc Hl Hr Hv Ha Ha'.
    destruct (G_eqs_split _ Hin) as [H|[H|H]].
    - exact (Hsch c l r e rho a a' H Hc Hl Hr Hv Ha Ha').
    - exfalso. exact (EQ_ts c l r e H Hl).
    - exact (EQ_inst c l r e rho a a' H Hc Hl Hr Hv Ha Ha').
  Qed.
End RH.

Print Assumptions EQ_inst.
Print Assumptions EQ_ts.
Print Assumptions EQ_of_sch.
