(* Helpers for piece sigma-pw-reflect (part PL): the obligation K1 of
   Section RK (sigma_pw_reflect_k.v), through the path lemma PL. No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_instance_check Spec.base_collage
  Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_mapping_eqs Spec.sigma_pointwise.
From CqlCoq Require Import Proofs.base_term_type Proofs.base_decide_sound Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pw_trans_sort
  Proofs.sigma_pw_reflect_sem Proofs.sigma_pw_reflect_tab Proofs.sigma_pw_reflect_m1
  Proofs.sigma_pw_reflect_j.
From CqlCoq Require Proofs.base_map_comp.
From CqlCoq Require Proofs.sigma_pw_trans_prov Proofs.sigma_pw_onto.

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

(* Monotonicity of sorts and provable equality in the literal list. *)
Section PVL.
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

  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma ksL_mono : forall (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) L1 L2,
    incl L1 L2 -> forall c t s,
    ksort (kb_syms (with_lits th L1)) c t = Some s ->
    ksort (kb_syms (with_lits th L2)) c t = Some s.
  Proof.
    intros th L1 L2 Hi c t s H. eapply ksort_mono; [|exact H].
    intros h e He. exact (lk_lits_mono (kb_syms th) L1 L2 Hi h e He).
  Qed.

  Lemma pvL_mono : forall (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) L1 L2,
    incl L1 L2 -> forall c t u,
    PV (with_lits th L1) c t u -> PV (with_lits th L2) c t u.
  Proof.
    intros th L1 L2 Hi c t u H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c l r s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u u' s _ IH H1 H2 | c k u u' s _ IH H1 H2
                   | gamma theta t t' sigma _ IH Hd Hm
                   | c | c t u ts us _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ =>
        provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End
          (with_lits th L2) c ts us);
      unfold sort_of in *.
    - apply pv_refl with (s := s); [exact Hd | eapply ksL_mono; eassumption].
    - apply pv_symm, IH.
    - eapply pv_trans; eassumption.
    - apply pv_ax with (s := s);
        [exact Hin | exact Hd
        | eapply ksL_mono; eassumption | eapply ksL_mono; eassumption].
    - apply pv_sym with (s := s);
        [exact Hd | exact IH | eapply ksL_mono; eassumption
        | eapply ksL_mono; eassumption].
    - apply pv_att with (s := s);
        [exact IH | eapply ksL_mono; eassumption | eapply ksL_mono; eassumption].
    - apply pv_fk with (s := s);
        [exact IH | eapply ksL_mono; eassumption | eapply ksL_mono; eassumption].
    - apply pv_subst with (theta := theta); [exact IH | exact Hd |].
      unfold ctx_morphism, sort_of in *. intros x s Hx.
      eapply ksL_mono; [exact Hi|]. apply Hm. exact Hx.
    - apply pa_nil.
    - apply pa_cons; assumption.
  Qed.

  Lemma ks_var1 : forall syms (v : V) (s : Ty + En),
    ksort syms [(v, s)] (t_var v) = Some s.
  Proof.
    intros syms v s. cbn. destruct (Vd v v) as [_|C]; [reflexivity|].
    exfalso. apply C. reflexivity.
  Qed.
End PVL.

(* Entity-sorted schema terms: substitution and lifting. *)
Section SchE.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Local Abbreviation Ed := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation stm := (term V Ty Sym Fk Att Empty_set Empty_set Obj).
  Variable S : schema V Ty En Sym Fk Att Obj.
  Local Notation ksS L c t :=
    (kb_sort Vd Tyd Symd Fkd Attd Ed Ed Objd End
       (kb_syms (with_lits (sch_theory S) L)) c t).
  Local Notation lift t := (col_sch_lift (Gen := Gen) (Sk := Sk) t).

  Lemma ks_subst1 : forall L (t : stm) (v : V) x y c (t0 : stm),
    ksS L [(v, inr x)] t = Some (inr y) -> ksS L c t0 = Some (inr x) ->
    ksS L c (tm_subst (fun _ => t0) t) = Some (inr y).
  Proof.
    intros L t. induction t as [z|f args|a u IH|k u IH|g|g|o ty];
      intros v x y c t0 H H0;
      destruct (ent_cases S L _ _ _ H) as [[x' E]|[k' [u' [e1 [E [H1 H2]]]]]];
      try discriminate.
    - apply lookup1 in H. destruct H as [_ E2]. injection E2 as ->.
      cbn [tm_subst]. exact H0.
    - injection E as <- <-. cbn [tm_subst].
      apply (ksort_fk_intro _ _ _ _ (inr e1)).
      + rewrite fkS, H2. reflexivity.
      + exact (IH _ _ _ _ _ H1 H0).
  Qed.

  Lemma comp_e : forall L c (t : stm) e (h : stm) (b : tm),
    ksS L c t = Some (inr e) ->
    tm_subst (fun _ => b) (lift (tm_subst (fun _ => h) t)) =
    tm_subst (fun _ => tm_subst (fun _ => b) (lift h)) (lift t).
  Proof.
    intros L c t. induction t as [z|f args|a u IH|k u IH|g|g|o ty];
      intros e h b H;
      destruct (ent_cases S L _ _ _ H) as [[x' E]|[k' [u' [e1 [E [H1 H2]]]]]];
      try discriminate.
    - reflexivity.
    - injection E as <- <-. cbn [tm_subst col_sch_lift].
      rewrite (IH _ h b H1). reflexivity.
  Qed.
End SchE.

Lemma lift_ap' {V Ty Sym Fk Att Gen Sk Obj : Type} :
  forall p (r : term V Ty Sym Fk Att Empty_set Empty_set Obj),
  col_sch_lift (Gen := Gen) (Sk := Sk) (apply_path p r) =
  apply_path p (col_sch_lift (Gen := Gen) (Sk := Sk) r).
Proof.
  induction p as [|k p IH]; intros r; [reflexivity|].
  change (apply_path (k :: p) r) with (apply_path p (t_fk k r)).
  change (apply_path (k :: p) (col_sch_lift (Gen := Gen) (Sk := Sk) r))
    with (apply_path p (t_fk k (col_sch_lift (Gen := Gen) (Sk := Sk) r))).
  rewrite IH. reflexivity.
Qed.

(* Translation commutes with substitution, on entity-sorted terms. *)
Section TrSub.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1, {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Local Abbreviation Ed := Spec.base_mapping_eqs.empty_set_eq_dec.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

  Lemma TRSUB : forall L c (t : term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj) e g0 h0 h',
    kb_sort Vd Tyd Symd Fk1d Att1d Ed Ed Objd En1d
       (kb_syms (with_lits (sch_theory (map_src M)) L)) c t = Some (inr e) ->
    trans_sch Vd Fk1d Att1d M t = tr_ok h' ->
    trans_sch Vd Fk1d Att1d M g0 = tr_ok h0 ->
    trans_sch Vd Fk1d Att1d M (tm_subst (fun _ => g0) t) =
      tr_ok (tm_subst (fun _ => h0) h').
  Proof.
    intros L c t. induction t as [z|f args|a u IH|k u IH|g|g|o ty];
      intros e g0 h0 h' H Ht H0;
      destruct (ent_cases (map_src M) L _ _ _ H) as [[x' E]|[k' [u' [e1 [E [H1 H2]]]]]];
      try discriminate.
    - unfold trans_sch in Ht. cbn in Ht. injection Ht as <-. exact H0.
    - injection E as <- <-. unfold trans_sch in *. cbn [map_trans_term] in Ht.
      destruct (map_trans_term Vd Fk1d Att1d M u) as [r|er] eqn:Eu; [|discriminate].
      destruct (map_fk_img Fk1d M k) as [[st p]|] eqn:Ek; [|discriminate].
      injection Ht as <-. cbn [tm_subst map_trans_term].
      rewrite (IH _ _ _ r H1 eq_refl H0), Ek.
      rewrite Proofs.sigma_pw_trans_prov.ap_subst. reflexivity.
  Qed.
End TrSub.

Section RPL.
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
  Variable Hwf : map_wf java_tys obj_test v M.
  Variable HsS : sch_wf java_tys obj_test (map_src M).
  Variable Hdopf : is_dopf Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd
    java_tys obj_test M.
  Variable Hiwf : inst_wf java_tys obj_test I.
  Variable Hsch : inst_sch I = map_src M.

  Local Abbreviation Ed := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation stm1 := (term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj).
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation img := (map_en_img En1d M).
  Local Abbreviation tr := (map_trans_term Vd Fk1d Att1d M).
  Local Notation PI a b :=
    (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F [] a b).
  Local Notation TD L := (with_lits (sch_theory (map_dst M)) L).
  Local Notation ksD L c t :=
    (kb_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d (kb_syms (TD L)) c t).
  Local Notation ksS L c t :=
    (kb_sort Vd Tyd Symd Fk1d Att1d Ed Ed Objd En1d
       (kb_syms (with_lits (sch_theory (map_src M)) L)) c t).
  Local Notation PD L c a b :=
    (provable Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d (TD L) c a b).
  Local Notation LSD c f s :=
    (lit_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d
       (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M)) c f s).
  Local Notation LIFT c c2 f s2 s1 g :=
    (is_lift Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd java_tys obj_test M
       c c2 v f s2 s1 g).
  Local Notation lift t := (col_sch_lift (Gen := Gen) (Sk := Sk) t).
  Local Abbreviation GiM := (@GiJ V Ty Sym En1 Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd I).
  Local Abbreviation FiM := (@FiJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd java_tys obj_test v M I).
  Local Abbreviation denM := (den tm1 GiM FiM).

  Lemma PIr' : forall a s, ks1 S1 [] a = Some s -> PI a a.
  Proof.
    intros a s H. apply pv_refl with (s := s).
    - intros x y Hx. destruct Hx.
    - exact H.
  Qed.

  Lemma PIs' : forall a b, PI a b -> exists s, ks1 S1 [] a = Some s /\ ks1 S1 [] b = Some s.
  Proof.
    intros a b H.
    destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F [] a b H)
      as [_ [s [E1 E2]]].
    exists s. split; assumption.
  Qed.

  Lemma PItr' : forall a b c, PI a b -> PI b c -> PI a c.
  Proof. intros a b c H1 H2. eapply pv_trans; eassumption. Qed.

  Lemma ens' : forall (b : tm1) s, ks1 S1 [] b = Some (inr s) ->
    In s (sch_ens (map_src M)).
  Proof.
    intros b s H. exact (ens_of java_tys obj_test M I HsS Hiwf Hsch b s H).
  Qed.

  (* The sort of a foreign key applied to the variable, in the target. *)
  Lemma fk_res2 : forall L c k e1 e2 s2 (u : stm2),
    assoc_lookup Fk2d k (sch_fks (map_dst M)) = Some (e1, e2) ->
    ksD L c (t_fk k u) = Some s2 -> s2 = inr e2.
  Proof.
    intros L c k e1 e2 s2 u Hk H. apply ksort_fk_inv in H.
    destruct H as [s3 [H _]]. rewrite fkS, Hk in H. injection H as _ <-. reflexivity.
  Qed.

  (* The path lemma. *)
  Lemma PL : forall (f : stm2) e2 s0 c2 (b0 : tm1) (rho : V -> tm1 -> Prop) s1
      (g : stm1) a,
    LSD [(v, inr c2)] f (inr e2) ->
    ks1 S1 [] b0 = Some (inr s0) -> img s0 = Some c2 ->
    LIFT s0 c2 f (inr e2) s1 g ->
    (forall b, rho v b -> PI b b0) ->
    denM rho (lift f) a ->
    PI a (tm_subst (fun _ => b0) (lift g)).
  Proof.
    intros f. induction f as [x|fs args|at0 u IH|k f' IH|gg|gg|o ty];
      intros e2 s0 c2 b0 rho s1 g a Hf Hb0 Hi Hl Hrho Hd;
      pose proof Hf as [L2 [HF2 Hs2]]; unfold sort_of in Hs2;
      destruct (ent_cases (map_dst M) L2 _ _ _ Hs2)
        as [[x' E]|[k' [u' [e1 [E [H1 H2]]]]]];
      try discriminate.
    - (* variable *)
      apply lookup1 in Hs2. destruct Hs2 as [-> E2]. injection E2 as ->.
      cbn [col_sch_lift den] in Hd.
      pose proof Hl as [_ [_ [h [_ [Lp [HFp Hp]]]]]].
      destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp)
        as [Hcd _].
      assert (Htriv : LIFT s0 c2 (t_var v) (inr c2) (inr s0) (t_var v)).
      { split; [|split].
        - exists []. split; [constructor|]. unfold sort_of. apply ks_var1.
        - unfold sort_img. rewrite Hi. reflexivity.
        - exists (t_var v). split; [reflexivity|].
          exists Lp. split; [exact HFp|].
          apply pv_refl with (s := inr c2); [exact Hcd|].
          unfold sort_of. apply ks_var1. }
      destruct (proj2 (Hdopf s0 c2 v _ _ (ens' _ _ Hb0) Hi Hf) _ _ _ _ Htriv Hl)
        as [<- [L3 [_ HP]]].
      pose proof (m1_cor (Gend := Gend) (Skd := Skd) (map_src M) I Hsch L3 v s0
                    (t_var v) g s0 b0 b0 HP (ks_var1 _ _ _) Hb0 (PIr' _ _ Hb0)) as Hm.
      exact (PItr' _ _ _ (Hrho a Hd) Hm).
    - (* foreign key *)
      injection E as <- <-.
      cbn [col_sch_lift den] in Hd. destruct Hd as [b [Hdb HFi]].
      assert (Hf' : LSD [(v, inr c2)] f' (inr e1)).
      { exists L2. split; [exact HF2 | exact H1]. }
      destruct (proj1 (Hdopf s0 c2 v _ _ (ens' _ _ Hb0) Hi Hf')) as (s1' & g0 & Hl0).
      pose proof Hl0 as [[La0 [_ Hsg0]] [Hsi0 [h0 [Ht0 [La [HFa Hpa]]]]]].
      destruct s1' as [ty|x]; [unfold sort_img in Hsi0; discriminate|].
      assert (Hix : img x = Some e1).
      { unfold sort_img in Hsi0. destruct (map_en_img En1d M x) as [e'|];
          [injection Hsi0 as ->; reflexivity | discriminate]. }
      unfold sort_of in Hsg0.
      set (b1 := tm_subst (fun _ => b0) (lift g0)).
      assert (Hb1 : ks1 S1 [] b1 = Some (inr x)).
      { apply (sortT (Gend := Gend) (Skd := Skd) (map_src M) I Hsch La0 [(v, inr s0)] g0 x
                 (fun _ => b0) [] Hsg0).
        intros y e' Hy. apply lookup1 in Hy. destruct Hy as [_ E]. injection E as ->.
        exact Hb0. }
      pose proof (IH e1 s0 c2 b0 rho (inr x) g0 b Hf' Hb0 Hi Hl0 Hrho Hdb) as HIH.
      fold b1 in HIH.
      destruct HFi as (s0' & c2' & s2' & s1'' & g' & Hb' & Hi' & Hf'' & Hl' & Hp').
      destruct (PIs' _ _ HIH) as [s5 [E1 E2]]. rewrite Hb' in E1. rewrite Hb1 in E2.
      rewrite <- E1 in E2. injection E2 as E2. subst s0'.
      rewrite Hix in Hi'. injection Hi' as Hi'. subst c2'.
      assert (Es2 : s2' = inr e2).
      { destruct Hf'' as [L5 [_ H5]]. unfold sort_of in H5.
        exact (fk_res2 _ _ _ _ _ _ _ H2 H5). }
      subst s2'.
      pose proof Hl' as [[Lb0 [_ Hsg']] [Hsi' [h' [Ht' [Lb [HFb Hpb]]]]]].
      destruct s1'' as [ty|y]; [unfold sort_img in Hsi'; discriminate|].
      unfold sort_of in Hsg'.
      (* the composite lift *)
      destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpa)
        as [Hcd [s6 [E3 E4]]].
      unfold sort_of in E3, E4.
      rewrite (ent_L (map_dst M) L2 La _ _ _ H1) in E4. injection E4 as <-.
      assert (Hsk : ksS [] [(v, inr s0)] (tm_subst (fun _ => g0) g') = Some (inr y)).
      { exact (ks_subst1 (map_src M) [] g' v x y [(v, inr s0)] g0
                 (ent_L (map_src M) Lb0 [] _ _ _ Hsg')
                 (ent_L (map_src M) La0 [] _ _ _ Hsg0)). }
      assert (Hlk : LIFT s0 c2 (t_fk k f') (inr e2) (inr y) (tm_subst (fun _ => g0) g')).
      { split; [|split].
        - exists []. split; [constructor|]. exact Hsk.
        - exact Hsi'.
        - exists (tm_subst (fun _ => h0) h'). split.
          + exact (TRSUB M Lb0 _ g' y g0 h0 h' Hsg' Ht' Ht0).
          + exists (La ++ Lb). split; [apply Forall_app; split; assumption|].
            assert (Hh0 : ksD (La ++ Lb) [(v, inr c2)] h0 = Some (inr e1)).
            { eapply ksL_mono; [|exact E3]. apply incl_appl, incl_refl. }
            assert (Hmor : ctx_morphism Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d
                      (TD (La ++ Lb)) [(v, inr c2)] [(v, inr e1)] (fun _ => h0)).
            { intros z s Hz. unfold sort_of in Hz |- *. apply lookup1 in Hz.
              destruct Hz as [_ ->]. exact Hh0. }
            assert (Pb : PD (La ++ Lb) [(v, inr e1)] h' (t_fk k (t_var v))).
            { eapply pvL_mono; [|exact Hpb]. apply incl_appr, incl_refl. }
            assert (Pa : PD (La ++ Lb) [(v, inr c2)] h0 f').
            { eapply pvL_mono; [|exact Hpa]. apply incl_appl, incl_refl. }
            pose proof (pv_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                          [(v, inr c2)] [(v, inr e1)] h' (t_fk k (t_var v))
                          (fun _ => h0) Pb Hcd Hmor) as P1.
            cbn [tm_subst] in P1.
            eapply pv_trans; [exact P1|].
            apply pv_fk with (s := inr e2); [exact Pa | |];
              unfold sort_of; apply (ksort_fk_intro _ _ _ _ (inr e1));
              try (rewrite fkS, H2; reflexivity).
            * exact Hh0.
            * exact (ent_L (map_dst M) L2 (La ++ Lb) _ _ _ H1). }
      destruct (proj2 (Hdopf s0 c2 v _ _ (ens' _ _ Hb0) Hi Hf) _ _ _ _ Hlk Hl)
        as [_ [L3 [_ HP]]].
      pose proof (m1_cor (Gend := Gend) (Skd := Skd) (map_src M) I Hsch L3 v s0
                    (tm_subst (fun _ => g0) g') g y b0 b0 HP
                    (ent_L (map_src M) [] L3 _ _ _ Hsk) Hb0 (PIr' _ _ Hb0)) as Hm.
      rewrite (comp_e (map_src M) Lb0 _ g' y g0 b0 Hsg') in Hm. fold b1 in Hm.
      destruct (proj2 (Hdopf x e1 v _ _ (ens' _ _ Hb') Hix Hf'') _ _ _ _ Hl' Hl')
        as [_ [Lc [_ HPc]]].
      pose proof (m1_cor (Gend := Gend) (Skd := Skd) (map_src M) I Hsch Lc v x
                    g' g' y b b1 HPc (ent_L (map_src M) Lb0 Lc _ _ _ Hsg') Hb' HIH) as Hm2.
      exact (PItr' _ _ _ Hp' (PItr' _ _ _ Hm2 Hm)).
  Qed.

  (* K1 of Section RK. *)
  Lemma K1_proof : forall (u : tm1) s (w : tm2) rho a,
    ks1 S1 [] u = Some (inr s) -> tr u = tr_ok w -> denM rho w a -> PI a u.
  Proof.
    intros u. induction u as [x|fs args|at0 u' IH|k u' IH|gg|gg|o ty];
      intros s w rho a Hs Hw Ha;
      destruct (Proofs.sigma_pw_trans_prov.shape1 M I Hsch [] _ _ Hs)
        as [[x' E]|[[k' [u'' [a1 [E [Hk Hu]]]]]|[g' [E Hg]]]];
      try discriminate;
      try (cbn in Hs; discriminate).
    - (* foreign key *)
      injection E as <- <-.
      destruct (fk_step' (En1d := En1d) (Fk1d := Fk1d) java_tys obj_test v M Hwf k a1 s Hk)
        as [st [path [t2 [Hfk [Hsa [Hb2 Hhs]]]]]].
      cbn [map_trans_term] in Hw.
      destruct (tr u') as [r|er] eqn:Er; [|discriminate].
      rewrite Hfk in Hw. injection Hw as <-.
      set (f := apply_path path (t_var v) : stm2).
      assert (Ef : apply_path path r = tm_subst (fun _ => r) (lift f)).
      { unfold f. rewrite lift_ap', Proofs.sigma_pw_trans_prov.ap_subst. reflexivity. }
      rewrite Ef in Ha. apply den_subst in Ha.
      destruct (pathA obj_test (dst_decls java_tys M) path (t_var v) _ _ Hhs)
        as [e0 [Hv Hp]].
      destruct (my_hs_var1 obj_test (dst_decls java_tys M) _ _ _ _ Hv) as [_ E2].
      injection E2 as E2. subst e0.
      assert (Hf : LSD [(v, inr st)] f (inr t2)).
      { exists []. split; [constructor|]. unfold sort_of, f.
        apply (pathB _ (sch_fks (map_dst M))) with (e0 := st); [| exact Hp | apply ks_var1].
        intros k0 a0 b0 Hm. rewrite fkS.
        apply (maps_to_lookup Fk2d) in Hm. rewrite Hm. reflexivity. }
      assert (Hl : LIFT a1 st f (inr t2) (inr s) (t_fk k (t_var v))).
      { destruct (proj1 (Hdopf a1 st v _ _ (ens' _ _ Hu) Hsa Hf)) as (s9 & g9 & Hl9).
        destruct Hl9 as [_ [_ [h9 [_ [L9 [HF9 Hp9]]]]]].
        destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp9)
          as [Hcd [s8 [_ E8]]].
        split; [|split].
        - exists []. split; [constructor|]. unfold sort_of.
          apply (ksort_fk_intro _ _ _ _ (inr a1)); [rewrite fkS, Hk; reflexivity|].
          apply ks_var1.
        - unfold sort_img. rewrite Hb2. reflexivity.
        - exists f. split.
          + unfold trans_sch. cbn [map_trans_term]. rewrite Hfk. reflexivity.
          + exists L9. split; [exact HF9|].
            apply pv_refl with (s := s8); [exact Hcd | exact E8]. }
      refine (PL f t2 a1 st u' (fun x => denM rho ((fun _ : V => r) x)) (inr s)
                (t_fk k (t_var v)) a Hf Hu Hsa Hl _ Ha).
      intros b Hb. exact (IH _ r _ _ Hu eq_refl Hb).
    - (* generator *)
      injection E as <-. cbn in Hw. injection Hw as <-. exact Ha.
  Qed.
End RPL.
