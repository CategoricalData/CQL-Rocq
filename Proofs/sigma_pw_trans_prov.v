(* Proof for piece sigma-pw-trans-prov. Statement: Spec/sigma_pw_trans_prov.v. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise Spec.sigma_pw_trans_prov.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.base_decide_sound
  Proofs.sigma_pw_trans_sort.
From CqlCoq Require Proofs.delta_inst_provable.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Gen.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  Lemma ap_fk : forall p k (a : tm),
    apply_path p (t_fk k a) = apply_path (k :: p) a.
  Proof. reflexivity. Qed.

  Lemma ap_subst : forall (sg : V -> tm) p (a : tm),
    tm_subst sg (apply_path p a) = apply_path p (tm_subst sg a).
  Proof.
    intros sg p. induction p as [|k p IH]; intros a; [reflexivity|].
    rewrite <- ap_fk. rewrite IH. reflexivity.
  Qed.
End Gen.

Lemma F2_in {A B : Type} (R : A -> B -> Prop) l1 l2 a :
  Forall2 R l1 l2 -> In a l1 -> exists b, In b l2 /\ R a b.
Proof.
  intros H; induction H as [|x y l1' l2' Hxy _ IH]; intros Hin; [destruct Hin|].
  destruct Hin as [<-|Hin].
  - exists y. split; [left; reflexivity | exact Hxy].
  - destruct (IH Hin) as [b [Hb Hr]]. exists b. split; [right; exact Hb | exact Hr].
Qed.

Section Main.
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
  Variable fk_var : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable Hwf : map_wf java_tys obj_test fk_var M.
  Variable Hsch : inst_sch I = map_src M.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hg : Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img En1d M (snd p) = Some (snd p'))
          (inst_gens I) (inst_gens J).

  Variable Heqs : Forall2
       (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
            (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
          map_trans_term Vd Fk1d Att1d M (ieq_lhs q) = tr_ok (ieq_lhs q') /\
          map_trans_term Vd Fk1d Att1d M (ieq_rhs q) = tr_ok (ieq_rhs q'))
       (inst_eqs I) (inst_eqs J).

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation G := (col_to_kb (inst_collage J)).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation S2 := (kb_syms (col_to_kb (inst_collage J))).
  Local Abbreviation PV1 := (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation PV2 := (provable Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation tr := (map_trans_term Vd Fk1d Att1d M).
  Local Abbreviation img := (map_en_img En1d M).
  Local Abbreviation CL1 := (ctx_lookup V Ty En1 Vd).
  Local Abbreviation CL2 := (ctx_lookup V Ty En2 Vd).

  (* ---- entity-sorted terms of I's collage ---- *)

  Lemma shape1 : forall c (t : tm1) e, ks1 S1 c t = Some (inr e) ->
    (exists x, t = t_var x) \/
    (exists k u a, t = t_fk k u /\
       assoc_lookup Fk1d k (sch_fks (map_src M)) = Some (a, e) /\
       ks1 S1 c u = Some (inr a)) \/
    (exists g, t = t_gen g /\ assoc_lookup Gend g (inst_gens I) = Some e).
  Proof.
    intros c t e H. destruct t as [x|f args|a arg|k arg|g|sk|o ty].
    - left. exists x. reflexivity.
    - exfalso. destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 _]].
      apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
    - exfalso. destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [H1 _]].
      apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
    - right; left. destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 H2]].
      rewrite ks_fk in H1.
      destruct (assoc_lookup Fk1d k (col_fks (inst_collage I))) as [[a b]|] eqn:E;
        [|discriminate].
      inversion H1; subst.
      change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)) in E.
      rewrite Hsch in E.
      exists k, arg, a. split; [reflexivity|]. split; [exact E | exact H2].
    - right; right. cbn [kb_sort] in H. rewrite ks_gen in H.
      destruct (assoc_lookup Gend g (col_gens (inst_collage I))) as [e0|] eqn:E;
        [|discriminate].
      cbn in H. inversion H; subst. exists g. split; [reflexivity | exact E].
    - exfalso. cbn [kb_sort] in H.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h_sk Ty Sym Fk1 Att1 Gen Sk Obj sk)
        S1) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss; [|discriminate]. injection H as H.
      apply lk_in in E. subst r.
      destruct (mem_inr _ _ _ _ E) as [[g E1]|[k E1]]; discriminate.
    - exfalso. apply ksort_obj_inv in H. apply lk_in in H.
      destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.

  (* ---- the image of a context: its entity variables, entities mapped ---- *)

  Definition drop (x : V) (l : list (V * (Ty + En2))) : list (V * (Ty + En2)) :=
    filter (fun p => if Vd (fst p) x then false else true) l.

  Fixpoint ec (c : list (V * (Ty + En1))) : list (V * (Ty + En2)) :=
    match c with
    | [] => []
    | (x, inl _) :: c' => drop x (ec c')
    | (x, inr e) :: c' =>
        match img e with
        | Some e2 => (x, inr e2) :: ec c'
        | None => drop x (ec c')
        end
    end.

  Lemma cl_drop x y l : CL2 x (drop y l) = if Vd x y then None else CL2 x l.
  Proof.
    unfold drop. induction l as [|[z s] l IH]; simpl.
    - destruct (Vd x y); reflexivity.
    - destruct (Vd z y) as [E1|N1]; simpl.
      + subst z. etransitivity; [exact IH|].
        destruct (Vd x y); reflexivity.
      + destruct (Vd x z) as [E2|N2].
        * subst x. destruct (Vd z y); [contradiction|reflexivity].
        * etransitivity; [exact IH|]. destruct (Vd x y); reflexivity.
  Qed.

  Lemma cl_ec x c : CL2 x (ec c) =
    match CL1 x c with
    | Some (inr e) => match img e with Some e2 => Some (inr e2) | None => None end
    | _ => None
    end.
  Proof.
    induction c as [|[y [ty|e]] c IH]; cbn [ec].
    - reflexivity.
    - transitivity (if Vd x y then None else CL2 x (ec c)); [apply cl_drop|].
      cbn [ctx_lookup]. destruct (Vd x y); [reflexivity|exact IH].
    - destruct (img e) as [e2|] eqn:E; cbn [ctx_lookup];
        [|transitivity (if Vd x y then None else CL2 x (ec c)); [apply cl_drop|]];
        destruct (Vd x y);
        [cbn beta iota; rewrite ?E; reflexivity | exact IH
        |cbn beta iota; rewrite ?E; reflexivity | exact IH].
  Qed.

  Lemma in_drop x s y l : In (x, s) (drop y l) -> In (x, s) l.
  Proof. unfold drop. intro H. apply filter_In in H. apply H. Qed.

  Lemma in_ec x s c : In (x, s) (ec c) ->
    exists e e2, s = inr e2 /\ In (x, inr e) c /\ img e = Some e2.
  Proof.
    induction c as [|[y [ty|e]] c IH]; cbn [ec]; intro H.
    - destruct H.
    - apply in_drop in H. destruct (IH H) as (e & e2 & -> & Hin & He).
      exists e, e2. split; [reflexivity|]. split; [right; exact Hin | exact He].
    - destruct (img e) as [e2|] eqn:E.
      + destruct H as [H|H].
        * inversion H; subst. exists e, e2. split; [reflexivity|].
          split; [left; reflexivity | exact E].
        * destruct (IH H) as (e' & e2' & -> & Hin & He).
          exists e', e2'. split; [reflexivity|]. split; [right; exact Hin | exact He].
      + apply in_drop in H. destruct (IH H) as (e' & e2' & -> & Hin & He).
        exists e', e2'. split; [reflexivity|]. split; [right; exact Hin | exact He].
  Qed.

  Lemma ec_decl c : ctx_declared G (ec c).
  Proof.
    intros x s Hin. destruct (in_ec _ _ _ Hin) as (e & e2 & -> & _ & He).
    cbn [col_to_kb kb_tys]. unfold kb_tys_of. apply in_app_iff. right. apply in_map.
    change (col_ens (inst_collage J)) with (sch_ens (inst_sch J)). rewrite HJ.
    pose proof Hwf as Hw. destruct Hw as [_ [_ [_ [W4 _]]]].
    apply (W4 e e2). apply maps_to_in. apply (lk_some En1d). exact He.
  Qed.

  Lemma img_src e : In (inr e) (kb_tys F) -> exists e2, img e = Some e2.
  Proof.
    cbn [col_to_kb kb_tys]. unfold kb_tys_of. intro H.
    apply in_app_iff in H as [H|H]; apply in_map_iff in H as [z [Hz Hin]];
      [discriminate|].
    injection Hz as ->.
    change (col_ens (inst_collage I)) with (sch_ens (inst_sch I)) in Hin.
    rewrite Hsch in Hin.
    pose proof Hwf as Hw. destruct Hw as [_ [_ [_ [_ [_ [_ [W7 _]]]]]]].
    destruct (has_key_lookup En1d _ _ (W7 _ Hin)) as [e2 He2].
    exists e2. unfold map_en_img. exact He2.
  Qed.

  Lemma cl_in1 x s c : CL1 x c = Some s -> In (x, s) c.
  Proof.
    induction c as [|[y s'] c IH]; cbn [ctx_lookup]; intro H; [discriminate|].
    destruct (Vd x y); [inversion H; subst; left; reflexivity|right; auto].
  Qed.

  Lemma img_ex c t e : ctx_declared F c -> ks1 S1 c t = Some (inr e) ->
    exists e2, img e = Some e2.
  Proof.
    intros Hd H.
    destruct (shape1 _ _ _ H) as [(x & ->)|[(k & u & a & -> & Hk & Hu)|(g & -> & Hg')]].
    - cbn [kb_sort] in H. apply img_src. apply (Hd x). apply cl_in1. exact H.
    - destruct (fk_step' (En1d := En1d) java_tys obj_test fk_var M Hwf k a e Hk)
        as [st [path [t2 [_ [_ [Hb2 _]]]]]].
      exists t2. exact Hb2.
    - destruct (lk_gen_forall2 _ img _ _ Hg g e Hg') as [e' [_ E3]].
      exists e'. exact E3.
  Qed.

  Lemma HLJ : forall k a b, maps_to (sch_fks (map_dst M)) k (a, b) ->
    sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd
      (h_fk Ty Sym Fk2 Att2 Gen Sk Obj k) S2 = Some ([inr a], inr b).
  Proof.
    intros k a b Hm. rewrite ks_fk.
    change (col_fks (inst_collage J)) with (sch_fks (inst_sch J)).
    rewrite HJ. apply (maps_to_lookup Fk2d) in Hm. rewrite Hm. reflexivity.
  Qed.

  Lemma TS : forall (t : tm1) c e e2, ks1 S1 c t = Some (inr e) -> img e = Some e2 ->
    exists w, tr t = tr_ok w /\ ks2 S2 (ec c) w = Some (inr e2).
  Proof.
    intros t. induction t as [x|f args|a arg IH|k arg IH|g|sk|o ty];
      intros c e e2 H Ht;
      destruct (shape1 _ _ _ H) as [(x' & Ex)|[(k' & u & a' & Ex & Hk & Hu)|(g' & Ex & Hg')]];
      try discriminate.
    - inversion Ex; subst x'. exists (t_var x). split; [reflexivity|].
      cbn [kb_sort]. rewrite cl_ec. cbn [kb_sort] in H. rewrite H, Ht. reflexivity.
    - inversion Ex; subst k' u.
      destruct (fk_step' (En1d := En1d) java_tys obj_test fk_var M Hwf k a' e Hk)
        as [st [path [t2 [Hfk [Hsa [Hb2 Hhs]]]]]].
      rewrite Hb2 in Ht. injection Ht as <-.
      destruct (IH _ _ _ Hu Hsa) as [u' [Htr Hk']].
      exists (apply_path path u'). split.
      + cbn [map_trans_term]. rewrite Htr, Hfk. reflexivity.
      + destruct (pathA obj_test (dst_decls java_tys M) path (t_var fk_var) _ _ Hhs)
          as [e0 [Hv Hp]].
        destruct (my_hs_var1 obj_test (dst_decls java_tys M) _ _ _ _ Hv) as [_ E2].
        injection E2 as <-.
        exact (pathB S2 (sch_fks (map_dst M)) HLJ path e0 t2 u' (ec c) Hp Hk').
    - inversion Ex; subst g'.
      destruct (lk_gen_forall2 _ img _ _ Hg g e Hg') as [e' [E2 E3]].
      rewrite Ht in E3. injection E3 as <-.
      exists (t_gen g). split; [reflexivity|].
      cbn [kb_sort]. rewrite ks_gen.
      assert (E4 : assoc_lookup Gend g (col_gens (inst_collage J)) = Some e2)
        by exact E2.
      rewrite E4. reflexivity.
  Qed.

  (* ---- translation commutes with substitution on entity terms ---- *)

  Lemma TRS : forall (t : tm1) theta e (sg : V -> tm1) (sg' : V -> tm2),
    ks1 S1 theta t = Some (inr e) ->
    (forall x e0, CL1 x theta = Some (inr e0) -> tr (sg x) = tr_ok (sg' x)) ->
    forall w, tr t = tr_ok w -> tr (tm_subst sg t) = tr_ok (tm_subst sg' w).
  Proof.
    intros t. induction t as [x|f args|a arg IH|k arg IH|g|sk|o ty];
      intros theta e sg sg' H Hs w Hw;
      destruct (shape1 _ _ _ H) as [(x' & Ex)|[(k' & u & a' & Ex & Hk & Hu)|(g' & Ex & Hg')]];
      try discriminate.
    - cbn [map_trans_term] in Hw. injection Hw as <-. cbn [tm_subst].
      cbn [kb_sort] in H. exact (Hs x e H).
    - inversion Ex; subst k' u. cbn [map_trans_term] in Hw.
      destruct (tr arg) as [wu|err] eqn:Eu; [|discriminate].
      destruct (map_fk_img Fk1d M k) as [[st p]|] eqn:Ek; [|discriminate].
      injection Hw as <-. cbn [tm_subst map_trans_term].
      rewrite (IH theta a' sg sg' Hu Hs wu eq_refl), Ek. f_equal. symmetry. apply ap_subst.
    - cbn [map_trans_term] in Hw. injection Hw as <-. reflexivity.
  Qed.

  (* ---- foreign-key paths keep provable equality in J ---- *)

  Lemma PC : forall path c2 (a b : tm2) e0 e,
    pathty (sch_fks (map_dst M)) path e0 e ->
    PV2 G c2 a b -> ks2 S2 c2 a = Some (inr e0) -> ks2 S2 c2 b = Some (inr e0) ->
    PV2 G c2 (apply_path path a) (apply_path path b).
  Proof.
    induction path as [|k p IH]; intros c2 a b e0 e Hp H Ha Hb.
    - exact H.
    - destruct Hp as [e1 [Hm Hp]]. rewrite <- !ap_fk.
      apply (IH _ _ _ e1 e Hp).
      + apply pv_fk with (s := inr e1); [exact H| |]; unfold sort_of;
          eapply ksort_fk_intro; [exact (HLJ _ _ _ Hm) | exact Ha
                                 |exact (HLJ _ _ _ Hm) | exact Hb].
      + eapply ksort_fk_intro; [exact (HLJ _ _ _ Hm) | exact Ha].
      + eapply ksort_fk_intro; [exact (HLJ _ _ _ Hm) | exact Hb].
  Qed.

  Lemma WS1 c t t' : PV1 F c t t' ->
    ctx_declared F c /\ exists s, ks1 S1 c t = Some s /\ ks1 S1 c t' = Some s.
  Proof.
    intro H. exact (well_sorted_gen _ _ _ _ _ _ _ _ _
      Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d _ _ _ _ H).
  Qed.

  Lemma WS2 c t t' : PV2 G c t t' ->
    ctx_declared G c /\ exists s, ks2 S2 c t = Some s /\ ks2 S2 c t' = Some s.
  Proof.
    intro H. exact (well_sorted_gen _ _ _ _ _ _ _ _ _
      Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d _ _ _ _ H).
  Qed.

  Lemma ts_var_not_inr (c0 : list (V * Ty)) x e :
    CL1 x (ts_ctx_to_col c0) = Some (inr e) -> False.
  Proof.
    unfold ts_ctx_to_col. induction c0 as [|[y ty] c0 IH]; cbn [map ctx_lookup fst snd];
      intro H; [discriminate|].
    destruct (Vd x y); [discriminate | exact (IH H)].
  Qed.

  Lemma ts_lift_not_inr1 c0 (l0 : ts_term V Ty Sym Obj) e :
    ks1 S1 (ts_ctx_to_col c0) (col_ts_lift l0) = Some (inr e) -> False.
  Proof.
    intro H.
    destruct (shape1 _ _ _ H) as [(x & Ex)|[(k & u & a & Ex & _)|(g & Ex & _)]];
      destruct l0; cbn [col_ts_lift] in Ex;
      try match goal with a : Empty_set |- _ => destruct a end;
      try discriminate.
    inversion Ex; subst. cbn [col_ts_lift kb_sort] in H.
    exact (ts_var_not_inr _ _ _ H).
  Qed.

  Definition sch_case : Prop :=
    forall se e en2 w w',
      In se (sch_eqs (map_src M)) ->
      ks1 S1 [(sch_eq_var se, inr (sch_eq_en se))] (col_sch_lift (sch_eq_lhs se))
        = Some (inr e) ->
      ks1 S1 [(sch_eq_var se, inr (sch_eq_en se))] (col_sch_lift (sch_eq_rhs se))
        = Some (inr e) ->
      img (sch_eq_en se) = Some en2 ->
      tr (col_sch_lift (sch_eq_lhs se)) = tr_ok w ->
      tr (col_sch_lift (sch_eq_rhs se)) = tr_ok w' ->
      PV2 G [(sch_eq_var se, inr en2)] w w'.

  Lemma main (HSC : sch_case) : forall c t t', PV1 F c t t' ->
    forall e, ks1 S1 c t = Some (inr e) ->
    forall w w', tr t = tr_ok w -> tr t' = tr_ok w' -> PV2 G (ec c) w w'.
  Proof.
    intros c t t' H.
    induction H as [c t s Hd Hs | c t t' H IH | c t t' t'' H1 IH1 H2 IH2
                   | c l r s Hin Hd Hl Hr | c f ts us s Hd Hargs H1 H2
                   | c a u u' s H IH H1 H2 | c k u u' s H IH H1 H2
                   | gamma theta t t' sigma H IH Hd Hm];
      intros e He w w' Hw Hw'; unfold sort_of in *.
    - (* refl *)
      rewrite Hw in Hw'. injection Hw' as <-.
      destruct (img_ex c t e Hd He) as [e2 Hi].
      destruct (TS t c e e2 He Hi) as [w0 [Hw0 Hk]].
      rewrite Hw in Hw0. injection Hw0 as <-.
      apply pv_refl with (s := inr e2); [apply ec_decl | unfold sort_of; exact Hk].
    - (* symm *)
      destruct (WS1 _ _ _ H) as [_ [s [Hs1 Hs2]]].
      rewrite He in Hs2. injection Hs2 as <-.
      apply pv_symm. exact (IH e Hs1 w' w Hw' Hw).
    - (* trans *)
      destruct (WS1 _ _ _ H1) as [Hd [s [Hs1 Hs2]]].
      rewrite He in Hs1. injection Hs1 as <-.
      destruct (img_ex c t e Hd He) as [e2 Hi].
      destruct (TS t' c e e2 Hs2 Hi) as [wm [Hwm _]].
      eapply pv_trans; [exact (IH1 e He w wm Hw Hwm) | exact (IH2 e Hs2 wm w' Hwm Hw')].
    - (* ax *)
      rewrite He in Hl. injection Hl as <-.
      simpl in Hin. apply in_map_iff in Hin as [q [Hq Hin]].
      apply in_app_iff in Hin as [Hin|Hin]; [apply in_app_iff in Hin as [Hin|Hin]|].
      + (* a schema equation *)
        apply in_map_iff in Hin as [se [<- Hse]].
        unfold col_eq_to_kb, sch_eq_to_col in Hq. simpl in Hq. inversion Hq; subst c l r.
        assert (Hse' : In se (sch_eqs (map_src M))) by (rewrite <- Hsch; exact Hse).
        destruct (img_src (sch_eq_en se)) as [en2 Hen].
        { apply (Hd (sch_eq_var se)). left. reflexivity. }
        cbn [ec]. rewrite Hen.
        exact (HSC se e en2 w w' Hse' He Hr Hen Hw Hw').
      + (* a typeside equation *)
        exfalso. apply in_map_iff in Hin as [te [<- _]].
        unfold col_eq_to_kb, ts_eq_to_col in Hq. simpl in Hq. inversion Hq; subst c l r.
        exact (ts_lift_not_inr1 _ _ _ He).
      + (* an instance equation *)
        apply in_map_iff in Hin as [ie [<- Hie]].
        unfold col_eq_to_kb, inst_eq_to_col in Hq. simpl in Hq. inversion Hq; subst c l r.
        destruct (F2_in _ _ _ _ Heqs Hie) as [ie' [Hie' [El Er]]].
        rewrite El in Hw. injection Hw as <-. rewrite Er in Hw'. injection Hw' as <-.
        destruct (img_ex [] _ e Hd He) as [e2 Hi].
        destruct (TS _ [] e e2 He Hi) as [w0 [Hw0 Hk0]].
        rewrite El in Hw0. injection Hw0 as <-.
        destruct (TS _ [] e e2 Hr Hi) as [w1 [Hw1 Hk1]].
        rewrite Er in Hw1. injection Hw1 as <-.
        cbn [ec].
        apply pv_ax with (s := inr e2).
        * simpl. apply in_map_iff. exists (inst_eq_to_col ie'). split; [reflexivity|].
          apply in_app_iff. right. apply in_map. exact Hie'.
        * intros x s0 Hin0. destruct Hin0.
        * unfold sort_of. exact Hk0.
        * unfold sort_of. exact Hk1.
    - (* sym: not entity-sorted *)
      exfalso.
      destruct (shape1 _ _ _ He) as [(x & Ex)|[(k0 & u0 & a0 & Ex & _)|(g & Ex & _)]];
        discriminate.
    - (* att: not entity-sorted *)
      exfalso.
      destruct (shape1 _ _ _ He) as [(x & Ex)|[(k0 & u0 & a0 & Ex & _)|(g & Ex & _)]];
        discriminate.
    - (* fk *)
      destruct (shape1 _ _ _ He) as [(x & Ex)|[(k0 & u0 & a & Ex & Hk & Hu)|(g & Ex & _)]];
        try discriminate.
      inversion Ex; subst k0 u0.
      destruct (WS1 _ _ _ H) as [Hd [s0 [Hs1 Hs2]]].
      rewrite Hu in Hs1. injection Hs1 as <-.
      cbn [map_trans_term] in Hw, Hw'.
      destruct (tr u) as [wu|err] eqn:Eu; [|discriminate].
      destruct (tr u') as [wu'|err] eqn:Eu'; [|discriminate].
      destruct (map_fk_img Fk1d M k) as [[st p]|] eqn:Ek; [|discriminate].
      injection Hw as <-. injection Hw' as <-.
      destruct (fk_step' (En1d := En1d) java_tys obj_test fk_var M Hwf k a e Hk)
        as [st' [path [t2 [Hfk [Hsa [Hb2 Hhs]]]]]].
      rewrite Ek in Hfk. injection Hfk as <- <-.
      destruct (TS u c a st Hu Hsa) as [w0 [Hw0 Hk0]].
      rewrite Eu in Hw0. injection Hw0 as <-.
      destruct (TS u' c a st Hs2 Hsa) as [w1 [Hw1 Hk1]].
      rewrite Eu' in Hw1. injection Hw1 as <-.
      destruct (pathA obj_test (dst_decls java_tys M) p (t_var fk_var) _ _ Hhs)
        as [e0 [Hv Hp]].
      destruct (my_hs_var1 obj_test (dst_decls java_tys M) _ _ _ _ Hv) as [_ E2].
      injection E2 as <-.
      exact (PC _ (ec c) wu wu' _ t2 Hp (IH a Hu wu wu' eq_refl eq_refl) Hk0 Hk1).
    - (* subst *)
      destruct (WS1 _ _ _ H) as [Hdt [s [Hs1 Hs2]]].
      pose proof (sort_subst _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
                    _ gamma theta sigma Hm t) as A.
      unfold sort_of in A. rewrite Hs1 in A.
      rewrite (A ltac:(discriminate)) in He. injection He as ->.
      destruct (img_ex theta t e Hdt Hs1) as [e2 Hi].
      destruct (TS t theta e e2 Hs1 Hi) as [wt [Ewt _]].
      destruct (TS t' theta e e2 Hs2 Hi) as [wt' [Ewt' _]].
      set (sg' := fun x => match tr (sigma x) with tr_ok w0 => w0 | tr_err _ => t_var x end).
      assert (Hsg : forall x e0, CL1 x theta = Some (inr e0) -> tr (sigma x) = tr_ok (sg' x)).
      { intros x e0 Hx.
        assert (Hx2 : ks1 S1 gamma (sigma x) = Some (inr e0))
          by (apply (Hm x (inr e0)); exact Hx).
        destruct (img_ex gamma _ e0 Hd Hx2) as [e3 Hi3].
        destruct (TS _ gamma e0 e3 Hx2 Hi3) as [w0 [Ew0 _]].
        unfold sg'. rewrite Ew0. reflexivity. }
      rewrite (TRS t theta e sigma sg' Hs1 Hsg wt Ewt) in Hw. injection Hw as <-.
      rewrite (TRS t' theta e sigma sg' Hs2 Hsg wt' Ewt') in Hw'. injection Hw' as <-.
      apply pv_subst with (theta := ec theta).
      + exact (IH e Hs1 wt wt' Ewt Ewt').
      + apply ec_decl.
      + intros x s2 Hx. unfold sort_of in *. cbn [kb_sort] in Hx. rewrite cl_ec in Hx.
        destruct (CL1 x theta) as [[ty|e0]|] eqn:Ex; try discriminate.
        destruct (img e0) as [e3|] eqn:Ei; [|discriminate].
        injection Hx as <-.
        assert (Hx2 : ks1 S1 gamma (sigma x) = Some (inr e0))
          by (apply (Hm x (inr e0)); exact Ex).
        destruct (TS _ gamma e0 e3 Hx2 Ei) as [w0 [Ew0 Kw0]].
        unfold sg'. rewrite Ew0. exact Kw0.
  Qed.

  (* ================================================================ *)
  (* The schema-equation case, from map_respects_eqs (lit_provable).   *)
  (* ================================================================ *)

  Local Abbreviation E0 := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Abbreviation stm1 := (term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj).
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation ksL := (kb_sort Vd Tyd Symd Fk2d Att2d E0 E0 Objd En2d).
  Local Abbreviation PVL := (provable Vd Tyd Symd Fk2d Att2d E0 E0 Objd En2d).
  Local Abbreviation lift2 := (col_sch_lift (V := V) (Ty := Ty) (Sym := Sym)
                                (Fk := Fk2) (Att := Att2) (Obj := Obj)
                                (Gen := Gen) (Sk := Sk)).

  (* ---- (a) translation commutes with the lift, on entity terms ---- *)

  Fixpoint ispath (t : stm2) : Prop :=
    match t with
    | t_var _ => True
    | t_fk _ u => ispath u
    | _ => False
    end.

  Lemma ispath_ap : forall p (r : stm2), ispath r -> ispath (apply_path p r).
  Proof.
    induction p as [|k p IH]; intros r H; [exact H|].
    rewrite <- ap_fk. apply IH. exact H.
  Qed.

  Lemma lift_ap : forall p (r : stm2), lift2 (apply_path p r) = apply_path p (lift2 r).
  Proof.
    induction p as [|k p IH]; intros r; [reflexivity|].
    rewrite <- !ap_fk. rewrite IH. reflexivity.
  Qed.

  Lemma TRL : forall (t : stm1) c e l2,
    ks1 S1 c (col_sch_lift t) = Some (inr e) ->
    trans_sch Vd Fk1d Att1d M t = tr_ok l2 ->
    tr (col_sch_lift t) = tr_ok (lift2 l2) /\ ispath l2.
  Proof.
    intros t. induction t as [x|f args|a arg IH|k arg IH|g|sk|o ty];
      intros c e l2 H Ht;
      try (match goal with z : Empty_set |- _ => destruct z end);
      cbn [col_sch_lift] in H;
      destruct (shape1 _ _ _ H) as [(x' & Ex)|[(k' & u & a' & Ex & Hk & Hu)|(g' & Ex & Hg')]];
      try discriminate.
    - unfold trans_sch in Ht. cbn [map_trans_term] in Ht. injection Ht as <-.
      split; [reflexivity | cbn [ispath]; trivial].
    - inversion Ex; subst k' u.
      unfold trans_sch in Ht. cbn [map_trans_term] in Ht.
      destruct (map_trans_term Vd Fk1d Att1d M arg) as [r|err] eqn:Er; [|discriminate].
      destruct (map_fk_img Fk1d M k) as [[st p]|] eqn:Ek; [|discriminate].
      injection Ht as <-.
      assert (Er' : trans_sch Vd Fk1d Att1d M arg = tr_ok r) by exact Er.
      destruct (IH c a' r Hu Er') as [Etr Pr].
      split; [|apply ispath_ap; exact Pr].
      cbn [col_sch_lift map_trans_term]. rewrite Etr, Ek. cbn beta iota.
      f_equal. symmetry. apply lift_ap.
  Qed.

  Lemma ts_var_not_inr2 (c0 : list (V * Ty)) x e :
    CL2 x (ts_ctx_to_col c0) = Some (inr e) -> False.
  Proof.
    unfold ts_ctx_to_col. induction c0 as [|[y ty] c0 IH]; cbn [map ctx_lookup fst snd];
      intro H; [discriminate|].
    destruct (Vd x y); [discriminate | exact (IH H)].
  Qed.

  (* ---- contexts: keep the entity-sorted entries ---- *)

  Fixpoint ent (c : list (V * (Ty + En2))) : list (V * (Ty + En2)) :=
    match c with
    | [] => []
    | (x, inl _) :: c' => drop x (ent c')
    | (x, inr e) :: c' => (x, inr e) :: ent c'
    end.

  Lemma cl_ent x c : CL2 x (ent c) =
    match CL2 x c with Some (inr e) => Some (inr e) | _ => None end.
  Proof.
    induction c as [|[y [ty|e]] c IH]; cbn [ent ctx_lookup].
    - reflexivity.
    - rewrite cl_drop. destruct (Vd x y); [reflexivity | exact IH].
    - destruct (Vd x y); [reflexivity | exact IH].
  Qed.

  Lemma cl_ent_inr c x e0 : CL2 x c = Some (inr e0) -> CL2 x (ent c) = Some (inr e0).
  Proof. intro H. rewrite cl_ent, H. reflexivity. Qed.

  Lemma in_ent x s c : In (x, s) (ent c) -> In (x, s) c /\ exists e, s = inr e.
  Proof.
    induction c as [|[y [ty|e]] c IH]; cbn [ent]; intro H.
    - destruct H.
    - apply in_drop in H. destruct (IH H) as [H1 H2]. split; [right; exact H1 | exact H2].
    - destruct H as [H|H].
      + inversion H; subst. split; [left; reflexivity | eexists; reflexivity].
      + destruct (IH H) as [H1 H2]. split; [right; exact H1 | exact H2].
  Qed.

  Section Lits.
    Variable L : list (Obj * Ty).
    Local Abbreviation TH := (with_lits (sch_theory (map_dst M)) L).
    Local Abbreviation SL := (kb_syms (with_lits (sch_theory (map_dst M)) L)).

    Lemma fk_res : forall k ss s,
      sym_lookup Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj Tyd Symd Fk2d Att2d E0 E0 Objd
        (h_fk Ty Sym Fk2 Att2 Empty_set Empty_set Obj k) SL = Some (ss, s) ->
      exists a b, ss = [inr a] /\ s = inr b /\ maps_to (sch_fks (map_dst M)) k (a, b).
    Proof.
      intros k ss s H. cbn [with_lits kb_syms] in H. rewrite lk_app in H.
      unfold sch_theory in H. rewrite ks_fk in H.
      match type of H with
      | context [assoc_lookup ?dd ?kk ?ll] =>
          destruct (assoc_lookup dd kk ll) as [[a b]|] eqn:E
      end.
      - injection H as <- <-. exists a, b. split; [reflexivity|]. split; [reflexivity|].
        apply (lk_some Fk2d). exact E.
      - cbn beta iota in H. apply lk_in in H. apply in_map_iff in H as [p [Hp _]].
        discriminate.
    Qed.

    Lemma shapeL : forall c (t : stm2) e, ksL SL c t = Some (inr e) ->
      (exists x, t = t_var x /\ CL2 x c = Some (inr e)) \/
      (exists k u a, t = t_fk k u /\ maps_to (sch_fks (map_dst M)) k (a, e) /\
         ksL SL c u = Some (inr a)).
    Proof.
      intros c t e H. destruct t as [x|f args|a arg|k arg|g|sk|o ty].
      - left. exists x. split; [reflexivity | exact H].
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
      - right. destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 H2]].
        destruct (fk_res _ _ _ H1) as (a & b & E1 & Eb & Hm).
        injection E1 as ->. injection Eb as <-.
        exists k, arg, a. split; [reflexivity|]. split; [exact Hm | exact H2].
      - destruct g.
      - destruct sk.
      - exfalso. apply ksort_obj_inv in H.
        apply lk_in in H. cbn [with_lits kb_syms] in H. unfold sch_theory in H.
        apply in_app_iff in H as [H|H].
        + destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
        + apply in_map_iff in H as [p [Hp _]]. discriminate.
    Qed.

    Lemma path_inr : forall (t : stm2) c s, ispath t ->
      (forall x s0, CL2 x c = Some s0 -> exists e0, s0 = inr e0) ->
      ksL SL c t = Some s -> exists e0, s = inr e0.
    Proof.
      induction t as [x|f args|a arg IH|k arg IH|g|sk|o ty]; intros c s Hp Hc H;
        cbn [ispath] in Hp; try contradiction.
      - cbn [kb_sort] in H. exact (Hc x s H).
      - destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 _]].
        destruct (fk_res _ _ _ H1) as (a & b & _ & -> & _). exists b. reflexivity.
    Qed.

    Lemma SORT : forall (t : stm2) c c2 e, ksL SL c t = Some (inr e) ->
      (forall x e0, CL2 x c = Some (inr e0) -> CL2 x c2 = Some (inr e0)) ->
      ks2 S2 c2 (lift2 t) = Some (inr e).
    Proof.
      induction t as [x|f args|a arg IH|k arg IH|g|sk|o ty]; intros c c2 e H Hc;
        destruct (shapeL _ _ _ H) as [(x' & Ex & Hx)|(k' & u & a' & Ex & Hm & Hu)];
        try discriminate.
      - inversion Ex; subst x'. cbn [col_sch_lift kb_sort]. apply Hc. exact Hx.
      - inversion Ex; subst k' u. cbn [col_sch_lift].
        eapply ksort_fk_intro; [exact (HLJ _ _ _ Hm) | exact (IH _ _ _ Hu Hc)].
    Qed.

    Lemma WSL c t t' : PVL TH c t t' ->
      ctx_declared TH c /\ exists s, ksL SL c t = Some s /\ ksL SL c t' = Some s.
    Proof.
      intro H. exact (well_sorted_gen _ _ _ _ _ _ _ _ _
        Vd Tyd Symd Fk2d Att2d E0 E0 Objd En2d _ _ _ _ H).
    Qed.

    Lemma decl_ent c : ctx_declared TH c -> ctx_declared G (ent c).
    Proof.
      intros Hd x s Hin. apply in_ent in Hin as [Hin [e0 ->]].
      pose proof (Hd x _ Hin) as H. cbn [with_lits kb_tys] in H. unfold sch_theory in H.
      cbn [col_to_kb kb_tys] in H |- *. unfold kb_tys_of in H |- *.
      apply in_app_iff in H as [H|H]; apply in_map_iff in H as [z [Hz Hz']];
        [discriminate|].
      injection Hz as ->. apply in_app_iff. right. apply in_map.
      change (col_ens (inst_collage J)) with (sch_ens (inst_sch J)). rewrite HJ.
      exact Hz'.
    Qed.

    Lemma ent_ax c l r e : In (c, l, r) (kb_eqs TH) -> ksL SL c l = Some (inr e) ->
      ent c = c.
    Proof.
      intros Hin He. cbn [with_lits kb_eqs] in Hin. unfold sch_theory in Hin.
      simpl in Hin. apply in_map_iff in Hin as [q [Hq Hin]].
      apply in_app_iff in Hin as [Hin|Hin].
      - apply in_map_iff in Hin as [se [<- _]].
        unfold col_eq_to_kb, sch_eq_to_col in Hq. simpl in Hq. inversion Hq; subst c.
        reflexivity.
      - exfalso. apply in_map_iff in Hin as [te [<- _]].
        unfold col_eq_to_kb, ts_eq_to_col in Hq. simpl in Hq. inversion Hq; subst c l r.
        destruct (shapeL _ _ _ He) as [(x & Ex & Hx)|(k & u & a & Ex & _)];
          destruct (ts_eq_lhs te); cbn [col_ts_lift] in Ex;
          try match goal with z : Empty_set |- _ => destruct z end;
          try discriminate.
        inversion Ex; subst. exact (ts_var_not_inr2 _ _ _ Hx).
    Qed.

    Lemma LIFT : forall c (t t' : stm2), PVL TH c t t' ->
      forall e, ksL SL c t = Some (inr e) -> PV2 G (ent c) (lift2 t) (lift2 t').
    Proof.
      intros c t t' H.
      induction H as [c t s Hd Hs | c t t' H IH | c t t' t'' H1 IH1 H2 IH2
                     | c l r s Hin Hd Hl Hr | c f ts us s Hd Hargs H1 H2
                     | c a u u' s H IH H1 H2 | c k u u' s H IH H1 H2
                     | gamma theta t t' sigma H IH Hd Hm];
        intros e He; unfold sort_of in *.
      - (* refl *)
        apply pv_refl with (s := inr e); [apply decl_ent; exact Hd |].
        unfold sort_of. eapply SORT; [exact He | apply cl_ent_inr].
      - (* symm *)
        destruct (WSL _ _ _ H) as [_ [s [Hs1 Hs2]]].
        rewrite He in Hs2. injection Hs2 as <-.
        apply pv_symm. exact (IH e Hs1).
      - (* trans *)
        destruct (WSL _ _ _ H1) as [_ [s [Hs1 Hs2]]].
        rewrite He in Hs1. injection Hs1 as <-.
        eapply pv_trans; [exact (IH1 e He) | exact (IH2 e Hs2)].
      - (* ax *)
        rewrite He in Hl. injection Hl as <-.
        pose proof (ent_ax c l r e Hin He) as Hc.
        pose proof (decl_ent c Hd) as D. rewrite Hc in D. rewrite Hc.
        apply pv_ax with (s := inr e).
        + eapply Proofs.delta_inst_provable.eqs_lift. rewrite HJ. exact Hin.
        + exact D.
        + unfold sort_of. eapply SORT; [exact He | intros x e0 Hx; exact Hx].
        + unfold sort_of. eapply SORT; [exact Hr | intros x e0 Hx; exact Hx].
      - (* sym *)
        exfalso. destruct (shapeL _ _ _ He) as [(x & Ex & _)|(k0 & u0 & a0 & Ex & _)];
          discriminate.
      - (* att *)
        exfalso. destruct (shapeL _ _ _ He) as [(x & Ex & _)|(k0 & u0 & a0 & Ex & _)];
          discriminate.
      - (* fk *)
        destruct (shapeL _ _ _ He) as [(x & Ex & _)|(k0 & u0 & a0 & Ex & Hm0 & Hu)];
          [discriminate|].
        injection Ex as Ek Eu. subst k0 u0.
        rewrite He in H1. injection H1 as <-.
        cbn [col_sch_lift]. apply pv_fk with (s := inr e).
        + exact (IH a0 Hu).
        + unfold sort_of. exact (SORT (t_fk k u) c (ent c) e He (cl_ent_inr c)).
        + unfold sort_of. exact (SORT (t_fk k u') c (ent c) e H2 (cl_ent_inr c)).
      - (* subst *)
        destruct (WSL _ _ _ H) as [Hdt [s [Hs1 Hs2]]].
        pose proof (sort_subst _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fk2d Att2d E0 E0 Objd En2d
                      _ gamma theta sigma Hm t) as A.
        unfold sort_of in A. rewrite Hs1 in A.
        rewrite (A ltac:(discriminate)) in He. injection He as ->.
        rewrite !(Proofs.delta_inst_provable.lift_subst V Ty Sym Fk2 Att2 Gen Sk Obj).
        apply pv_subst with (theta := ent theta).
        + exact (IH e Hs1).
        + apply decl_ent. exact Hd.
        + intros x s2 Hx. unfold sort_of in *. cbn [kb_sort] in Hx. rewrite cl_ent in Hx.
          destruct (CL2 x theta) as [[ty|e0]|] eqn:Ex; try discriminate.
          injection Hx as <-. cbv beta.
          eapply SORT; [apply (Hm x (inr e0)); exact Ex | apply cl_ent_inr].
    Qed.

  End Lits.

  Lemma sch_case_proof
      (Hre : map_respects_eqs Vd En1d Fk1d Att1d
         (fun c l r => lit_provable Vd Tyd Symd Fk2d Att2d E0 E0 Objd En2d
            (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M)) c l r) M)
      : sch_case.
  Proof.
    intros se e en2 w w' Hin Hl Hr Hen Hw Hw'.
    destruct (Hre se Hin) as (en2' & l2 & r2 & Hen' & Hl2 & Hr2 & HP).
    rewrite Hen in Hen'. injection Hen' as <-.
    destruct (TRL _ _ _ _ Hl Hl2) as [Etl Pl].
    rewrite Etl in Hw. injection Hw as <-.
    destruct (TRL _ _ _ _ Hr Hr2) as [Etr _].
    rewrite Etr in Hw'. injection Hw' as <-.
    destruct HP as [L [_ HP]]. unfold eq_ctx2 in HP.
    destruct (WSL L _ _ _ HP) as [_ [s [Hs1 _]]].
    assert (HC : forall x s0, CL2 x [(sch_eq_var se, inr en2)] = Some s0 ->
                   exists e0, s0 = inr e0).
    { intros x s0 Hx. cbn [ctx_lookup] in Hx.
      destruct (Vd x (sch_eq_var se)); [|discriminate].
      injection Hx as <-. eexists; reflexivity. }
    destruct (path_inr L l2 _ s Pl HC Hs1) as [e2 ->].
    exact (LIFT L _ _ _ HP e2 Hs1).
  Qed.

  Lemma pres_case
      (Hre : map_respects_eqs Vd En1d Fk1d Att1d
         (fun c l r => lit_provable Vd Tyd Symd Fk2d Att2d E0 E0 Objd En2d
            (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M)) c l r) M)
      : forall s u1 u2 w1 w2,
      ks1 S1 [] u1 = Some (inr s) -> PV1 F [] u1 u2 ->
      tr u1 = tr_ok w1 -> tr u2 = tr_ok w2 -> PV2 G [] w1 w2.
  Proof.
    intros s u1 u2 w1 w2 Hs Hp H1 H2.
    exact (main (sch_case_proof Hre) [] u1 u2 Hp s Hs w1 w2 H1 H2).
  Qed.

End Main.


Lemma sigma_pw_trans_prov_proof : Spec.sigma_pw_trans_prov.sigma_pw_trans_prov.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o Hset s u1 u2 w1 w2 Hs Hp H1 H2.
  destruct Hset as (_ & _ & _ & Hwf & Hre & _ & _ & Hsch & _ & _ & Hsgt).
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
                = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres o)).
  { unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I) as [J|e];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                     Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (HJ & _ & Hg & Heqs).
  unfold Spec.base_saturate_correct.pres_provable,
    Spec.base_saturate_correct.pres_en_term in *.
  unfold col_theory, sort_of in *.
  eapply pres_case; eassumption.
Qed.

Print Assumptions sigma_pw_trans_prov_proof.
