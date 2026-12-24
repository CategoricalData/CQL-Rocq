(* Helper for piece sigma-pointwise:
   toward pw_ty_refl_model2 of Proofs/sigma_pointwise_types_refl2.v.
   Part A (Section EntJ): the entity part of the model (elJ, GiJ, FiJ
   of Proofs/sigma_pw_reflect_j.v, eqv = provable in I without external
   values) is a model of J's theory WITH external values L2: every
   entity field of ty_model2, plus the shape fields fk_ty, gen_ty,
   sym_args, att_shape, and eqs_ok (e_eqs_ok, via K1/EQ_of_sch/EQsch).
   Part B (Section LitT): the type part closed under external values:
   eqL = lit_provable in th1 (the eq1 of the statement, so clause 4 of
   pw_ty_refl_model2 is the identity with e1:= u1, e2:= u2),
   elL = lit_sort, SiL/KiL/OiL = eqL to the head term. Proved: eqL
   sym/trans, eqL_sort, the Si/Ki/Oi sat and fun fields.
   NOT YET: Ai (fun/resp/tot), Si/Ki/Oi tot, n_eqsT, clauses 2-3, and the
   assembly of pw_ty_refl_model2. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_instance_check Spec.base_collage
  Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_mapping_eqs Spec.sigma_pointwise
  Spec.base_saturate Spec.base_saturate_correct Spec.base_diverge_guard
  Spec.sigma_pres Spec.sigma_tables.
From CqlCoq Require Import Proofs.base_decide_sound Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pw_trans_sort
  Proofs.sigma_pw_reflect_sem Proofs.sigma_pw_reflect_tab Proofs.sigma_pw_reflect_m1
  Proofs.sigma_pw_reflect_j.
From CqlCoq Require Proofs.base_map_comp Proofs.sigma_pres.
From CqlCoq Require Proofs.sigma_pw_trans_prov Proofs.sigma_pw_onto
  Proofs.sigma_pw_reflect_k Proofs.sigma_pw_reflect_pl Proofs.sigma_pw_reflect_hs
  Proofs.sigma_pw_reflect_eq.
From CqlCoq Require Proofs.sigma_pointwise_types Proofs.sigma_pointwise_types_refl
  Proofs.sigma_pointwise_types_refl2 Proofs.sigma_pointwise_types_lpa
  Proofs.sigma_pointwise_types_pa Proofs.sigma_pointwise_types_or.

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

Module R2 := Proofs.sigma_pointwise_types_refl2.
Module LPA := Proofs.sigma_pointwise_types_lpa.

Section EntJ.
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
  Variable HsS : sch_wf java_tys obj_test (map_src M).
  Variable Hdopf : is_dopf Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd
    java_tys obj_test M.
  Variable Hiwf : inst_wf java_tys obj_test I.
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
  Variable L2 : list (Obj * Ty).

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation G := (col_to_kb (inst_collage J)).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation S2 := (kb_syms (col_to_kb (inst_collage J))).
  Local Abbreviation th2 := (with_lits (col_to_kb (inst_collage J)) L2).
  Local Abbreviation symJ :=
    (sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd).
  Local Notation PI a b :=
    (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F [] a b).
  Local Abbreviation elM := (@elJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd M I).
  Local Abbreviation GiM := (@GiJ V Ty Sym En1 Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd I).
  Local Abbreviation FiM := (@FiJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd java_tys obj_test v M I).

  Lemma lkJ : forall h, (forall o ty, h <> h_obj o ty) ->
    symJ h (kb_syms th2) = symJ h S2.
  Proof.
    intros h Hh. exact (LPA.lkX G L2 h Hh).
  Qed.

  Lemma inrJ : forall h ss e, symJ h (kb_syms th2) = Some (ss, inr e) ->
    (exists g, h = h_gen g) \/ (exists k, h = h_fk k).
  Proof.
    intros h ss e H. apply lk_in in H.
    destruct (shape_inr (inst_collage J) _ h ss e
                (objlits_map L2) H) as [[g [E _]]|[k [e1 [E _]]]].
    - left. exists g. exact E.
    - right. exists k. exact E.
  Qed.

  Lemma e_no_sym : forall f ss e, symJ (h_sym f) (kb_syms th2) = Some (ss, inr e) -> False.
  Proof. intros f ss e H. destruct (inrJ _ _ _ H) as [[g E]|[k E]]; discriminate. Qed.
  Lemma e_no_att : forall a ss e, symJ (h_att a) (kb_syms th2) = Some (ss, inr e) -> False.
  Proof. intros f ss e H. destruct (inrJ _ _ _ H) as [[g E]|[k E]]; discriminate. Qed.
  Lemma e_no_sk : forall a ss e, symJ (h_sk a) (kb_syms th2) = Some (ss, inr e) -> False.
  Proof. intros f ss e H. destruct (inrJ _ _ _ H) as [[g E]|[k E]]; discriminate. Qed.
  Lemma e_no_obj : forall o ty ss e,
    symJ (h_obj o ty) (kb_syms th2) = Some (ss, inr e) -> False.
  Proof. intros o ty ss e H. destruct (inrJ _ _ _ H) as [[g E]|[k E]]; discriminate. Qed.

  Lemma e_gen_ok : forall g e, symJ (h_gen g) (kb_syms th2) = Some ([], inr e) ->
    good tm1 elM (fun a b => PI a b) e (GiM g).
  Proof.
    intros g e H. rewrite lkJ in H by discriminate.
    eapply j_gen_ok; eassumption.
  Qed.

  Lemma e_fk_shape : forall k s0 e, symJ (h_fk k) (kb_syms th2) = Some ([s0], inr e) ->
    exists e1, s0 = inr e1.
  Proof.
    intros k s0 e H. rewrite lkJ in H by discriminate. eapply j_fk_shape; eassumption.
  Qed.

  Lemma e_fk_tot : forall k e1 e2 b,
    symJ (h_fk k) (kb_syms th2) = Some ([inr e1], inr e2) -> elM e1 b ->
    exists a, FiM k b a /\ elM e2 a.
  Proof.
    intros k e1 e2 b H. rewrite lkJ in H by discriminate.
    eapply j_fk_tot; eassumption.
  Qed.

  Lemma e_fk_el : forall k e1 e2 b a,
    symJ (h_fk k) (kb_syms th2) = Some ([inr e1], inr e2) -> elM e1 b ->
    FiM k b a -> elM e2 a.
  Proof.
    intros k e1 e2 b a H. rewrite lkJ in H by discriminate.
    eapply j_fk_el; eassumption.
  Qed.

  Lemma e_fk_fun : forall k e1 e2 b b' a a',
    symJ (h_fk k) (kb_syms th2) = Some ([inr e1], inr e2) -> elM e1 b -> elM e1 b' ->
    PI b b' -> FiM k b a -> FiM k b' a' -> PI a a'.
  Proof.
    intros k e1 e2 b b' a a' H. rewrite lkJ in H by discriminate.
    eapply j_fk_fun; eassumption.
  Qed.

  Lemma e_fk_ty : forall k ss ty, symJ (h_fk k) (kb_syms th2) = Some (ss, inl ty) -> False.
  Proof.
    intros k ss ty H. rewrite lkJ in H by discriminate. rewrite ks_fk in H.
    destruct (assoc_lookup Fk2d k (col_fks (inst_collage J))) as [[a b]|];
      discriminate.
  Qed.

  Lemma e_gen_ty : forall g ss ty, symJ (h_gen g) (kb_syms th2) = Some (ss, inl ty) -> False.
  Proof.
    intros g ss ty H. rewrite lkJ in H by discriminate. rewrite ks_gen in H.
    destruct (assoc_lookup Gend g (col_gens (inst_collage J))) as [a|]; discriminate.
  Qed.

  Lemma e_sym_args : forall f ss s, symJ (h_sym f) (kb_syms th2) = Some (ss, s) ->
    Forall (fun s0 => exists ty, s0 = inl ty) ss.
  Proof.
    intros f ss s H. rewrite lkJ in H by discriminate.
    rewrite LPA.lk_symI in H.
    destruct (assoc_lookup Symd f (sig_syms (col_sig (inst_collage J)))) as [[d c]|];
      [|discriminate].
    injection H as <- _. apply Forall_forall. intros x Hx.
    apply in_map_iff in Hx. destruct Hx as [t [<- _]]. exists t. reflexivity.
  Qed.

  Lemma e_att_shape : forall a s0 s, symJ (h_att a) (kb_syms th2) = Some ([s0], s) ->
    exists e, s0 = inr e.
  Proof.
    intros a s0 s H. rewrite lkJ in H by discriminate.
    rewrite LPA.lk_attI in H.
    destruct (assoc_lookup Att2d a (col_atts (inst_collage J))) as [[e t]|];
      [|discriminate].
    injection H as <- _. exists e. reflexivity.
  Qed.

  (* Entity-sorted terms are sorted without the external values. *)
  Lemma ent_back : forall c (t : tm2) e,
    ks2 (kb_syms th2) c t = Some (inr e) -> ks2 S2 c t = Some (inr e).
  Proof.
    intros c t. induction t as [x|f args|a u IH|k u IH|g|g|o ty]; intros e H.
    - exact H.
    - exfalso. apply ksort_sym_inv in H. destruct H as [ss [H _]].
      exact (e_no_sym _ _ _ H).
    - exfalso. apply ksort_att_inv in H. destruct H as [s0 [H _]].
      exact (e_no_att _ _ _ H).
    - apply ksort_fk_inv in H. destruct H as [s0 [H1 H2]].
      destruct (e_fk_shape _ _ _ H1) as [e1 ->].
      rewrite lkJ in H1 by discriminate.
      apply (ksort_fk_intro _ _ _ _ (inr e1)); [exact H1|]. exact (IH _ H2).
    - cbn [kb_sort] in H |- *. rewrite lkJ in H by discriminate. exact H.
    - exfalso. cbn [kb_sort] in H.
      destruct (symJ (h_sk g) (kb_syms th2)) as [[[|s1 ss] r]|] eqn:E; try discriminate.
      injection H as ->. exact (e_no_sk _ _ _ E).
    - exfalso. apply ksort_obj_inv in H. exact (e_no_obj _ _ _ _ H).
  Qed.

  (* The entity equations of J with external values: EQ of
     sigma_pw_reflect (K1_proof, EQ_of_sch, EQsch), moved along ent_back. *)
  Local Abbreviation denM := (den tm1 GiM FiM).

  Lemma e_eqs_ok : forall c l r e rho a a',
    In (c, l, r) (kb_eqs th2) -> ctx_declared th2 c ->
    sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th2 c l = Some (inr e) ->
    sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d th2 c r = Some (inr e) ->
    @valid V Ty En2 Sym Fk2 Att2 Gen Sk Obj Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d
      th2 tm1 elM (fun a b => PI a b) rho c ->
    denM rho l a -> denM rho r a' -> PI a a'.
  Proof.
    pose proof (Proofs.sigma_pw_reflect_pl.K1_proof (Vd := Vd) (Tyd := Tyd) (Symd := Symd)
            (En1d := En1d) (Fk1d := Fk1d) (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d)
            (Att2d := Att2d) (Gend := Gend) (Skd := Skd) (Objd := Objd)
            java_tys obj_test v M I Hwf HsS Hdopf Hiwf Hsch) as HK1.
    pose proof (Proofs.sigma_pw_reflect_hs.EQ_of_sch (Vd := Vd) (Tyd := Tyd) (Symd := Symd)
            (En1d := En1d) (Fk1d := Fk1d) (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d)
            (Att2d := Att2d) (Gend := Gend) (Skd := Skd) (Objd := Objd)
            java_tys obj_test v M I J Hwf Hiwf HK1 Heqs
            (Proofs.sigma_pw_reflect_eq.EQsch (Vd := Vd) (Tyd := Tyd) (Symd := Symd)
              (En1d := En1d) (Fk1d := Fk1d) (Att1d := Att1d) (En2d := En2d)
              (Fk2d := Fk2d) (Att2d := Att2d) (Gend := Gend) (Skd := Skd) (Objd := Objd)
              java_tys obj_test v M I J HsS Hdopf Hiwf Hsch HJ)) as HEQ.
    intros c l r e rho a a' Hin Hd Hl Hr Hv Ha Ha'.
    unfold sort_of in Hl, Hr.
    apply (HEQ c l r e rho a a' Hin Hd).
    - unfold sort_of. exact (ent_back _ _ _ Hl).
    - unfold sort_of. exact (ent_back _ _ _ Hr).
    - intros x e0 Hx. apply Hv. exact Hx.
    - exact Ha.
    - exact Ha'.
  Qed.
End EntJ.

(* ------------------------------------------------------------------ *)
(* Part B: the type part closed under external values: eqT is          *)
(* provable equality in th1 with SOME accepted external values          *)
(* (lit_provable, the eq1 of the statement), elT ty is lit_sort.        *)
(* No fixed literal list, so lifts from is_dopf (whose literal lists    *)
(* are arbitrary) need no bound.                                        *)
(* ------------------------------------------------------------------ *)

Section LitT.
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
  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Variable th1 : kb_theory V Ty En Sym Fk Att Gen Sk Obj.
  Variable lok : Obj * Ty -> Prop.

  Definition eqL (a b : tm) : Prop :=
    lit_provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th1 lok [] a b.
  Definition elL (ty : Ty) (a : tm) : Prop :=
    lit_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End th1 lok [] a (inl ty).
  Definition SiL (f : Sym) (xs : list tm) (a : tm) : Prop := eqL a (t_sym f xs).
  Definition KiL (s : Sk) (a : tm) : Prop := eqL a (t_sk s).
  Definition OiL (o : Obj) (ty : Ty) (a : tm) : Prop := eqL a (t_obj o ty).

  Lemma pv_up : forall L L' c a b, incl L L' ->
    PV (with_lits th1 L) c a b -> PV (with_lits th1 L') c a b.
  Proof.
    intros L L' c a b Hi H.
    exact (Proofs.sigma_pw_reflect_pl.pvL_mono th1 L L' Hi c a b H).
  Qed.

  Lemma ks_up : forall L L' c a s, incl L L' ->
    ksort (kb_syms (with_lits th1 L)) c a = Some s ->
    ksort (kb_syms (with_lits th1 L')) c a = Some s.
  Proof.
    intros L L' c a s Hi H.
    exact (Proofs.sigma_pw_reflect_pl.ksL_mono th1 L L' Hi c a s H).
  Qed.

  Lemma eqL_sym : forall a b, eqL a b -> eqL b a.
  Proof. intros a b [L [HL H]]. exists L. split; [exact HL|]. apply pv_symm. exact H. Qed.

  Lemma eqL_trans : forall a b c, eqL a b -> eqL b c -> eqL a c.
  Proof.
    intros a b c [L1 [H1 P1]] [L2 [H2 P2]]. exists (L1 ++ L2). split.
    - apply Forall_app. split; assumption.
    - eapply pv_trans.
      + exact (pv_up L1 _ _ _ _ (incl_appl _ (incl_refl _)) P1).
      + exact (pv_up L2 _ _ _ _ (incl_appr _ (incl_refl _)) P2).
  Qed.

  Lemma eqL_sort : forall a b, eqL a b -> forall ty, elL ty a -> elL ty b.
  Proof.
    intros a b [L1 [H1 P1]] ty [L2 [H2 S2]]. exists (L1 ++ L2). split.
    - apply Forall_app. split; assumption.
    - destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P1)
        as [_ [s [E1 E2]]].
      unfold sort_of in *.
      pose proof (ks_up L2 (L1 ++ L2) _ _ _ (incl_appr _ (incl_refl _)) S2) as S2'.
      pose proof (ks_up L1 (L1 ++ L2) _ _ _ (incl_appl _ (incl_refl _)) E1) as E1'.
      pose proof (ks_up L1 (L1 ++ L2) _ _ _ (incl_appl _ (incl_refl _)) E2) as E2'.
      rewrite S2' in E1'. rewrite E2'. symmetry. exact E1'.
  Qed.

  Lemma eqL_all : forall xs ys, Forall2 eqL xs ys ->
    exists L, Forall lok L /\ Forall2 (PV (with_lits th1 L) []) xs ys.
  Proof.
    intros xs ys H. induction H as [|x y xs ys [L1 [H1 P1]] _ [L [HL PL]]].
    - exists []. split; constructor.
    - exists (L1 ++ L). split; [apply Forall_app; split; assumption|].
      constructor.
      + exact (pv_up L1 _ _ _ _ (incl_appl _ (incl_refl _)) P1).
      + revert PL. apply Forall2_impl. intros a b Hab.
        exact (pv_up L _ _ _ _ (incl_appr _ (incl_refl _)) Hab).
  Qed.

  Lemma SiL_sat : forall f xs a b, SiL f xs a -> eqL a b -> SiL f xs b.
  Proof. intros f xs a b H1 H2. exact (eqL_trans _ _ _ (eqL_sym _ _ H2) H1). Qed.
  Lemma KiL_sat : forall s a b, KiL s a -> eqL a b -> KiL s b.
  Proof. intros s a b H1 H2. exact (eqL_trans _ _ _ (eqL_sym _ _ H2) H1). Qed.
  Lemma OiL_sat : forall o ty a b, OiL o ty a -> eqL a b -> OiL o ty b.
  Proof. intros o ty a b H1 H2. exact (eqL_trans _ _ _ (eqL_sym _ _ H2) H1). Qed.
  Lemma KiL_fun : forall s a b, KiL s a -> KiL s b -> eqL a b.
  Proof. intros s a b H1 H2. exact (eqL_trans _ _ _ H1 (eqL_sym _ _ H2)). Qed.
  Lemma OiL_fun : forall o ty a b, OiL o ty a -> OiL o ty b -> eqL a b.
  Proof. intros o ty a b H1 H2. exact (eqL_trans _ _ _ H1 (eqL_sym _ _ H2)). Qed.

  Lemma SiL_fun : forall f xs ys a b, Forall2 eqL xs ys -> SiL f xs a -> SiL f ys b ->
    eqL a b.
  Proof.
    intros f xs ys a b Hxy [La [HLa Pa]] [Lb [HLb Pb]].
    destruct (eqL_all _ _ Hxy) as [L [HL PL]].
    exists (La ++ L ++ Lb). split.
    { apply Forall_app. split; [assumption|]. apply Forall_app. split; assumption. }
    apply (R2.Sis_fun (with_lits th1 (La ++ L ++ Lb)) f xs ys a b).
    - revert PL. apply Forall2_impl. intros u w Huw.
      exact (pv_up L _ _ _ _ (incl_appr _ (incl_appl _ (incl_refl _))) Huw).
    - exact (pv_up La _ _ _ _ (incl_appl _ (incl_refl _)) Pa).
    - exact (pv_up Lb _ _ _ _ (incl_appr _ (incl_appr _ (incl_refl _))) Pb).
  Qed.
End LitT.
