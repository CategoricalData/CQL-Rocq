(* Helpers for piece sigma-pw-reflect (part 4): the relational model of the
   theory of J (the sigma presentation) with carrier the I-terms. This file
   holds the model's data and its signature obligations. No axioms. *)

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
  Proofs.sigma_pw_reflect_sem Proofs.sigma_pw_reflect_tab Proofs.sigma_pw_reflect_m1.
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

Section JM.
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
  Variable HsS : sch_wf java_tys obj_test (map_src M).
  Variable Hdopf : is_dopf Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd
    java_tys obj_test M.
  Variable Hiwf : inst_wf java_tys obj_test I.
  Variable Hsch : inst_sch I = map_src M.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hg : Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img En1d M (snd p) = Some (snd p'))
          (inst_gens I) (inst_gens J).

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation G := (col_to_kb (inst_collage J)).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation S2 := (kb_syms (col_to_kb (inst_collage J))).
  Local Abbreviation img := (map_en_img En1d M).
  Local Abbreviation symJ :=
    (sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd).
  Local Abbreviation Ed := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Notation PI a b :=
    (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F [] a b).

  (* ---- the model ---- *)

  Definition elJ (t : En2) (a : tm1) : Prop :=
    exists s, ks1 S1 [] a = Some (inr s) /\ img s = Some t.

  Definition GiJ (g : Gen) (a : tm1) : Prop := PI a (t_gen g).

  Definition FiJ (k : Fk2) (b a : tm1) : Prop :=
    exists s0 c2 s2 s1 g, ks1 S1 [] b = Some (inr s0) /\ img s0 = Some c2 /\
      lit_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d
        (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M))
        [(v, inr c2)] (t_fk k (t_var v)) s2 /\
      is_lift Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd java_tys obj_test M
        s0 c2 v (t_fk k (t_var v)) s2 s1 g /\
      PI a (tm_subst (fun _ => b) (col_sch_lift (Gen := Gen) (Sk := Sk) g)).

  (* An entity of an I-term is a source entity. *)
  Lemma ens_of : forall (b : tm1) s, ks1 S1 [] b = Some (inr s) ->
    In s (sch_ens (map_src M)).
  Proof.
    intros b s H.
    destruct (Proofs.sigma_pw_trans_prov.shape1 M I Hsch [] _ _ H)
      as [[x' E]|[[k' [u' [a' [E [H1 H2]]]]]|[g' [E H1]]]].
    - subst b. cbn in H. discriminate.
    - apply (Proofs.base_map_comp.assoc_lookup_in Fk1d) in H1.
      destruct HsS as (_ & _ & _ & _ & Hfk & _).
      exact (proj1 (Hfk _ _ _ H1)).
    - apply Proofs.sigma_pw_onto.lk_in_gen in H1.
      destruct Hiwf as (_ & _ & Hge & _). rewrite <- Hsch. exact (Hge _ _ H1).
  Qed.

  (* ---- the signature obligations ---- *)

  Lemma j_no_sym : forall f ss e, symJ (h_sym f) S2 = Some (ss, inr e) -> False.
  Proof.
    intros f ss e H. apply lk_in in H.
    destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.
  Lemma j_no_att : forall a ss e, symJ (h_att a) S2 = Some (ss, inr e) -> False.
  Proof.
    intros f ss e H. apply lk_in in H.
    destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.
  Lemma j_no_sk : forall a ss e, symJ (h_sk a) S2 = Some (ss, inr e) -> False.
  Proof.
    intros f ss e H. apply lk_in in H.
    destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.
  Lemma j_no_obj : forall o ty ss e, symJ (h_obj o ty) S2 = Some (ss, inr e) -> False.
  Proof.
    intros o ty ss e H. apply lk_in in H.
    destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.

  Lemma j_fk_shape : forall k s0 e, symJ (h_fk k) S2 = Some ([s0], inr e) ->
    exists e1, s0 = inr e1.
  Proof.
    intros k s0 e H. rewrite ks_fk in H.
    destruct (assoc_lookup Fk2d k (col_fks (inst_collage J))) as [[a b]|];
      [|discriminate].
    injection H as <- _. exists a. reflexivity.
  Qed.

  Lemma PIr : forall a s, ks1 S1 [] a = Some s -> PI a a.
  Proof.
    intros a s H. apply pv_refl with (s := s).
    - intros x y Hx. destruct Hx.
    - exact H.
  Qed.

  Lemma PIs : forall a b, PI a b -> exists s, ks1 S1 [] a = Some s /\ ks1 S1 [] b = Some s.
  Proof.
    intros a b H.
    destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F [] a b H)
      as [_ [s [E1 E2]]].
    exists s. split; assumption.
  Qed.

  Lemma PIsym : forall a b, PI a b -> PI b a.
  Proof. intros a b H. apply pv_symm. exact H. Qed.

  Lemma PItr : forall a b c, PI a b -> PI b c -> PI a c.
  Proof. intros a b c H1 H2. eapply pv_trans; eassumption. Qed.

  Lemma j_gen_ok : forall g e, symJ (h_gen g) S2 = Some ([], inr e) ->
    (exists a, GiJ g a /\ elJ e a) /\ (forall a, GiJ g a -> elJ e a) /\
    (forall a b, GiJ g a -> GiJ g b -> PI a b).
  Proof.
    intros g e H. rewrite ks_gen in H.
    destruct (assoc_lookup Gend g (col_gens (inst_collage J))) as [e0|] eqn:E;
      [|discriminate].
    injection H as <-.
    assert (E' : assoc_lookup Gend g (inst_gens J) = Some e0) by exact E.
    destruct (Proofs.sigma_pw_onto.lk_gen_back Gend _ _ _ Hg g e0 E') as [s [E2 E3]].
    assert (Hs : ks1 S1 [] (t_gen g) = Some (inr s)).
    { cbn [kb_sort]. rewrite ks_gen.
      assert (E4 : assoc_lookup Gend g (col_gens (inst_collage I)) = Some s) by exact E2.
      rewrite E4. reflexivity. }
    unfold GiJ, elJ. split; [|split].
    - exists (t_gen g). split; [exact (PIr _ _ Hs)|]. exists s. split; assumption.
    - intros a Ha. destruct (PIs _ _ Ha) as [s0 [H1 H2]]. rewrite Hs in H2.
      injection H2 as <-. exists s. split; assumption.
    - intros a b Ha Hb. exact (PItr _ _ _ Ha (PIsym _ _ Hb)).
  Qed.

  Lemma j_fk_el : forall k e1 e2 b a,
    symJ (h_fk k) S2 = Some ([inr e1], inr e2) -> elJ e1 b -> FiJ k b a -> elJ e2 a.
  Proof.
    intros k e1 e2 b a Hk [s [Hb Hi]] (s0 & c2 & s2 & s1 & g & Hb0 & Hi0 & Hf & Hl & Hp).
    rewrite Hb in Hb0. injection Hb0 as <-. rewrite Hi in Hi0. injection Hi0 as <-.
    rewrite ks_fk in Hk.
    destruct (assoc_lookup Fk2d k (col_fks (inst_collage J))) as [[a0 b0]|] eqn:Ek;
      [|discriminate].
    injection Hk as -> ->.
    assert (Ek' : assoc_lookup Fk2d k (sch_fks (map_dst M)) = Some (e1, e2)).
    { rewrite <- HJ. exact Ek. }
    destruct Hf as [L2 [_ Hf]]. unfold sort_of in Hf.
    apply ksort_fk_inv in Hf. destruct Hf as [s3 [Hf _]].
    cbn [with_lits kb_syms] in Hf. rewrite lk_app in Hf.
    unfold sch_theory in Hf. rewrite ks_fk in Hf.
    change (col_fks (sch_collage (Gen := Empty_set) (Sk := Empty_set) (map_dst M)))
      with (sch_fks (map_dst M)) in Hf.
    rewrite Ek' in Hf. injection Hf as _ <-.
    destruct Hl as [[L1 [_ Hl]] [Hsi _]].
    destruct s1 as [ty|x]; [discriminate|].
    cbn in Hsi. destruct (img x) as [x2|] eqn:Ex; [|discriminate].
    unfold sort_of in Hl.
    assert (Hs : ks1 S1 [] (tm_subst (fun _ => b) (col_sch_lift (Gen := Gen) (Sk := Sk) g))
                 = Some (inr x)).
    { apply (sortT (Gend := Gend) (Skd := Skd) (map_src M) I Hsch L1 [(v, inr s)] g x
               (fun _ => b) [] Hl).
      intros y e' Hy. apply lookup1 in Hy. destruct Hy as [_ E]. injection E as ->.
      exact Hb. }
    destruct (PIs _ _ Hp) as [s4 [H1 H2]]. rewrite Hs in H2. injection H2 as <-.
    exists x. split; [exact H1|]. injection Hsi as <-. exact Ex.
  Qed.

  Lemma fsort : forall k e1 e2 c2 s2,
    symJ (h_fk k) S2 = Some ([inr e1], inr e2) ->
    lit_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d
        (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M))
        [(v, inr c2)] (t_fk k (t_var v)) s2 -> s2 = inr e2.
  Proof.
    intros k e1 e2 c2 s2 Hk Hf.
    rewrite ks_fk in Hk.
    destruct (assoc_lookup Fk2d k (col_fks (inst_collage J))) as [[a0 b0]|] eqn:Ek;
      [|discriminate].
    injection Hk as -> ->.
    assert (Ek' : assoc_lookup Fk2d k (sch_fks (map_dst M)) = Some (e1, e2)).
    { rewrite <- HJ. exact Ek. }
    destruct Hf as [L2 [_ Hf]]. unfold sort_of in Hf.
    apply ksort_fk_inv in Hf. destruct Hf as [s3 [Hf _]].
    cbn [with_lits kb_syms] in Hf. rewrite lk_app in Hf.
    unfold sch_theory in Hf. rewrite ks_fk in Hf.
    change (col_fks (sch_collage (Gen := Empty_set) (Sk := Empty_set) (map_dst M)))
      with (sch_fks (map_dst M)) in Hf.
    rewrite Ek' in Hf. injection Hf as _ <-. reflexivity.
  Qed.

  Lemma j_fk_fun : forall k e1 e2 b b' a a',
    symJ (h_fk k) S2 = Some ([inr e1], inr e2) -> elJ e1 b -> elJ e1 b' ->
    PI b b' -> FiJ k b a -> FiJ k b' a' -> PI a a'.
  Proof.
    intros k e1 e2 b b' a a' Hk _ _ Hbb
      (s0 & c2 & s2 & s1 & g & Hb & Hi & Hf & Hl & Hp)
      (s0' & c2' & s2' & s1' & g' & Hb' & Hi' & Hf' & Hl' & Hp').
    destruct (PIs _ _ Hbb) as [s5 [E1 E2]]. rewrite Hb in E1. rewrite Hb' in E2.
    rewrite <- E1 in E2. injection E2 as ->.
    rewrite Hi in Hi'. injection Hi' as <-.
    pose proof (fsort _ _ _ _ _ Hk Hf) as ->.
    pose proof (fsort _ _ _ _ _ Hk Hf') as ->.
    destruct (proj2 (Hdopf s0 c2 v _ _ (ens_of _ _ Hb) Hi Hf) _ _ _ _ Hl Hl')
      as [<- [L3 [_ HP]]].
    destruct Hl as [[L1 [_ Hs1]] [Hsi _]].
    destruct s1 as [ty|x]; [discriminate|].
    unfold sort_of in Hs1.
    pose proof (ent_L (map_src M) L1 L3 _ _ _ Hs1) as Hs3.
    pose proof (m1_cor (Gend := Gend) (Skd := Skd) (map_src M) I Hsch L3 v s0 g g' x b b'
                  HP Hs3 Hb Hbb) as Hm.
    exact (PItr _ _ _ Hp (PItr _ _ _ Hm (PIsym _ _ Hp'))).
  Qed.

  Lemma j_fk_tot : forall k e1 e2 b,
    symJ (h_fk k) S2 = Some ([inr e1], inr e2) -> elJ e1 b ->
    exists a, FiJ k b a /\ elJ e2 a.
  Proof.
    intros k e1 e2 b Hk Hel. pose proof Hel as [s [Hb Hi]].
    pose proof Hk as Hk0. rewrite ks_fk in Hk0.
    destruct (assoc_lookup Fk2d k (col_fks (inst_collage J))) as [[a0 b0]|] eqn:Ek;
      [|discriminate].
    injection Hk0 as -> ->.
    assert (Ek' : assoc_lookup Fk2d k (sch_fks (map_dst M)) = Some (e1, e2)).
    { rewrite <- HJ. exact Ek. }
    assert (Hls : lit_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d
        (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M))
        [(v, inr e1)] (t_fk k (t_var v)) (inr e2)).
    { exists []. split; [constructor|]. unfold sort_of.
      eapply ksort_fk_intro.
      - cbn [with_lits kb_syms map]. rewrite app_nil_r. unfold sch_theory.
        rewrite ks_fk. change (col_fks (sch_collage (Gen := Empty_set) (Sk := Empty_set)
          (map_dst M))) with (sch_fks (map_dst M)). rewrite Ek'. reflexivity.
      - cbn [kb_sort ctx_lookup]. destruct (Vd v v) as [_|C]; [reflexivity|].
        exfalso. apply C. reflexivity. }
    destruct (proj1 (Hdopf s e1 v _ _ (ens_of _ _ Hb) Hi Hls)) as (s1 & g & Hl).
    pose proof Hl as Hl0.
    destruct Hl0 as [[L1 [_ Hs1]] [Hsi _]].
    destruct s1 as [ty|x]; [discriminate|].
    unfold sort_of in Hs1.
    assert (Hs : ks1 S1 [] (tm_subst (fun _ => b) (col_sch_lift (Gen := Gen) (Sk := Sk) g))
                 = Some (inr x)).
    { apply (sortT (Gend := Gend) (Skd := Skd) (map_src M) I Hsch L1 [(v, inr s)] g x
               (fun _ => b) [] Hs1).
      intros y e' Hy. apply lookup1 in Hy. destruct Hy as [_ E]. injection E as ->.
      exact Hb. }
    assert (HF : FiJ k b (tm_subst (fun _ => b) (col_sch_lift (Gen := Gen) (Sk := Sk) g))).
    { exists s, e1, (inr e2), (inr x), g.
      split; [exact Hb|]. split; [exact Hi|]. split; [exact Hls|]. split; [exact Hl|].
      exact (PIr _ _ Hs). }
    eexists. split; [exact HF|]. exact (j_fk_el _ _ _ _ _ Hk Hel HF).
  Qed.
End JM.
