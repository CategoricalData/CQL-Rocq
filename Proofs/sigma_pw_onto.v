(* Proof for piece sigma-pw-onto. Statement: Spec/sigma_pw_onto.v.
   Section Onto: onto_main (induction on the J-term) relative to
   STEP, the foreign-key lifting step; step_proof proves STEP from is_dopf
, using LIFT / TRL / TRS / WSL / path_inr of
   Proofs.sigma_pw_trans_prov and SORT1 of Proofs.sigma_pw_onto_src.
   sigma_pw_onto_proof assembles them from pw_setting. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise Spec.sigma_pw_onto.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.base_decide_sound
  Proofs.sigma_pw_trans_sort Proofs.sigma_pw_onto_src.
From CqlCoq Require Proofs.sigma_pw_trans_prov.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma lk_gen_back {Gen En1 En2 : Type} (Gend : forall x y : Gen, {x = y} + {x <> y})
  (f : En1 -> option En2)
  (L1 : list (Gen * En1)) (L2 : list (Gen * En2)) :
  Forall2 (fun p p' => fst p' = fst p /\ f (snd p) = Some (snd p')) L1 L2 ->
  forall g e', assoc_lookup Gend g L2 = Some e' ->
  exists e, assoc_lookup Gend g L1 = Some e /\ f e = Some e'.
Proof.
  intros HF.
  induction HF as [|[g1 e1] [g2 e2] L1' L2' [Hf Hm] _ IH]; intros g e H;
    cbn in H; [discriminate|].
  cbn in Hf, Hm. subst g2. cbn.
  destruct (Gend g g1) as [->|n].
  - injection H as <-. exists e1. split; [reflexivity | exact Hm].
  - exact (IH g e H).
Qed.

Lemma lk_in_gen {Gen En : Type} (Gend : forall x y : Gen, {x = y} + {x <> y})
  (L : list (Gen * En)) g e : assoc_lookup Gend g L = Some e -> In (g, e) L.
Proof.
  induction L as [|[g1 e1] L IH]; cbn; [discriminate|].
  destruct (Gend g g1) as [->|n]; intro H.
  - injection H as <-. left. reflexivity.
  - right. exact (IH H).
Qed.

Section Onto.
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
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hsch : inst_sch I = map_src M.
  Variable Hg : Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img En1d M (snd p) = Some (snd p'))
          (inst_gens I) (inst_gens J).
  Variable Hgens_ens : forall g e, In (g, e) (inst_gens I) -> In e (sch_ens (map_src M)).

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation S2 := (kb_syms (col_to_kb (inst_collage J))).
  Local Abbreviation PV2 := (provable Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d
                               (col_to_kb (inst_collage J))).
  Local Abbreviation tr := (map_trans_term Vd Fk1d Att1d M).

  Definition fib t := fibre En1d En2d M t.

  Lemma fib_in : forall s t, In s (fib t) <->
    In s (sch_ens (map_src M)) /\ map_en_img En1d M s = Some t.
  Proof.
    intros s t. unfold fib, fibre. rewrite filter_In, nodup_In.
    split.
    - intros [H1 H2]. split; [exact H1|].
      destruct (map_en_img En1d M s) as [t'|]; [|discriminate].
      destruct (En2d t' t) as [->|]; [reflexivity | discriminate].
    - intros [H1 H2]. split; [exact H1|]. rewrite H2.
      destruct (En2d t t); [reflexivity | contradiction].
  Qed.


  (* The foreign-key lifting step: proved below as step_proof. *)
  Definition STEP : Prop :=
    forall (s0 : En1) (u0 : tm1) (w0 : tm2) (f : Fk2) (a t : En2),
      In s0 (sch_ens (map_src M)) ->
      ks1 S1 [] u0 = Some (inr s0) -> tr u0 = tr_ok w0 ->
      ks2 S2 [] w0 = Some (inr a) ->
      map_en_img En1d M s0 = Some a ->
      assoc_lookup Fk2d f (sch_fks (map_dst M)) = Some (a, t) ->
      exists s1 u w', In s1 (fib t) /\ ks1 S1 [] u = Some (inr s1) /\
        tr u = tr_ok w' /\ PV2 [] (t_fk f w0) w'.


  (* ---- the foreign-key lifting step, from is_dopf ---- *)

  Local Abbreviation E0 := Spec.base_mapping_eqs.empty_set_eq_dec.

  Lemma step_proof (fk_var v : V)
    (Hwf : map_wf java_tys obj_test fk_var M)
    (Hdopf : is_dopf Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd
               java_tys obj_test M) : STEP.
  Proof.
    intros s0 u0 w0 f a t Hens Hu Htr Hw0 Himg E.
    (* (a) the target arrow f out of a, in the context (v: a) *)
    assert (Hls : lit_sort Vd Tyd Symd Fk2d Att2d E0 E0 Objd En2d
        (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M))
        [(v, inr a)] (t_fk f (t_var v)) (inr t)).
    { exists []. split; [constructor|]. unfold sort_of.
      eapply ksort_fk_intro.
      - cbn [with_lits kb_syms map]. rewrite app_nil_r. unfold sch_theory.
        rewrite ks_fk. change (col_fks (sch_collage (map_dst M)))
          with (sch_fks (map_dst M)). rewrite E. reflexivity.
      - cbn [kb_sort ctx_lookup]. destruct (Vd v v) as [_|C]; [reflexivity|].
        exfalso. apply C. reflexivity. }
    destruct (proj1 (Hdopf s0 a v (t_fk f (t_var v)) (inr t) Hens Himg Hls))
      as (s1 & g & HLs & Himg1 & g' & Htg & HLp).
    destruct s1 as [ty|e1]; [discriminate|].
    cbn [sort_img] in Himg1.
    destruct (map_en_img En1d M e1) as [t1|] eqn:Ei; [|discriminate].
    assert (Ht1 : t1 = t) by (inversion Himg1; reflexivity). subst t1.
    (* (b) the lift g is an entity term of I's collage in (v: s0) *)
    destruct HLs as [L1 [_ HLs]]. unfold sort_of in HLs.
    pose proof (SORT1 (Gend := Gend) (Skd := Skd) M I Hsch L1 g _ _ HLs) as K1.
    (* (c) its translation is the lift of g' *)
    destruct (Proofs.sigma_pw_trans_prov.TRL M I Hsch g _ _ g' K1 Htg) as [Etr Pg].
    set (sg := fun z => if Vd z v then u0 else t_var z).
    set (sg' := fun z => if Vd z v then w0 else t_var z).
    assert (Hsg : forall x e0, ctx_lookup V Ty En1 Vd x [(v, inr s0)] = Some (inr e0) ->
                    tr (sg x) = tr_ok (sg' x)).
    { intros x e0 Hx. cbn [ctx_lookup] in Hx. unfold sg, sg'.
      destruct (Vd x v); [exact Htr | discriminate]. }
    pose proof (Proofs.sigma_pw_trans_prov.TRS M I Hsch _ _ _ sg sg' K1 Hsg _ Etr)
      as Etr'.
    exists e1, (tm_subst sg (col_sch_lift g)), (tm_subst sg' (col_sch_lift g')).
    split; [|split; [|split]].
    - apply fib_in. split; [|exact Ei].
      pose proof Hwf as Hw. destruct Hw as [_ [_ [_ [W4 _]]]].
      apply (W4 e1 t). apply maps_to_in. apply (lk_some En1d). exact Ei.
    - pose proof (sort_subst _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
                    (col_to_kb (inst_collage I)) [] [(v, inr s0)] sg) as A.
      unfold sort_of in A. rewrite A.
      + exact K1.
      + intros x s Hx. unfold sort_of in Hx |- *. cbn [kb_sort ctx_lookup] in Hx.
        unfold sg. destruct (Vd x v); [|discriminate].
        injection Hx as <-. exact Hu.
      + rewrite K1. discriminate.
    - exact Etr'.
    - (* (d) carry the lift's provable equality into J *)
      destruct HLp as [L [_ HP]].
      destruct (Proofs.sigma_pw_trans_prov.WSL M L _ _ _ HP) as [_ [s [Hs1 _]]].
      assert (HC : forall x s0', ctx_lookup V Ty En2 Vd x [(v, inr a)] = Some s0' ->
                     exists e0, s0' = inr e0).
      { intros x s0' Hx. cbn [ctx_lookup] in Hx.
        destruct (Vd x v); [|discriminate].
        injection Hx as <-. eexists; reflexivity. }
      destruct (Proofs.sigma_pw_trans_prov.path_inr M L g' _ s Pg HC Hs1) as [e2 ->].
      pose proof (Proofs.sigma_pw_trans_prov.LIFT (En1 := En1) (Gend := Gend) (Skd := Skd) M J HJ L _ _ _ HP e2 Hs1)
        as HL.
      cbn [Proofs.sigma_pw_trans_prov.ent] in HL.
      apply pv_symm.
      assert (Hf : t_fk f w0 = tm_subst sg' (col_sch_lift (t_fk f (t_var v)))).
      { cbn [col_sch_lift tm_subst]. unfold sg'.
        destruct (Vd v v) as [_|C]; [reflexivity | exfalso; apply C; reflexivity]. }
      rewrite Hf.
      apply pv_subst with (theta := [(v, inr a)]).
      + exact HL.
      + intros x s' Hx. destruct Hx.
      + intros x s' Hx. unfold sort_of in Hx |- *. cbn [kb_sort ctx_lookup] in Hx.
        unfold sg'. destruct (Vd x v); [|discriminate].
        injection Hx as <-. exact Hw0.
  Qed.

  Lemma onto_main (HS : STEP) : forall (w : tm2) t, ks2 S2 [] w = Some (inr t) ->
    exists s u w', In s (fib t) /\ ks1 S1 [] u = Some (inr s) /\
      tr u = tr_ok w' /\ PV2 [] w w'.
  Proof.
    intros w. induction w as [x|f args|a arg IH|k arg IH|g|sk|o ty]; intros t H.
    - cbn [kb_sort ctx_lookup] in H. discriminate.
    - exfalso. destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 _]].
      apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
    - exfalso. destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [H1 _]].
      apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
    - destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 H2]].
      rewrite ks_fk in H1.
      destruct (assoc_lookup Fk2d k (col_fks (inst_collage J))) as [[a b]|] eqn:E;
        [|discriminate].
      assert (Ha : s0 = inr a) by (inversion H1; reflexivity).
      assert (Hb : b = t) by (inversion H1; reflexivity).
      subst s0 b.
      change (col_fks (inst_collage J)) with (sch_fks (inst_sch J)) in E.
      rewrite HJ in E.
      destruct (IH a H2) as [s0 [u0 [w0 [Hf [Hu [Htr Hp]]]]]].
      apply fib_in in Hf. destruct Hf as [Hens Himg].
      destruct (provable_well_sorted_proof _ _ _ _ _ _ _ _ _
             Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d _ [] arg w0 Hp)
        as [Hd [s [Hs1 Hs2]]].
      unfold sort_of in Hs1, Hs2.
      assert (Hs : s = inr a) by (rewrite H2 in Hs1; inversion Hs1; reflexivity).
      subst s.
      destruct (HS s0 u0 w0 k a t Hens Hu Htr Hs2 Himg E) as [s1 [u [w' [Hf1 [Hu1 [Htr1 Hp1]]]]]].
      exists s1, u, w'. split; [exact Hf1|]. split; [exact Hu1|]. split; [exact Htr1|].
      eapply pv_trans; [|exact Hp1].
      assert (HL : sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd
         (h_fk Ty Sym Fk2 Att2 Gen Sk Obj k) S2 = Some ([inr a], inr t)).
      { rewrite ks_fk. change (col_fks (inst_collage J)) with (sch_fks (inst_sch J)).
        rewrite HJ, E. reflexivity. }
      apply pv_fk with (s := inr t).
      + exact Hp.
      + unfold sort_of. exact (ksort_fk_intro _ _ _ _ _ _ HL H2).
      + unfold sort_of. exact (ksort_fk_intro _ _ _ _ _ _ HL Hs2).
    - cbn [kb_sort] in H. rewrite ks_gen in H.
      destruct (assoc_lookup Gend g (col_gens (inst_collage J))) as [e|] eqn:E;
        [|discriminate].
      assert (Hes : e = t) by (cbn in H; inversion H; reflexivity). subst e.
      assert (E' : assoc_lookup Gend g (inst_gens J) = Some t) by exact E.
      destruct (lk_gen_back Gend _ _ _ Hg g t E') as [s [E2 E3]].
      exists s, (t_gen g), (t_gen g). split.
      + apply fib_in. split; [|exact E3].
        apply (Hgens_ens g). exact (lk_in_gen Gend _ _ _ E2).
      + split.
        * cbn [kb_sort]. rewrite ks_gen.
          assert (E4 : assoc_lookup Gend g (col_gens (inst_collage I)) = Some s)
            by exact E2.
          rewrite E4. reflexivity.
        * split; [reflexivity|].
          apply pv_refl with (s := inr t).
          -- intros x y Hx. destruct Hx.
          -- unfold sort_of. cbn [kb_sort]. rewrite ks_gen, E. reflexivity.
    - exfalso. cbn [kb_sort] in H.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h_sk Ty Sym Fk2 Att2 Gen Sk Obj sk)
        S2) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss; [|discriminate]. injection H as H.
      apply lk_in in E. subst r.
      destruct (mem_inr _ _ _ _ E) as [[g E1]|[k E1]]; discriminate.
    - exfalso. apply ksort_obj_inv in H. apply lk_in in H.
      destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.
End Onto.

Lemma sigma_pw_onto_proof : Spec.sigma_pw_onto.sigma_pw_onto.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o Hset t w Hw.
  destruct Hset as (_ & _ & _ & Hwf & _ & Hdopf & Hiwf & Hsch & _ & _ & Hsgt).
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
    as (HJ & _ & Hg & _).
  assert (Hge : forall g e, In (g, e) (inst_gens I) -> In e (sch_ens (map_src M))).
  { intros g e H. rewrite <- Hsch. destruct Hiwf as [_ [_ [W3 _]]]. exact (W3 g e H). }
  unfold Spec.base_saturate_correct.pres_provable,
    Spec.base_saturate_correct.pres_en_term in *.
  unfold col_theory, sort_of in *.
  destruct (onto_main (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (Gend := Gd) (Skd := Skd) (Objd := Od)
              M I _ HJ Hg Hge
              (step_proof java_tys obj_test M I _ HJ Hsch fk_var fk_var Hwf Hdopf)
              w t Hw)
    as (s & u & w' & H1 & H2 & H3 & H4).
  exists s, u, w'. split; [exact H1|]. split; [exact H2|]. split; [exact H3 | exact H4].
Qed.

Print Assumptions sigma_pw_onto_proof.
