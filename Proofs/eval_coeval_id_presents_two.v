(* Helpers for piece eval-coeval-id-presents: what co-eval
   along the identity query holds (its generators, its equations), and
   conjunct (2) of the statement: every entity term of P is provably a
   generator of P. Statement: Spec/eval_coeval_id_presents.v.
   P is any presentation with coeval_pres S JT JA (query_id v S) = ce_ok P;
   the one fact about J's tables used (idp_en_terms) is that a foreign key
   sends a row of its source to a row of its target (hypothesis Hfkrow). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_instance
  Spec.base_transform Spec.base_saturate Spec.base_talg Spec.rel_query
  Spec.eval_coeval_pres Spec.base_collage.
From CqlCoq Require Spec.eval_query_id Proofs.eval_query_id Spec.base_term_type
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_decide_cong
  Spec.base_decide_free.
From CqlCoq Require Proofs.base_saturate Proofs.base_term Proofs.base_talg
  Proofs.base_saturate_correct Proofs.base_inst_model_sound_part1.
From CqlCoq Require Import Proofs.eval_coeval_chain_pres
  Proofs.base_inst_model_sound_lookup.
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

Lemma idp_key_some {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (x : X) (l : list (K * X)) :
  In (k, x) l -> exists y, key_lookup dec k l = Some y.
Proof.
  induction l as [|[k' x'] l IH]; [intros []|]. intros [E|H]; cbn.
  - injection E as -> ->. destruct (dec k k); [eexists; reflexivity|congruence].
  - destruct (dec k k'); [eexists; reflexivity|exact (IH H)].
Qed.

Section IdPres.

  Variables V Ty Sym En Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Variable v : V.
  Variable S : schema V Ty En Sym Fk Att Obj.
  Variable JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable JA : talg V Ty Sym Sk Att Obj.
  Variable P : inst_pres V Ty En Sym Fk Att (ce_gen V En) (ce_sk V En Sk Att) Obj.

  Local Notation Q := (Spec.eval_query_id.query_id v S).
  Local Notation G := (ce_gen V En).
  Local Notation K := (ce_sk V En Sk Att).
  Local Notation GD := (ce_gen_eq_dec V_eq_dec En_eq_dec).
  Local Notation KD := (ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att_eq_dec).
  Local Notation tm := (term V Ty Sym Fk Att G K Obj).
  Local Notation KS := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec).

  Hypothesis HP : coeval_pres V Ty Sym En Fk Att En Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec
    Att_eq_dec Sk_eq_dec Obj_eq_dec S JT JA Q = ce_ok P.

  Lemma idp_sch : inst_sch P = S.
  Proof.
    exact (cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP).
  Qed.

  Lemma qid_block_in t : In t (sch_ens S) ->
    q_block_of En_eq_dec Q t = Some (Spec.eval_query_id.query_id_block v t).
  Proof.
    exact (proj1 (Proofs.eval_query_id.query_id_block_of_proof V Ty En Sym Fk Att Obj
      En_eq_dec v S t)).
  Qed.

  Lemma qid_block_some t b : q_block_of En_eq_dec Q t = Some b ->
    In t (sch_ens S) /\ b = Spec.eval_query_id.query_id_block v t.
  Proof.
    intro H.
    destruct (Proofs.eval_query_id.query_id_block_of_proof V Ty En Sym Fk Att Obj
      En_eq_dec v S t) as [H1 H2].
    destruct (in_dec En_eq_dec t (sch_ens S)) as [Hi|Hn].
    - rewrite (H1 Hi) in H. injection H as <-. auto.
    - rewrite (H2 Hn) in H. discriminate.
  Qed.

  Lemma qid_fk_some k c : q_fk_of Fk_eq_dec Q k = Some c ->
    c = Spec.eval_query_id.query_id_fk (Ty:=Ty) (Sym:=Sym) (Att:=Att) (Obj:=Obj) v k.
  Proof.
    intro H.
    destruct (Proofs.eval_query_id.query_id_fk_of_proof V Ty En Sym Fk Att Obj
      Fk_eq_dec v S k) as [H1 H2].
    destruct (in_dec Fk_eq_dec k (map fst (sch_fks S))) as [Hi|Hn].
    - rewrite (H1 Hi) in H. injection H as <-. reflexivity.
    - rewrite (H2 Hn) in H. discriminate.
  Qed.

  Lemma qid_att_some a r : q_att_of Att_eq_dec Q a = Some r ->
    r = Spec.eval_query_id.query_id_att (Ty:=Ty) (Sym:=Sym) (Fk:=Fk) (Obj:=Obj) v a.
  Proof.
    intro H.
    destruct (Proofs.eval_query_id.query_id_att_of_proof V Ty En Sym Fk Att Obj
      Att_eq_dec v S a) as [H1 H2].
    destruct (in_dec Att_eq_dec a (map fst (sch_atts S))) as [Hi|Hn].
    - rewrite (H1 Hi) in H. injection H as <-. reflexivity.
    - rewrite (H2 Hn) in H. discriminate.
  Qed.

  (* ---------------- generators ---------------- *)

  Lemma idp_gens_in (g : G) en : In (g, en) (inst_gens P) ->
    exists j, g = (v, j, en) /\ In en (sch_ens S) /\ In j (sat_en En_eq_dec JT en).
  Proof.
    intro H.
    destruct (cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP g en H)
      as [v0 [j [t [b [-> [Ht [Hj [Hb Hv]]]]]]]].
    apply qid_block_some in Hb as [_ ->].
    cbn in Hv. destruct Hv as [Hv|[]]. injection Hv as E1 E2. subst.
    exists j. auto.
  Qed.

  Lemma idp_gens_of j en : In en (sch_ens S) -> In j (sat_en En_eq_dec JT en) ->
    In (((v, j, en) : G), en) (inst_gens P).
  Proof.
    intros He Hj.
    apply (cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP
      v j en (Spec.eval_query_id.query_id_block v en) en He Hj).
    - exact (qid_block_in en He).
    - cbn. left. reflexivity.
  Qed.

  Lemma idp_gen_key (g : G) en : In (g, en) (inst_gens P) ->
    key_lookup GD g (inst_gens P) = Some en.
  Proof.
    intro H. destruct (idp_key_some GD g en _ H) as [e He].
    pose proof (Proofs.base_saturate.key_lookup_in _ _ GD _ _ _ He) as Hi.
    destruct (idp_gens_in g en H) as [j [-> _]].
    destruct (idp_gens_in _ e Hi) as [j' [E _]]. injection E as _ <-. exact He.
  Qed.

  (* ---------------- equations ---------------- *)

  Lemma idp_eqs_in e : In e (inst_eqs P) ->
    In e (ce_talg_eqs V Ty Sym Fk Att En Att Sk Obj V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Att_eq_dec Sk_eq_dec
            Obj_eq_dec JA) \/
    (exists t j k t2 j', In t (sch_ens S) /\ In j (sat_en En_eq_dec JT t) /\
       sat_fk Fk_eq_dec JT k j = Some j' /\
       e = Build_inst_eq (t_gen ((v, j', t2) : G)) (t_fk k (t_gen ((v, j, t) : G)))) \/
    (exists t j a, In t (sch_ens S) /\ In j (sat_en En_eq_dec JT t) /\
       (exists ty, In (inr (j, a), ty) (talg_sks JA)) /\
       e = Build_inst_eq (t_sk (inr (inr (j, a)) : K)) (t_att a (t_gen ((v, j, t) : G)))).
  Proof.
    intro H.
    destruct (cep_eqs_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP e H)
      as [Ht|[t [j [es [Ht [Hj [Hr He]]]]]]]; [left; exact Ht|right].
    unfold ce_row_eqs, ce_block in Hr.
    rewrite (qid_block_in t Ht) in Hr.
    match type of Hr with context [ce_all ?f (fks_from ?a ?b ?c ?d)] =>
      destruct (ce_all f (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hr] end.
    match type of Hr with context [ce_all ?f (atts_from ?a ?b ?c ?d)] =>
      destruct (ce_all f (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hr] end.
    injection Hr as <-.
    cbn [ce_where_eqs Spec.eval_query_id.query_id_block qb_where flat_map app] in He.
    apply in_app_or in He as [He|He].
    - left. destruct (cep_all_in _ _ _ Ef e He) as [[k t2] [bs [Hp [Hf Hb]]]].
      cbn [fst snd] in Hf. unfold ce_fk_eqs, q_fk_transform in Hf.
      cbn [q_dst Spec.eval_query_id.query_id] in Hf.
      match type of Hf with context [match ?x with Some _ => _ | None => _ end] =>
        destruct x as [[e1 e2]|] eqn:Ek; [|discriminate Hf] end.
      destruct (q_block_of En_eq_dec Q e2) as [b2|] eqn:E2; [|discriminate Hf].
      apply qid_block_some in E2 as [_ ->].
      destruct (q_block_of En_eq_dec Q e1) as [b1|] eqn:E1; [|discriminate Hf].
      destruct (q_fk_of Fk_eq_dec Q k) as [c|] eqn:Ec; [|discriminate Hf].
      apply qid_fk_some in Ec. subst c.
      cbn in Hf. destruct (V_eq_dec v v) as [_|N]; [|congruence].
      destruct (sat_fk Fk_eq_dec JT k j) as [j'|] eqn:Ej; [|discriminate Hf].
      cbn in Hf. injection Hf as <-. destruct Hb as [<-|[]].
      exists t, j, k, t2, j'. auto.
    - right. destruct (cep_all_in _ _ _ Ea e He) as [[a ty] [bs [Hp [Hf Hb]]]].
      cbn [fst snd] in Hf. unfold ce_att_eqs in Hf.
      destruct (q_att_of Att_eq_dec Q a) as [r|] eqn:Er; [|discriminate Hf].
      apply qid_att_some in Er. subst r.
      destruct (talg_att_value Att_eq_dec Sk_eq_dec JA j a) as [y|] eqn:Ey;
        [|discriminate Hf].
      apply Proofs.base_talg.talg_att_value_spec_proof in Ey as [-> Hty].
      cbn in Hf. injection Hf as <-. destruct Hb as [<-|[]].
      exists t, j, a. auto.
  Qed.

  (* The foreign-key equation of a row: k sends the copy (v, j, t) to the
     copy (v, j', t2). *)
  Lemma idp_fk_eq t j k t2 : In t (sch_ens S) -> In j (sat_en En_eq_dec JT t) ->
    key_lookup Fk_eq_dec k (sch_fks S) = Some (t, t2) ->
    exists j', sat_fk Fk_eq_dec JT k j = Some j' /\ In t2 (sch_ens S) /\
      In (Build_inst_eq (t_gen ((v, j', t2) : G)) (t_fk k (t_gen ((v, j, t) : G))))
         (inst_eqs P).
  Proof.
    intros Ht Hj Hk.
    destruct (cep_eqs_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP t j Ht Hj)
      as [es [Hr Hin]].
    unfold ce_row_eqs, ce_block in Hr.
    rewrite (qid_block_in t Ht) in Hr.
    match type of Hr with context [ce_all ?f (fks_from ?a ?b ?c ?d)] =>
      destruct (ce_all f (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hr] end.
    match type of Hr with context [ce_all ?f (atts_from ?a ?b ?c ?d)] =>
      destruct (ce_all f (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hr] end.
    injection Hr as <-.
    assert (Hp : In (k, t2) (fks_from En_eq_dec Fk_eq_dec S t)).
    { unfold fks_from. apply in_map_iff. exists (k, (t, t2)). split; [reflexivity|].
      apply filter_In. split.
      - apply Proofs.base_saturate_correct.key_first. exact Hk.
      - cbn. destruct (En_eq_dec t t); [reflexivity|congruence]. }
    destruct (cep_all_ok _ _ _ Ef (k, t2) Hp) as [bs [Hf Hb]].
    cbn [fst snd] in Hf. unfold ce_fk_eqs, q_fk_transform in Hf.
    cbn [q_dst Spec.eval_query_id.query_id] in Hf.
    rewrite <- Proofs.base_inst_model_sound_part1.assoc_key in Hk.
    rewrite Hk in Hf.
    destruct (q_block_of En_eq_dec Q t2) as [b2|] eqn:E2; [|discriminate Hf].
    apply qid_block_some in E2 as [Ht2 ->].
    destruct (q_block_of En_eq_dec Q t) as [b1|] eqn:E1; [|discriminate Hf].
    destruct (q_fk_of Fk_eq_dec Q k) as [c|] eqn:Ec; [|discriminate Hf].
    apply qid_fk_some in Ec. subst c.
    cbn in Hf. destruct (V_eq_dec v v) as [_|N]; [|congruence].
    destruct (sat_fk Fk_eq_dec JT k j) as [j'|] eqn:Ej; [|discriminate Hf].
    cbn in Hf. injection Hf as <-.
    exists j'. split; [reflexivity|]. split; [exact Ht2|].
    apply Hin. cbn [ce_where_eqs Spec.eval_query_id.query_id_block qb_where flat_map app].
    apply in_or_app. left. apply Hb. left. reflexivity.
  Qed.

  (* ---------------- labelled nulls: only J's type-algebra generators ---- *)

  Lemma idp_sks : inst_sks P = ce_talg_sks _ _ _ _ _ _ _ JA.
  Proof.
    revert HP. unfold coeval_pres, ce_per_row.
    match goal with |- match ce_all ?f ?l with _ => _ end = _ -> _ =>
      destruct (ce_all f l) as [gs|er]; [|discriminate] end.
    match goal with |- match ce_all ?f ?l with _ => _ end = _ -> _ =>
      destruct (ce_all f l) as [ss|er] eqn:Es; [|discriminate] end.
    match goal with |- match ce_all ?f ?l with _ => _ end = _ -> _ =>
      destruct (ce_all f l) as [es|er]; [|discriminate] end.
    intro H; inversion H; subst P; clear H; simpl.
    destruct ss as [|b ss]; [apply app_nil_r|exfalso].
    destruct (cep_per_row_in _ _ _ _ _ _ _ _ _ En_eq_dec S JT _ (b :: ss) Es b
      (or_introl eq_refl)) as [t [j [bs [Ht [Hj [Hf Hb]]]]]].
    unfold ce_row_sks, ce_block in Hf. rewrite (qid_block_in t Ht) in Hf.
    injection Hf as <-. cbn in Hb. destruct Hb.
  Qed.

  (* ---------------- conjunct (2) ---------------- *)

  Local Notation PT := (Spec.base_saturate_correct.col_theory (inst_collage P)).
  Local Notation PSO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec PT).
  Local Notation PPV := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec PT).
  Local Notation PET := (Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P).
  Local Notation PPR := (Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P).

  Lemma idp_col_gens : col_gens (inst_collage P) = inst_gens P.
  Proof. reflexivity. Qed.
  Lemma idp_col_fks : col_fks (inst_collage P) = sch_fks S.
  Proof. rewrite <- idp_sch. reflexivity. Qed.

  Lemma idp_gen_sort (g : G) en c : In (g, en) (inst_gens P) ->
    PSO c (t_gen g) = Some (inr en).
  Proof.
    intro H. unfold Spec.base_decide_sound.sort_of. apply ks_gen_iff.
    cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory col_to_kb].
    rewrite gen_lk, idp_col_gens, (idp_gen_key g en H). reflexivity.
  Qed.

  Lemma idp_fk_sort k (u : tm) e1 e2 c :
    key_lookup Fk_eq_dec k (sch_fks S) = Some (e1, e2) ->
    PSO c u = Some (inr e1) -> PSO c (t_fk k u) = Some (inr e2).
  Proof.
    intros Hk Hu. unfold Spec.base_decide_sound.sort_of. eapply ks_fk_intro; [|exact Hu].
    cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory col_to_kb].
    rewrite fk_lk, idp_col_fks, Hk. reflexivity.
  Qed.

  Lemma idp_ax (l r : tm) : In (Build_inst_eq l r) (inst_eqs P) ->
    In ([], l, r) (Spec.base_decide_free.kb_eqs PT).
  Proof.
    intro H.
    cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory col_to_kb].
    apply in_map_iff. exists (inst_eq_to_col (En:=En) (Build_inst_eq l r)).
    split; [reflexivity|]. unfold inst_collage. cbn [col_eqs].
    apply in_or_app. right. apply in_map. exact H.
  Qed.

  Hypothesis Hfkrow : forall t j k t2 j', In t (sch_ens S) ->
    In j (sat_en En_eq_dec JT t) ->
    key_lookup Fk_eq_dec k (sch_fks S) = Some (t, t2) ->
    sat_fk Fk_eq_dec JT k j = Some j' -> In j' (sat_en En_eq_dec JT t2).

  Lemma idp_two : forall en (t : tm), PET en t ->
    exists g : G, In (g, en) (inst_gens P) /\ PPR t (t_gen g).
  Proof.
    intros en t; revert t en.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G K Obj
      (fun t => forall en, PET en t ->
         exists g : G, In (g, en) (inst_gens P) /\ PPR t (t_gen g))
      _ _ _ _ _ _ _).
    - intros x en H. unfold Spec.base_saturate_correct.pres_en_term,
        Spec.base_decide_sound.sort_of in H. cbn in H. discriminate.
    - intros f args _ en H.
      unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of in H.
      apply ks_sym_iff in H as [ss [Hl _]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb] in Hl.
      rewrite sym_lk in Hl.
      match type of Hl with context [key_lookup ?d ?f ?l] =>
        destruct (key_lookup d f l) as [[tys ty]|]; cbn in Hl; congruence end.
    - intros a u _ en H.
      unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of in H.
      apply ks_att_inv in H as [s0 [Hl _]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb] in Hl.
      rewrite att_lk in Hl.
      match type of Hl with context [key_lookup ?d ?f ?l] =>
        destruct (key_lookup d f l) as [[e1 ty]|]; cbn in Hl; congruence end.
    - intros k u IH en H. pose proof H as H0.
      unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of in H.
      apply ks_fk_inv in H as [s0 [Hl Hu]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb] in Hl.
      rewrite fk_lk, idp_col_fks in Hl.
      destruct (key_lookup Fk_eq_dec k (sch_fks S)) as [[e1 e2]|] eqn:Ek;
        [|discriminate Hl].
      cbn in Hl. injection Hl as <- <-.
      destruct (IH e1 Hu) as [g [Hg Hpv]].
      destruct (idp_gens_in g e1 Hg) as [j [-> [Ht Hj]]].
      destruct (idp_fk_eq e1 j k e2 Ht Hj Ek) as [j' [Hj' [Ht2 Hin]]].
      assert (Hg' : In (((v, j', e2) : G), e2) (inst_gens P)).
      { apply idp_gens_of; [exact Ht2|exact (Hfkrow e1 j k e2 j' Ht Hj Ek Hj')]. }
      exists (v, j', e2). split; [exact Hg'|].
      unfold Spec.base_saturate_correct.pres_provable.
      assert (Sf : PSO [] (t_fk k (t_gen ((v, j, e1) : G))) = Some (inr e2)).
      { apply (idp_fk_sort k _ e1 e2 [] Ek). exact (idp_gen_sort _ _ [] Hg). }
      eapply Spec.base_decide_sound.pv_trans.
      + eapply Spec.base_decide_sound.pv_fk; [exact Hpv|exact H0|exact Sf].
      + apply Spec.base_decide_sound.pv_symm.
        eapply Spec.base_decide_sound.pv_ax;
          [exact (idp_ax _ _ Hin)|intros x s Hx; destruct Hx
          |exact (idp_gen_sort _ _ [] Hg')|exact Sf].
    - intros g en H. pose proof H as H0.
      unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of in H.
      apply ks_gen_iff in H.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb] in H.
      rewrite gen_lk, idp_col_gens in H.
      destruct (key_lookup GD g (inst_gens P)) as [e|] eqn:Ek; [|discriminate H].
      cbn in H. injection H as ->.
      exists g. split; [eapply Proofs.base_saturate.key_lookup_in; exact Ek|].
      unfold Spec.base_saturate_correct.pres_provable.
      eapply Spec.base_decide_sound.pv_refl; [intros x s Hx; destruct Hx|exact H0].
    - intros g en H.
      unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of in H.
      apply ks_sk_iff in H.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb] in H.
      rewrite sk_lk in H.
      match type of H with context [key_lookup ?d ?f ?l] =>
        destruct (key_lookup d f l) as [ty|]; cbn in H; congruence end.
    - intros o ty en H.
      unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of in H.
      apply ks_obj_iff in H.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb] in H.
      apply obj_lk_some in H as [E _]. discriminate E.
  Qed.

End IdPres.
