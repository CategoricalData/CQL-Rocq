(* Proofs for piece rel-colimit. Statements: Spec/rel_colimit.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Helper lemmas are above the theorems. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_transform Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_diverge_guard Spec.rel_colimit
  Proofs.base_saturate.
Set Warnings "-register-all".
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.


(* Case-split the [talg_of] call in hypothesis H (ta_stop | ta_ok). *)
Ltac destr_talg H :=
  match type of H with
  | context [talg_of ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12] =>
      destruct (talg_of a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) as [tA|tw] eqn:Ht
  end.

(* Case-split the [saturate_inst_guarded] call in H:
   gr_may_diverge | gr_run (run_ok | run_stop). *)
Ltac destr_sat H :=
  match type of H with
  | context [saturate_inst_guarded ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7] =>
      destruct (saturate_inst_guarded a1 a2 a3 a4 a5 a6 a7) as [tfk|[T|tw]] eqn:Hs
  end.

Ltac destr_sat_goal :=
  match goal with
  | |- context [saturate_inst_guarded ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7] =>
      destruct (saturate_inst_guarded a1 a2 a3 a4 a5 a6 a7) as [tfk|[T|tw]]
  end.

Ltac destr_talg_goal :=
  match goal with
  | |- context [talg_of ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12] =>
      destruct (talg_of a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) as [tA|tw]
  end.

(* ------------------------------------------------------------------ *)
(* Keys: first_keys keeps one entry per key.                           *)
(* ------------------------------------------------------------------ *)

Section Keys.

  Variables K X : Type.
  Variable K_eq_dec : forall x y : K, {x = y} + {x <> y}.

  Lemma filter_keys_nodup (P : K * X -> bool) (M : list (K * X)) :
    NoDup (map fst M) -> NoDup (map fst (filter P M)).
  Proof.
    induction M as [|[k v] M IH]; intro H.
    - cbn. constructor.
    - cbn [map] in H. inversion H as [|? ? Hk HM]; subst.
      cbn [filter]. destruct (P (k, v)) eqn:HP; cbn [map].
      + constructor.
        * intro Hin. apply in_map_iff in Hin.
          destruct Hin as [p [Hp Hpin]].
          apply filter_In in Hpin as [Hpin _].
          pose proof (in_map fst M p Hpin) as Hm.
          try rewrite Hp in Hm. exact (Hk Hm).
        * apply IH. exact HM.
      + apply IH. exact HM.
  Qed.

  Lemma neq_of_filter_true (k k' : K) :
    (if K_eq_dec k' k then false else true) = true -> k' <> k.
  Proof.
    intro H. revert H.
    destruct (K_eq_dec k' k) as [e|n]; intro H.
    - cbn in H. discriminate H.
    - exact n.
  Qed.

  Lemma first_keys_nodup (l : list (K * X)) :
    NoDup (map fst (first_keys K_eq_dec l)).
  Proof.
    induction l as [|[k v] l IH]; cbn.
    - constructor.
    - constructor.
      + intro Hin. apply in_map_iff in Hin.
        destruct Hin as [p [Hp Hpin]].
        apply filter_In in Hpin as [_ Hf].
        destruct p as [k' v']. cbn in Hp.
        apply (neq_of_filter_true k k' Hf). try exact Hp; try reflexivity.
      + apply filter_keys_nodup. exact IH.
  Qed.

  Lemma first_keys_in (l : list (K * X)) (p : K * X) :
    NoDup (map fst l) -> In p l -> In p (first_keys K_eq_dec l).
  Proof.
    induction l as [|[k0 v0] l IH]; intros HN Hin.
    - contradiction.
    - cbn [map] in HN. inversion HN as [|? ? Hk0 HN']; subst.
      destruct Hin as [Heq | Hin].
      + subst p. cbn. left. reflexivity.
      + cbn. right. apply filter_In. split.
        * apply IH; assumption.
        * destruct p as [k v]. cbn.
          destruct (K_eq_dec k k0) as [e|n].
          -- exfalso. apply Hk0. subst k0. apply (in_map fst _ _ Hin).
          -- reflexivity.
  Qed.

End Keys.

Arguments first_keys_in {K X K_eq_dec} _ _ _ _.

Lemma nodup_map_pair {A B : Type} (c : A) (L : list B) :
  NoDup L -> NoDup (map (fun x => (c, x)) L).
Proof.
  induction L as [|a L IH]; intro H; cbn.
  - constructor.
  - inversion H as [|? ? Ha HL]; subst. constructor.
    + intro Hin. apply in_map_iff in Hin. destruct Hin as [y [Hy Hyin]].
      cbn in Hy. inversion Hy; subst. contradiction.
    + apply IH. exact HL.
Qed.

(* ------------------------------------------------------------------ *)
(* The colimit: helper lemmas about the presentation and its parts.    *)
(* ------------------------------------------------------------------ *)

Section Colim.

  Variables V Ty En Sym Fk Att Gen Sk Obj N E : Type.
  Variable N_eq_dec   : forall x y : N,   {x = y} + {x <> y}.
  Variable E_eq_dec   : forall x y : E,   {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.

  Lemma node_gens_keys (p : N * inst_pres V Ty En Sym Fk Att Gen Sk Obj) :
    map fst (node_gens Gen_eq_dec p)
    = map (fun x => (fst p, x))
          (map fst (first_keys Gen_eq_dec (inst_gens (snd p)))).
  Proof.
    unfold node_gens. rewrite map_map, map_map. apply map_ext.
    intro q. reflexivity.
  Qed.

  Lemma node_sks_keys (p : N * inst_pres V Ty En Sym Fk Att Gen Sk Obj) :
    map fst (node_sks Sk_eq_dec p)
    = map (fun x => (fst p, x))
          (map fst (first_keys Sk_eq_dec (inst_sks (snd p)))).
  Proof.
    unfold node_sks. rewrite map_map, map_map. apply map_ext.
    intro q. reflexivity.
  Qed.

  Lemma node_gens_key_fst (p : N * inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (a : N * Gen) :
    In a (map fst (node_gens Gen_eq_dec p)) -> fst a = fst p.
  Proof.
    rewrite node_gens_keys. intro H. apply in_map_iff in H.
    destruct H as [x [Hx _]]. rewrite <- Hx. reflexivity.
  Qed.

  Lemma node_sks_key_fst (p : N * inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (a : N * Sk) :
    In a (map fst (node_sks Sk_eq_dec p)) -> fst a = fst p.
  Proof.
    rewrite node_sks_keys. intro H. apply in_map_iff in H.
    destruct H as [x [Hx _]]. rewrite <- Hx. reflexivity.
  Qed.

  Lemma node_gens_nodup (p : N * inst_pres V Ty En Sym Fk Att Gen Sk Obj) :
    NoDup (map fst (node_gens Gen_eq_dec p)).
  Proof.
    rewrite node_gens_keys. apply nodup_map_pair.
    apply first_keys_nodup.
  Qed.

  Lemma node_sks_nodup (p : N * inst_pres V Ty En Sym Fk Att Gen Sk Obj) :
    NoDup (map fst (node_sks Sk_eq_dec p)).
  Proof.
    rewrite node_sks_keys. apply nodup_map_pair.
    apply first_keys_nodup.
  Qed.

  Lemma flat_gens_nodup
      (l : list (N * inst_pres V Ty En Sym Fk Att Gen Sk Obj)) :
    NoDup (map fst l) ->
    NoDup (map fst (flat_map (node_gens Gen_eq_dec) l)).
  Proof.
    induction l as [|p l IH]; intro H.
    - cbn. constructor.
    - cbn [map] in H. inversion H as [|? ? Hp HL]; subst.
      cbn [flat_map]. rewrite map_app. apply NoDup_app.
      + apply node_gens_nodup.
      + apply IH. exact HL.
      + intros a Ha Hb. apply in_map_iff in Hb.
        destruct Hb as [y [Hy Hyin]]. apply in_flat_map in Hyin.
        destruct Hyin as [p' [Hp' Hyp']].
        pose proof (node_gens_key_fst p' (fst y) (in_map fst _ _ Hyp')) as Ek.
        pose proof (node_gens_key_fst p a Ha) as Ea.
        rewrite Hy in Ek. apply Hp. rewrite <- Ea. rewrite Ek.
        apply in_map. exact Hp'.
  Qed.

  Lemma flat_sks_nodup
      (l : list (N * inst_pres V Ty En Sym Fk Att Gen Sk Obj)) :
    NoDup (map fst l) ->
    NoDup (map fst (flat_map (node_sks Sk_eq_dec) l)).
  Proof.
    induction l as [|p l IH]; intro H.
    - cbn. constructor.
    - cbn [map] in H. inversion H as [|? ? Hp HL]; subst.
      cbn [flat_map]. rewrite map_app. apply NoDup_app.
      + apply node_sks_nodup.
      + apply IH. exact HL.
      + intros a Ha Hb. apply in_map_iff in Hb.
        destruct Hb as [y [Hy Hyin]]. apply in_flat_map in Hyin.
        destruct Hyin as [p' [Hp' Hyp']].
        pose proof (node_sks_key_fst p' (fst y) (in_map fst _ _ Hyp')) as Ek.
        pose proof (node_sks_key_fst p a Ha) as Ea.
        rewrite Hy in Ek. apply Hp. rewrite <- Ea. rewrite Ek.
        apply in_map. exact Hp'.
  Qed.

  Lemma flat_gens_in
      (l : list (N * inst_pres V Ty En Sym Fk Att Gen Sk Obj))
      (n : N) (g : Gen) (en : En) :
    In ((n, g), en) (flat_map (node_gens Gen_eq_dec) l) <->
    exists I, In (n, I) l /\ In (g, en) (first_keys Gen_eq_dec (inst_gens I)).
  Proof.
    rewrite in_flat_map. split.
    - intros [p [Hp Hin]]. unfold node_gens in Hin. apply in_map_iff in Hin.
      destruct Hin as [q [Hq Hqin]]. destruct p as [n' I]. destruct q as [g' en'].
      cbn in Hq. inversion Hq; subst. exists I. split; [try exact Hp; try reflexivity | exact Hqin].
    - intros [I [HI Hin]]. exists (n, I). split; [exact HI|].
      unfold node_gens. apply in_map_iff. exists (g, en). split; [reflexivity | exact Hin].
  Qed.

  Lemma flat_sks_in
      (l : list (N * inst_pres V Ty En Sym Fk Att Gen Sk Obj))
      (n : N) (s : Sk) (ty : Ty) :
    In ((n, s), ty) (flat_map (node_sks Sk_eq_dec) l) <->
    exists I, In (n, I) l /\ In (s, ty) (first_keys Sk_eq_dec (inst_sks I)).
  Proof.
    rewrite in_flat_map. split.
    - intros [p [Hp Hin]]. unfold node_sks in Hin. apply in_map_iff in Hin.
      destruct Hin as [q [Hq Hqin]]. destruct p as [n' I]. destruct q as [s' ty'].
      cbn in Hq. inversion Hq; subst. exists I. split; [try exact Hp; try reflexivity | exact Hqin].
    - intros [I [HI Hin]]. exists (n, I). split; [exact HI|].
      unfold node_sks. apply in_map_iff. exists (s, ty). split; [reflexivity | exact Hin].
  Qed.

  Lemma flat_eqs_in
      (l : list (N * inst_pres V Ty En Sym Fk Att Gen Sk Obj))
      (q : inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj) :
    In q (flat_map node_eqs l) <->
    exists n I q0, In (n, I) l /\ In q0 (inst_eqs I) /\ q = tag_eq n q0.
  Proof.
    rewrite in_flat_map. split.
    - intros [p [Hp Hin]]. unfold node_eqs in Hin. apply in_map_iff in Hin.
      destruct Hin as [q0 [Hq0 Hq0in]]. destruct p as [n I].
      exists n, I, q0. split; [try exact Hp; try reflexivity|]. split; [exact Hq0in | exact (eq_sym Hq0)].
    - intros [n [I [q0 [HI [Hq0 Hq]]]]]. exists (n, I). split; [exact HI|].
      unfold node_eqs. apply in_map_iff. exists q0. split; [exact (eq_sym Hq) | exact Hq0].
  Qed.

  (* The presentation, when built. *)
  Lemma colim_pres_inl (S : schema V Ty En Sym Fk Att Obj)
      (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
      (P : inst_pres V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj) :
    colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D = inl P ->
    exists ees,
      edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D (colim_edges E_eq_dec D) = inl ees /\
      inst_sch P = S /\
      inst_gens P = flat_map (node_gens Gen_eq_dec) (colim_nodes N_eq_dec D) /\
      inst_sks P = flat_map (node_sks Sk_eq_dec) (colim_nodes N_eq_dec D) /\
      inst_eqs P = flat_map node_eqs (colim_nodes N_eq_dec D) ++ ees.
  Proof.
    intro H. unfold colim_pres in H. cbn in H.
    match type of H with
    | context [edges_eqs ?a ?b ?c ?d ?e] =>
        destruct (edges_eqs a b c d e) as [ees|x] eqn:He
    end.
    all: cbn in H.
    all: try rewrite He in H.
    all: cbn in H.
    - injection H as <-. exists ees. split; [reflexivity | repeat split; reflexivity].
    - discriminate H.
  Qed.

  (* Equations of one generator-or-null part of an edge. *)
  Lemma edge_gen_eqs_mem (e : E) (a b : N)
      (h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj) :
    forall (gs : list (Gen * En))
           (r : list (inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj)),
    edge_gen_eqs Gen_eq_dec e a b h gs = inl r ->
    forall q, In q r <->
      exists g en u, In (g, en) gs /\ tf_gen_img Gen_eq_dec h g = Some u /\
        q = Build_inst_eq (t_gen (a, g)) (tag_term b u).
  Proof.
    induction gs as [|[g0 en0] gs IH]; intros r H q.
    - cbn in H. injection H as <-. split.
      + intro F. cbn in F. contradiction.
      + intros [g [en' [u [Hin _]]]]. cbn in Hin. contradiction.
    - cbn [edge_gen_eqs] in H.
      destruct (tf_gen_img Gen_eq_dec h g0) as [u|] eqn:Hi.
      + destruct (edge_gen_eqs Gen_eq_dec e a b h gs) as [r'|x'] eqn:Hr.
        * try rewrite Hi in H. cbn in H. try rewrite Hr in H. cbn in H.
          injection H as <-. cbn [In]. split.
          -- intros [Heq | Hq].
             ++ exists g0, en0, u. split; [left; reflexivity |].
                split; [exact Hi | exact (eq_sym Heq)].
             ++ destruct (proj1 (IH r' eq_refl q) Hq) as (g & en & u' & Hin & Himg & Hq').
                exists g, en, u'. split; [right; exact Hin |].
                split; [exact Himg | exact Hq'].
          -- intros (g & en & u' & [Hin | Hin] & Himg & Hq).
             ++ injection Hin as <- <-. try rewrite Hi in Himg. injection Himg as <-.
                left. exact (eq_sym Hq).
             ++ right. apply (proj2 (IH r' eq_refl q)).
                exists g, en, u'. split; [exact Hin | split; [exact Himg | exact Hq]].
        * try rewrite Hi in H. cbn in H. try rewrite Hr in H. cbn in H. discriminate H.
      + try rewrite Hi in H. cbn in H. discriminate H.
  Qed.

  Lemma edge_sk_eqs_mem (e : E) (a b : N)
      (h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj) :
    forall (ss : list (Sk * Ty))
           (r : list (inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj)),
    edge_sk_eqs Sk_eq_dec e a b h ss = inl r ->
    forall q, In q r <->
      exists s ty u, In (s, ty) ss /\ tf_sk_img Sk_eq_dec h s = Some u /\
        q = Build_inst_eq (t_sk (a, s)) (tag_term b u).
  Proof.
    induction ss as [|[s0 ty0] ss IH]; intros r H q.
    - cbn in H. injection H as <-. split.
      + intro F. cbn in F. contradiction.
      + intros [s [ty' [u [Hin _]]]]. cbn in Hin. contradiction.
    - cbn [edge_sk_eqs] in H.
      destruct (tf_sk_img Sk_eq_dec h s0) as [u|] eqn:Hi.
      + destruct (edge_sk_eqs Sk_eq_dec e a b h ss) as [r'|x'] eqn:Hr.
        * try rewrite Hi in H. cbn in H. try rewrite Hr in H. cbn in H.
          injection H as <-. cbn [In]. split.
          -- intros [Heq | Hq].
             ++ exists s0, ty0, u. split; [left; reflexivity |].
                split; [exact Hi | exact (eq_sym Heq)].
             ++ destruct (proj1 (IH r' eq_refl q) Hq) as (s & ty & u' & Hin & Himg & Hq').
                exists s, ty, u'. split; [right; exact Hin |].
                split; [exact Himg | exact Hq'].
          -- intros (s & ty & u' & [Hin | Hin] & Himg & Hq).
             ++ injection Hin as <- <-. try rewrite Hi in Himg. injection Himg as <-.
                left. exact (eq_sym Hq).
             ++ right. apply (proj2 (IH r' eq_refl q)).
                exists s, ty, u'. split; [exact Hin | split; [exact Himg | exact Hq]].
        * try rewrite Hi in H. cbn in H. try rewrite Hr in H. cbn in H. discriminate H.
      + try rewrite Hi in H. cbn in H. discriminate H.
  Qed.

  (* Totality: a successful run gives an image to every generator / null. *)
  Lemma edge_gen_eqs_total (e : E) (a b : N)
      (h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj) :
    forall (gs : list (Gen * En))
           (r : list (inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj)),
    edge_gen_eqs Gen_eq_dec e a b h gs = inl r ->
    forall g en, In (g, en) gs -> tf_gen_img Gen_eq_dec h g <> None.
  Proof.
    induction gs as [|[g0 en0] gs IH]; intros r H g en Hin.
    - cbn in Hin. contradiction.
    - cbn [edge_gen_eqs] in H.
      destruct (tf_gen_img Gen_eq_dec h g0) as [u|] eqn:Hi.
      + destruct (edge_gen_eqs Gen_eq_dec e a b h gs) as [r'|x'] eqn:Hr.
        * cbn in Hin. destruct Hin as [Heq | Hin].
          -- injection Heq as Hg _. rewrite <- Hg, Hi. congruence.
          -- exact (IH r' eq_refl g en Hin).
        * try rewrite Hi in H. cbn in H. try rewrite Hr in H. cbn in H. discriminate H.
      + try rewrite Hi in H. cbn in H. discriminate H.
  Qed.

  Lemma edge_sk_eqs_total (e : E) (a b : N)
      (h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj) :
    forall (ss : list (Sk * Ty))
           (r : list (inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj)),
    edge_sk_eqs Sk_eq_dec e a b h ss = inl r ->
    forall s ty, In (s, ty) ss -> tf_sk_img Sk_eq_dec h s <> None.
  Proof.
    induction ss as [|[s0 ty0] ss IH]; intros r H s ty Hin.
    - cbn in Hin. contradiction.
    - cbn [edge_sk_eqs] in H.
      destruct (tf_sk_img Sk_eq_dec h s0) as [u|] eqn:Hi.
      + destruct (edge_sk_eqs Sk_eq_dec e a b h ss) as [r'|x'] eqn:Hr.
        * cbn in Hin. destruct Hin as [Heq | Hin].
          -- injection Heq as Hs _. rewrite <- Hs, Hi. congruence.
          -- exact (IH r' eq_refl s ty Hin).
        * try rewrite Hi in H. cbn in H. try rewrite Hr in H. cbn in H. discriminate H.
      + try rewrite Hi in H. cbn in H. discriminate H.
  Qed.

  (* Errors: the first failing generator or null is named. *)
  Lemma edge_gen_eqs_err (e : E) (a b : N)
      (h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj) :
    forall (gs : list (Gen * En)) (x : colim_error Gen Sk E),
    edge_gen_eqs Gen_eq_dec e a b h gs = inr x ->
    exists g en, In (g, en) gs /\ tf_gen_img Gen_eq_dec h g = None /\
                 x = ce_no_image e (tfm_gen g).
  Proof.
    induction gs as [|[g0 en0] gs IH]; intros x H.
    - cbn in H. discriminate H.
    - cbn [edge_gen_eqs] in H.
      destruct (tf_gen_img Gen_eq_dec h g0) as [u|] eqn:Hi.
      + destruct (edge_gen_eqs Gen_eq_dec e a b h gs) as [r'|x'] eqn:Hr.
        * try rewrite Hi in H. cbn in H. try rewrite Hr in H. cbn in H. discriminate H.
        * try rewrite Hi in H. cbn in H. try rewrite Hr in H. cbn in H. injection H as Hx.
          destruct (IH x' eq_refl) as (g & en & Hin & Hn & Hxg).
          exists g, en. split; [right; exact Hin | split; [exact Hn |]].
          rewrite <- Hx. exact Hxg.
      + try rewrite Hi in H. cbn in H. injection H as Hx.
        exists g0, en0. split; [left; reflexivity |].
        split; [exact Hi | rewrite <- Hx; reflexivity].
  Qed.

  Lemma edge_sk_eqs_err (e : E) (a b : N)
      (h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj) :
    forall (ss : list (Sk * Ty)) (x : colim_error Gen Sk E),
    edge_sk_eqs Sk_eq_dec e a b h ss = inr x ->
    exists s ty, In (s, ty) ss /\ tf_sk_img Sk_eq_dec h s = None /\
                 x = ce_no_image e (tfm_sk s).
  Proof.
    induction ss as [|[s0 ty0] ss IH]; intros x H.
    - cbn in H. discriminate H.
    - cbn [edge_sk_eqs] in H.
      destruct (tf_sk_img Sk_eq_dec h s0) as [u|] eqn:Hi.
      + destruct (edge_sk_eqs Sk_eq_dec e a b h ss) as [r'|x'] eqn:Hr.
        * try rewrite Hi in H. cbn in H. try rewrite Hr in H. cbn in H. discriminate H.
        * try rewrite Hi in H. cbn in H. try rewrite Hr in H. cbn in H. injection H as Hx.
          destruct (IH x' eq_refl) as (s & ty & Hin & Hn & Hxs).
          exists s, ty. split; [right; exact Hin | split; [exact Hn |]].
          rewrite <- Hx. exact Hxs.
      + try rewrite Hi in H. cbn in H. injection H as Hx.
        exists s0, ty0. split; [left; reflexivity |].
        split; [exact Hi | rewrite <- Hx; reflexivity].
  Qed.

  (* Existence: a total transform gives a successful run. *)
  Lemma edge_gen_eqs_of (e : E) (a b : N)
      (h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj) :
    forall (gs : list (Gen * En)),
    (forall g en, In (g, en) gs -> tf_gen_img Gen_eq_dec h g <> None) ->
    exists r, edge_gen_eqs Gen_eq_dec e a b h gs = inl r.
  Proof.
    induction gs as [|[g0 en0] gs IH]; intro Hn.
    - exists []. reflexivity.
    - cbn [edge_gen_eqs].
      destruct (tf_gen_img Gen_eq_dec h g0) as [u|] eqn:Hi.
      + destruct (IH (fun g en Hin => Hn g en (or_intror Hin))) as [r' Hr'].
        rewrite Hr'. exists (Build_inst_eq (t_gen (a, g0)) (tag_term b u) :: r').
        reflexivity.
      + exfalso. exact (Hn g0 en0 (or_introl eq_refl) Hi).
  Qed.

  Lemma edge_sk_eqs_of (e : E) (a b : N)
      (h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj) :
    forall (ss : list (Sk * Ty)),
    (forall s ty, In (s, ty) ss -> tf_sk_img Sk_eq_dec h s <> None) ->
    exists r, edge_sk_eqs Sk_eq_dec e a b h ss = inl r.
  Proof.
    induction ss as [|[s0 ty0] ss IH]; intro Hn.
    - exists []. reflexivity.
    - cbn [edge_sk_eqs].
      destruct (tf_sk_img Sk_eq_dec h s0) as [u|] eqn:Hi.
      + destruct (IH (fun s ty Hin => Hn s ty (or_intror Hin))) as [r' Hr'].
        rewrite Hr'. exists (Build_inst_eq (t_sk (a, s0)) (tag_term b u) :: r').
        reflexivity.
      + exfalso. exact (Hn s0 ty0 (or_introl eq_refl) Hi).
  Qed.

  (* One edge. *)
  Definition edge_part (e : E) (a b : N) (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
      (q : inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj) : Prop :=
    exists h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj,
      key_lookup E_eq_dec e (dg_trans D) = Some h /\
      ((exists g en u, In (g, en) (first_keys Gen_eq_dec (inst_gens (tf_src h))) /\
          tf_gen_img Gen_eq_dec h g = Some u /\
          q = Build_inst_eq (t_gen (a, g)) (tag_term b u))
       \/
       (exists s ty u, In (s, ty) (first_keys Sk_eq_dec (inst_sks (tf_src h))) /\
          tf_sk_img Sk_eq_dec h s = Some u /\
          q = Build_inst_eq (t_sk (a, s)) (tag_term b u))).

  Lemma edge_eqs_mem (e : E) (a b : N) (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
      (r : list (inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj))
      (q : inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj) :
    edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D (e, (a, b)) = inl r ->
    (In q r <-> edge_part e a b D q).
  Proof.
    intro H. unfold edge_part. unfold edge_eqs in H. cbn in H.
    destruct (key_lookup E_eq_dec e (dg_trans D)) as [h|] eqn:Hk.
    - try rewrite Hk in H. cbn in H.
      destruct (edge_gen_eqs Gen_eq_dec e a b h (first_keys Gen_eq_dec (inst_gens (tf_src h))))
        as [r1|x1] eqn:Hg; try rewrite Hg in H; cbn in H.
      + destruct (edge_sk_eqs Sk_eq_dec e a b h (first_keys Sk_eq_dec (inst_sks (tf_src h))))
          as [r2|x2] eqn:Hs; try rewrite Hs in H; cbn in H.
        * injection H as <-. rewrite in_app_iff. split.
          -- intros [H1 | H2].
             ++ exists h. split; [reflexivity | left].
                destruct (proj1 (edge_gen_eqs_mem e a b h _ r1 Hg q) H1)
                  as (g & en & u & Hin & Himg & Hq).
                exists g, en, u. split; [exact Hin | split; [exact Himg | exact Hq]].
             ++ exists h. split; [reflexivity | right].
                destruct (proj1 (edge_sk_eqs_mem e a b h _ r2 Hs q) H2)
                  as (s & ty & u & Hin & Himg & Hq).
                exists s, ty, u. split; [exact Hin | split; [exact Himg | exact Hq]].
          -- intros (h' & Hk' & [(g & en & u & Hin & Himg & Hq) | (s & ty & u & Hin & Himg & Hq)]).
             ++ injection Hk' as Hh. subst h'. left.
                apply (proj2 (edge_gen_eqs_mem e a b h _ r1 Hg q)).
                exists g, en, u. split; [exact Hin | split; [exact Himg | exact Hq]].
             ++ injection Hk' as Hh. subst h'. right.
                apply (proj2 (edge_sk_eqs_mem e a b h _ r2 Hs q)).
                exists s, ty, u. split; [exact Hin | split; [exact Himg | exact Hq]].
        * discriminate H.
      + discriminate H.
    - discriminate H.
  Qed.

  Lemma edge_eqs_total (e : E) (a b : N) (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
      (r : list (inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj)) :
    edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D (e, (a, b)) = inl r ->
    exists h, key_lookup E_eq_dec e (dg_trans D) = Some h /\
      (forall g en, In (g, en) (first_keys Gen_eq_dec (inst_gens (tf_src h))) ->
         tf_gen_img Gen_eq_dec h g <> None) /\
      (forall s ty, In (s, ty) (first_keys Sk_eq_dec (inst_sks (tf_src h))) ->
         tf_sk_img Sk_eq_dec h s <> None).
  Proof.
    intro H. unfold edge_eqs in H. cbn in H.
    destruct (key_lookup E_eq_dec e (dg_trans D)) as [h|] eqn:Hk.
    - try rewrite Hk in H. cbn in H.
      destruct (edge_gen_eqs Gen_eq_dec e a b h (first_keys Gen_eq_dec (inst_gens (tf_src h))))
        as [r1|x1] eqn:Hg; try rewrite Hg in H; cbn in H.
      + destruct (edge_sk_eqs Sk_eq_dec e a b h (first_keys Sk_eq_dec (inst_sks (tf_src h))))
          as [r2|x2] eqn:Hs; try rewrite Hs in H; cbn in H.
        * exists h. split; [try exact Hk; try reflexivity | split].
          -- intros g en Hin. exact (edge_gen_eqs_total e a b h _ r1 Hg g en Hin).
          -- intros s ty Hin. exact (edge_sk_eqs_total e a b h _ r2 Hs s ty Hin).
        * discriminate H.
      + discriminate H.
    - discriminate H.
  Qed.

  Lemma edge_eqs_err (e : E) (a b : N) (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
      (x : colim_error Gen Sk E) :
    edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D (e, (a, b)) = inr x ->
    (key_lookup E_eq_dec e (dg_trans D) = None /\ x = ce_no_transform e) \/
    (exists h, key_lookup E_eq_dec e (dg_trans D) = Some h /\
      ((exists g en, In (g, en) (first_keys Gen_eq_dec (inst_gens (tf_src h))) /\
          tf_gen_img Gen_eq_dec h g = None /\ x = ce_no_image e (tfm_gen g))
       \/
       (exists s ty, In (s, ty) (first_keys Sk_eq_dec (inst_sks (tf_src h))) /\
          tf_sk_img Sk_eq_dec h s = None /\ x = ce_no_image e (tfm_sk s)))).
  Proof.
    intro H. unfold edge_eqs in H. cbn in H.
    destruct (key_lookup E_eq_dec e (dg_trans D)) as [h|] eqn:Hk.
    - try rewrite Hk in H. cbn in H.
      destruct (edge_gen_eqs Gen_eq_dec e a b h (first_keys Gen_eq_dec (inst_gens (tf_src h))))
        as [r1|x1] eqn:Hg; try rewrite Hg in H; cbn in H.
      + destruct (edge_sk_eqs Sk_eq_dec e a b h (first_keys Sk_eq_dec (inst_sks (tf_src h))))
          as [r2|x2] eqn:Hs; try rewrite Hs in H; cbn in H.
        * discriminate H.
        * injection H as Hx. right. exists h. split; [try exact Hk; try reflexivity |]. right.
          destruct (edge_sk_eqs_err e a b h _ x2 Hs) as (s & ty & Hin & Hn & Hxs).
          exists s, ty. split; [exact Hin | split; [exact Hn |]].
          rewrite <- Hx. exact Hxs.
      + injection H as Hx. right. exists h. split; [try exact Hk; try reflexivity |]. left.
        destruct (edge_gen_eqs_err e a b h _ x1 Hg) as (g & en & Hin & Hn & Hxg).
        exists g, en. split; [exact Hin | split; [exact Hn |]].
        rewrite <- Hx. exact Hxg.
    - injection H as Hx. left. split; [try exact Hk; try reflexivity | rewrite <- Hx; reflexivity].
  Qed.

  Lemma edge_eqs_of (e : E) (a b : N) (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
      (h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj) :
    key_lookup E_eq_dec e (dg_trans D) = Some h ->
    (forall g en, In (g, en) (first_keys Gen_eq_dec (inst_gens (tf_src h))) ->
       tf_gen_img Gen_eq_dec h g <> None) ->
    (forall s ty, In (s, ty) (first_keys Sk_eq_dec (inst_sks (tf_src h))) ->
       tf_sk_img Sk_eq_dec h s <> None) ->
    exists r, edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D (e, (a, b)) = inl r.
  Proof.
    intros Hk Hg Hs.
    destruct (edge_gen_eqs_of e a b h _ Hg) as [r1 Hr1].
    destruct (edge_sk_eqs_of e a b h _ Hs) as [r2 Hr2].
    exists (r1 ++ r2).
    unfold edge_eqs. cbn. rewrite Hk. cbn. rewrite Hr1. cbn. rewrite Hr2. cbn.
    reflexivity.
  Qed.

  (* All edges. *)
  Lemma edges_eqs_mem (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E) :
    forall (es : list (E * (N * N))) (ees : list (inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj)),
    edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D es = inl ees ->
    forall q, In q ees <-> exists e a b, In (e, (a, b)) es /\ edge_part e a b D q.
  Proof.
    induction es as [|[e [a b]] es IH]; intros ees H q.
    - cbn in H. injection H as <-. split.
      + intro F. cbn in F. contradiction.
      + intros [e [a [b [Hin _]]]]. cbn in Hin. contradiction.
    - cbn [edges_eqs] in H.
      revert H. destruct (edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D (e, (a, b))) as [r|x]
        eqn:He; intro H; cbn in H.
      + revert H. destruct (edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D es) as [r'|x']
          eqn:Hr; intro H; cbn in H.
        * injection H as <-. rewrite in_app_iff. split.
          -- intros [Hq | Hq].
             ++ exists e, a, b. split; [left; reflexivity |].
                exact (proj1 (edge_eqs_mem e a b D r q He) Hq).
             ++ destruct (proj1 (IH r' eq_refl q) Hq) as (e0 & a0 & b0 & Hin & Hp).
                exists e0, a0, b0. split; [right; exact Hin | try exact Hp; try reflexivity].
          -- intros (e0 & a0 & b0 & [Hin | Hin] & Hp).
             ++ inversion Hin; subst. left. exact (proj2 (edge_eqs_mem _ _ _ D r q He) Hp).
             ++ right. apply (proj2 (IH r' eq_refl q)).
                exists e0, a0, b0. split; [exact Hin | try exact Hp; try reflexivity].
        * discriminate H.
      + discriminate H.
  Qed.

  Lemma edges_inl_each (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E) :
    forall (es : list (E * (N * N))) (ees : list (inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj)),
    edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D es = inl ees ->
    forall ed, In ed es -> exists r, edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D ed = inl r.
  Proof.
    induction es as [|ed0 es IH]; intros ees H ed Hin.
    - cbn in Hin. contradiction.
    - cbn [edges_eqs] in H.
      revert H. destruct (edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D ed0) as [r|x] eqn:He;
        intro H; cbn in H.
      + revert H. destruct (edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D es) as [r'|x']
          eqn:Hr; intro H; cbn in H.
        * destruct Hin as [Heq | Hin].
          -- subst ed. exists r. exact He.
          -- exact (IH r' eq_refl ed Hin).
        * discriminate H.
      + discriminate H.
  Qed.

  Lemma edges_inl_of (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E) :
    forall (es : list (E * (N * N))),
    (forall ed, In ed es -> exists r, edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D ed = inl r) ->
    exists ees, edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D es = inl ees.
  Proof.
    induction es as [|ed es IH]; intro Hall.
    - exists []. reflexivity.
    - destruct (Hall ed (or_introl eq_refl)) as [r Hr].
      destruct (IH (fun ed' Hin => Hall ed' (or_intror Hin))) as [r' Hr'].
      cbn [edges_eqs]. rewrite Hr. rewrite Hr'. exists (r ++ r'). reflexivity.
  Qed.

  Lemma edges_err_sound (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E) :
    forall (es : list (E * (N * N))) (x : colim_error Gen Sk E),
    edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D es = inr x ->
    exists ed, In ed es /\ edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D ed = inr x.
  Proof.
    induction es as [|ed0 es IH]; intros x H.
    - cbn in H. discriminate H.
    - cbn [edges_eqs] in H.
      revert H. destruct (edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D ed0) as [r|x0] eqn:He;
        intro H; cbn in H.
      + revert H. destruct (edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D es) as [r'|x']
          eqn:Hr; intro H; cbn in H.
        * discriminate H.
        * injection H as Hx. destruct (IH x' eq_refl) as (ed & Hin & Hed).
          exists ed. split; [right; exact Hin |]. rewrite <- Hx. exact Hed.
      + injection H as Hx. exists ed0. split; [left; reflexivity |].
        rewrite <- Hx. exact He.
  Qed.

End Colim.

(* Section variables become implicit for the lemmas used outside the section. *)
Arguments colim_pres_inl {V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D P} _.
Arguments edges_eqs_mem {V Ty En Sym Fk Att Gen Sk Obj N E E_eq_dec Gen_eq_dec Sk_eq_dec} _ _ _ _ _.
Arguments edge_eqs_total {V Ty En Sym Fk Att Gen Sk Obj N E E_eq_dec Gen_eq_dec Sk_eq_dec} _ _ _ _ _ _.
Arguments edges_inl_each {V Ty En Sym Fk Att Gen Sk Obj N E E_eq_dec Gen_eq_dec Sk_eq_dec} _ _ _ _ _ _.
Arguments edge_eqs_of {V Ty En Sym Fk Att Gen Sk Obj N E E_eq_dec Gen_eq_dec Sk_eq_dec} _ _ _ _ _ _ _ _.
Arguments edges_inl_of {V Ty En Sym Fk Att Gen Sk Obj N E E_eq_dec Gen_eq_dec Sk_eq_dec} _ _ _.
Arguments edge_eqs_err {V Ty En Sym Fk Att Gen Sk Obj N E E_eq_dec Gen_eq_dec Sk_eq_dec} _ _ _ _ _ _.
Arguments edges_err_sound {V Ty En Sym Fk Att Gen Sk Obj N E E_eq_dec Gen_eq_dec Sk_eq_dec} _ _ _ _.

(* ------------------------------------------------------------------ *)
(* The guard: helpers.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma guard_md {V Ty En Sym Fk Att Gen Sk Obj : Type}
    {En_eq_dec Fk_eq_dec Gen_eq_dec} {o} {d} {fuel}
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) {fk} :
  saturate_inst_guarded En_eq_dec Fk_eq_dec Gen_eq_dec o d fuel P = gr_may_diverge fk ->
  diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec o (inst_sch P) (inst_collage P)
    = run_ok (dv_may_diverge fk).
Proof.
  intro H. unfold saturate_inst_guarded, saturate_guarded in H.
  destruct (diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec o (inst_sch P) (inst_collage P))
    as [[|fk'] | w] eqn:Hg.
  - cbn in H. discriminate H.
  - cbn in H. injection H as <-. reflexivity.
  - cbn in H. discriminate H.
Qed.

Lemma guard_md_conv {V Ty En Sym Fk Att Gen Sk Obj : Type}
    {En_eq_dec Fk_eq_dec Gen_eq_dec} {o} {d} {fuel}
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) {fk} :
  diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec o (inst_sch P) (inst_collage P)
    = run_ok (dv_may_diverge fk) ->
  saturate_inst_guarded En_eq_dec Fk_eq_dec Gen_eq_dec o d fuel P = gr_may_diverge fk.
Proof.
  intro Hg. unfold saturate_inst_guarded, saturate_guarded. rewrite Hg. reflexivity.
Qed.

Lemma guard_nowarn {V Ty En Sym Fk Att Gen Sk Obj : Type}
    {En_eq_dec Fk_eq_dec Gen_eq_dec} {o} (sc : schema V Ty En Sym Fk Att Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj) {fk} :
  dv_warn o = false ->
  diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec o sc C = run_ok (dv_may_diverge fk) ->
  False.
Proof.
  intros Hw Hg. unfold diverge_guard in Hg.
  destruct (sat_en_collage sc C) as [zzz|w] eqn:Hz.
  - cbn in Hg. injection Hg as Hc. unfold check_termination in Hc. rewrite Hw in Hc.
    cbn in Hc. discriminate Hc.
  - cbn in Hg. discriminate Hg.
Qed.

Lemma guard_sat_run {V Ty En Sym Fk Att Gen Sk Obj : Type}
    {En_eq_dec Fk_eq_dec Gen_eq_dec} {o} {d} {fuel}
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) {T} :
  saturate_inst_guarded En_eq_dec Fk_eq_dec Gen_eq_dec o d fuel P = gr_run (run_ok T) ->
  saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (inst_sch P) (inst_collage P) = run_ok T.
Proof.
  intro H. unfold saturate_inst_guarded, saturate_guarded in H.
  destruct (diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec o (inst_sch P) (inst_collage P))
    as [[|fk] | w] eqn:Hg.
  - cbn in H. injection H as H'. exact H'.
  - cbn in H. discriminate H.
  - cbn in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* One <name>_proof per proposition of the spec.                        *)
(* ------------------------------------------------------------------ *)

Lemma colimit_ok_iff_proof : colimit_ok_iff.
Proof.
  unfold colimit_ok_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D o.
  unfold colimit.
  split.
  - intro H.
    destruct (colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D) as [P|x0] eqn:Hp;
      cbn in H.
    + destr_sat H; cbn in H.
      * discriminate H.
      * destr_talg H; cbn in H.
        -- injection H as <-. exact (conj eq_refl (conj Hs Ht)).
        -- discriminate H.
      * discriminate H.
    + discriminate H.
  - intro H. destruct H as [Hp [Hs Ht]].
    rewrite Hp. cbn. rewrite Hs. cbn. rewrite Ht. cbn.
    destruct o. reflexivity.
Qed.

Lemma colimit_error_iff_proof : colimit_error_iff.
Proof.
  unfold colimit_error_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D x.
  unfold colimit.
  destruct (colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D) as [P|x0] eqn:Hp.
  - cbn.
    repeat (destr_sat_goal || destr_talg_goal).
    all: cbn; split; intro H; discriminate H.
  - cbn. split; intro H.
    + inversion H; subst. reflexivity.
    + inversion H; subst. reflexivity.
Qed.

Lemma colimit_diverge_iff_proof : colimit_diverge_iff.
Proof.
  unfold colimit_diverge_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D fk.
  unfold colimit. split.
  - intro H.
    destruct (colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D) as [P|x0] eqn:Hp;
      cbn in H.
    + destr_sat H; cbn in H.
      * injection H as <-. exists P. split; [try exact Hp; try reflexivity | exact (guard_md P Hs)].
      * destr_talg H; cbn in H.
        all: discriminate H.
      * discriminate H.
    + discriminate H.
  - intro H. destruct H as (P & Hp & Hg).
    rewrite Hp. cbn. rewrite (guard_md_conv P Hg). cbn. try reflexivity.
Qed.

Lemma colimit_stop_iff_proof : colimit_stop_iff.
Proof.
  unfold colimit_stop_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D w.
  unfold colimit. split.
  - intro H.
    destruct (colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D) as [P|x0] eqn:Hp;
      cbn in H.
    + destr_sat H; cbn in H.
      * discriminate H.
      * destr_talg H; cbn in H.
        all: discriminate H.
      * injection H as <-. exists P. split; [try exact Hp; try reflexivity | exact Hs].
    + discriminate H.
  - intro H. destruct H as (P & Hp & Hs).
    rewrite Hp. cbn. rewrite Hs. cbn. try reflexivity.
Qed.

Lemma colimit_talg_iff_proof : colimit_talg_iff.
Proof.
  unfold colimit_talg_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D w.
  unfold colimit. split.
  - intro H.
    destruct (colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D) as [P|x0] eqn:Hp;
      cbn in H.
    + destr_sat H; cbn in H.
      * discriminate H.
      * destr_talg H; cbn in H.
        -- discriminate H.
        -- injection H as <-. exists P, T. split; [try exact Hp; try reflexivity | split; [exact Hs | exact Ht]].
      * discriminate H.
    + discriminate H.
  - intro H. destruct H as (P & T & Hp & Hs & Ht).
    rewrite Hp. cbn. rewrite Hs. cbn. rewrite Ht. try reflexivity.
Qed.

Lemma colimit_no_warn_proof : colimit_no_warn.
Proof.
  unfold colimit_no_warn.
  intros V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D fk Hw.
  unfold colimit. intro H.
  destruct (colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D) as [P|x0] eqn:Hp;
    cbn in H.
  - destr_sat H; cbn in H.
    + exact (guard_nowarn (inst_sch P) (inst_collage P) Hw (guard_md P Hs)).
    + destr_talg H; cbn in H.
        all: discriminate H.
    + discriminate H.
  - discriminate H.
Qed.

Lemma colim_pres_sch_proof : colim_pres_sch.
Proof.
  unfold colim_pres_sch.
  intros V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D P H.
  destruct (colim_pres_inl H) as (ees & _ & Hsch & _).
  exact Hsch.
Qed.

Lemma colim_pres_gens_iff_proof : colim_pres_gens_iff.
Proof.
  unfold colim_pres_gens_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D P n g en H.
  destruct (colim_pres_inl H) as (ees & _ & _ & Hg & _ & _).
  rewrite Hg. unfold colim_nodes. apply flat_gens_in.
Qed.

Lemma colim_pres_sks_iff_proof : colim_pres_sks_iff.
Proof.
  unfold colim_pres_sks_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D P n s ty H.
  destruct (colim_pres_inl H) as (ees & _ & _ & _ & Hs & _).
  rewrite Hs. unfold colim_nodes. apply flat_sks_in.
Qed.

Lemma colim_pres_eqs_iff_proof : colim_pres_eqs_iff.
Proof.
  unfold colim_pres_eqs_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D P q H.
  destruct (colim_pres_inl H) as (ees & He & _ & _ & _ & Heqs).
  rewrite Heqs. rewrite in_app_iff. split.
  - intros [Hn | Hr].
    + left. apply flat_eqs_in in Hn.
      destruct Hn as (n & I & q0 & HI & Hq0 & Hq).
      exists n, I, q0. split; [exact HI | split; [exact Hq0 | exact Hq]].
    + right. destruct (proj1 (edges_eqs_mem D _ ees He q) Hr) as (e & a & b & Hin & Hp).
      unfold edge_part in Hp.
      destruct Hp as (h & Hk & [(g & en & u & Hg & Himg & Hq) | (s & ty & u & Hs & Himg & Hq)]).
      * left. exists e, a, b, h, g, en, u.
        split; [exact Hin | split; [exact Hk | split; [exact Hg | split; [exact Himg | exact Hq]]]].
      * right. exists e, a, b, h, s, ty, u.
        split; [exact Hin | split; [exact Hk | split; [exact Hs | split; [exact Himg | exact Hq]]]].
  - intros [(n & I & q0 & HI & Hq0 & Hq) | [(e & a & b & h & g & en & u & Hin & Hk & Hg & Himg & Hq)
                                          | (e & a & b & h & s & ty & u & Hin & Hk & Hs & Himg & Hq)]].
    + left. apply flat_eqs_in. exists n, I, q0. split; [exact HI | split; [exact Hq0 | exact Hq]].
    + right. apply (proj2 (edges_eqs_mem D _ ees He q)).
      exists e, a, b. split; [exact Hin |].
      unfold edge_part. exists h. split; [exact Hk | left].
      exists g, en, u. split; [exact Hg | split; [exact Himg | exact Hq]].
    + right. apply (proj2 (edges_eqs_mem D _ ees He q)).
      exists e, a, b. split; [exact Hin |].
      unfold edge_part. exists h. split; [exact Hk | right].
      exists s, ty, u. split; [exact Hs | split; [exact Himg | exact Hq]].
Qed.

Lemma colim_pres_built_iff_proof : colim_pres_built_iff.
Proof.
  unfold colim_pres_built_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D.
  split.
  - intros [P HP] e a b Hin.
    destruct (colim_pres_inl HP) as (ees & He & _).
    destruct (edges_inl_each D _ ees He (e, (a, b)) Hin) as [r Hr].
    destruct (edge_eqs_total e a b D r Hr) as (h & Hk & Hg & Hs).
    exists h. split; [exact Hk | split; [exact Hg | exact Hs]].
  - intro Hall.
    assert (Hes : forall ed, In ed (colim_edges E_eq_dec D) ->
                    exists r, edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D ed = inl r).
    { intros [e [a b]] Hin.
      destruct (Hall e a b Hin) as (h & Hk & Hg & Hs).
      destruct (edge_eqs_of e a b D h Hk Hg Hs) as [r Hr]. exists r. exact Hr. }
    destruct (edges_inl_of D _ Hes) as [ees Hee].
    unfold colim_pres. rewrite Hee. cbn. eexists. reflexivity.
Qed.

Lemma colim_pres_error_sound_proof : colim_pres_error_sound.
Proof.
  unfold colim_pres_error_sound.
  intros V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D x H.
  unfold colim_pres in H. cbn in H.
  destruct (edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D (colim_edges E_eq_dec D))
    as [ees|x'] eqn:He; cbn in H.
  - discriminate H.
  - injection H as Hx. rewrite <- Hx.
    destruct (edges_err_sound D _ x' He) as ([e [a b]] & Hin & Hed).
    destruct (edge_eqs_err e a b D x' Hed) as [(Hk & Hxe) | (h & Hk & [(g & en & Hg & Hn & Hxg) | (s & ty & Hs & Hn & Hxs)])].
    + rewrite Hxe. cbn. exists (a, b). split; [exact Hin | exact Hk].
    + rewrite Hxg. cbn. exists (a, b), h. split; [exact Hin | split; [exact Hk |]].
      exists en. split; [exact Hg | exact Hn].
    + rewrite Hxs. cbn. exists (a, b), h. split; [exact Hin | split; [exact Hk |]].
      exists ty. split; [exact Hs | exact Hn].
Qed.

Lemma colimit_gen_rows_proof : colimit_gen_rows.
Proof.
  unfold colimit_gen_rows.
  intros V Ty En Sym Fk Att Gen Sk Obj N E N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D
    o n I g en Hc HnI HgI.
  unfold colimit in Hc.
  destruct (colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D) as [P|x0] eqn:Hp;
    cbn in Hc.
  - destr_sat Hc; cbn in Hc.
    + discriminate Hc.
    + destr_talg Hc; cbn in Hc.
      2: discriminate Hc.
      injection Hc as Hmk. subst o.
        destruct (colim_pres_inl Hp) as (ees & _ & _ & Hgp & _ & _).
        assert (HN : NoDup (map fst (inst_gens P))).
        { rewrite Hgp. apply flat_gens_nodup. apply first_keys_nodup. }
        assert (Hmem : In ((n, g), en) (inst_gens P)).
        { rewrite Hgp. apply flat_gens_in. exists I. split; [exact HnI | exact HgI]. }
        assert (Hfirst : In ((n, g), en)
                  (first_keys (colim_pair_eq_dec N_eq_dec Gen_eq_dec) (col_gens (inst_collage P)))).
        { exact (first_keys_in (inst_gens P) _ HN Hmem). }
        destruct (saturate_gens_have_rows_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    (guard_sat_run P Hs) Hfirst) as (x & tg & Hx1 & Hx2).
        exists x, tg. exact (conj Hx1 Hx2).
    + discriminate Hc.
  - discriminate Hc.
Qed.
