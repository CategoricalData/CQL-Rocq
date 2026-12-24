(* Step fk_targets_inl of piece eval-simp-raw-iso (interface:
   Proofs/eval_simp_raw_iso_steps.v). Every foreign-key value of the raw
   run is a row all of whose cells are row numbers (esr_row_inl).
   Idea: (k, y) in the fks of row r gives the equation
   t_fk k (t_gen r) = t_gen y in e1 (eval_row_eqs; eval_keep keeps it,
   since its sides differ); esr_closed on P1 makes y a generator of P1,
   i.e. a row of evo_ens o1; the rows of evo_ens are rows of ev_block,
   whose cells are all inl (ev_extend adds only inl cells). *)
From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.eval_simp_raw_iso Proofs.eval_simp_raw_iso_steps.
From CqlCoq Require Spec.base_term Spec.base_instance Spec.base_talg
  Spec.eval_inst Spec.eval_trans Spec.rel_query.
Set Warnings "-register-all".

Section Helpers.

Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
Variable V_eq_dec    : forall x y : V,   {x = y} + {x <> y}.
Variable En1_eq_dec  : forall x y : En1, {x = y} + {x <> y}.
Variable En2_eq_dec  : forall x y : En2, {x = y} + {x <> y}.

(* Monad inversion. *)
Lemma bind_ok_inv {A B : Type}
    (r : Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
    (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (b : B) :
  Spec.eval_inst.ev_bind r f = Spec.eval_inst.ev_ok b ->
  exists a, r = Spec.eval_inst.ev_ok a /\ f a = Spec.eval_inst.ev_ok b.
Proof.
  destruct r as [a|w]; cbn [Spec.eval_inst.ev_bind].
  - intros H. exists a. split; [reflexivity | exact H].
  - intros H. discriminate H.
Qed.

Lemma map_ok_in {A B : Type}
    (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) (bs : list B) :
  Spec.eval_inst.ev_map f l = Spec.eval_inst.ev_ok bs ->
  forall b, In b bs -> exists a, In a l /\ f a = Spec.eval_inst.ev_ok b.
Proof.
  induction l as [|a l IH] in bs |- *; cbn [Spec.eval_inst.ev_map].
  - intros H b Hb. injection H as <-. contradiction.
  - intros H b Hb.
    destruct (f a) as [b0|w] eqn:Hfa; [|discriminate H].
    destruct (Spec.eval_inst.ev_map f l) as [bs'|w'] eqn:Hl; [|discriminate H].
    injection H as <-.
    destruct Hb as [->|Hb].
    + exists a. split; [left; reflexivity | exact Hfa].
    + destruct (IH bs' eq_refl b Hb) as [a' [Ha' Hfa']].
      exists a'. split; [right; exact Ha' | exact Hfa'].
Qed.

Lemma map_len {A B : Type}
    (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) (bs : list B) :
  Spec.eval_inst.ev_map f l = Spec.eval_inst.ev_ok bs -> length bs = length l.
Proof.
  induction l as [|a l IH] in bs |- *; cbn [Spec.eval_inst.ev_map].
  - intros H. injection H as <-. reflexivity.
  - intros H.
    destruct (f a) as [b0|w] eqn:Hfa; [|discriminate H].
    destruct (Spec.eval_inst.ev_map f l) as [bs'|w'] eqn:Hl; [|discriminate H].
    injection H as <-. cbn [length]. f_equal. exact (IH bs' eq_refl).
Qed.

(* The partner of a pair of combine. *)
Lemma combine_partner {X Y Z : Type} (xs : list X) (ys : list Y) (zs : list Z)
    (x : X) (y : Y) :
  length zs = length xs -> In (x, y) (combine xs ys) ->
  exists z, In ((x, y), (x, z)) (combine (combine xs ys) (combine xs zs)).
Proof.
  induction xs as [|a xs IH] in ys, zs |- *; intros Hlen Hin.
  - cbn in Hin. contradiction.
  - destruct ys as [|b ys]; cbn [combine] in Hin; [contradiction|].
    destruct zs as [|c zs]; cbn [length] in Hlen; [discriminate Hlen|].
    injection Hlen as Hlen.
    cbn [combine].
    destruct Hin as [Heq|Hin].
    + injection Heq as <- <-. exists c. left. reflexivity.
    + destruct (IH ys zs Hlen Hin) as [z Hz].
      exists z. right. exact Hz.
Qed.

(* eval_sum_map: each element of the input gives an element of the output. *)
Lemma sum_map_in {A B : Type}
    (f : A -> B + Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj)
    (l : list A) (xs : list B) (a : A) :
  Spec.eval_trans.eval_sum_map f l = inl xs -> In a l ->
  exists x, f a = inl x /\ In x xs.
Proof.
  induction l as [|a' l IH] in xs |- *; cbn [Spec.eval_trans.eval_sum_map].
  - intros _ H. contradiction.
  - intros H Hin.
    destruct (f a') as [b0|w] eqn:Hfa; [|discriminate H].
    destruct (Spec.eval_trans.eval_sum_map f l) as [bs'|w'] eqn:Hl; [|discriminate H].
    injection H as <-.
    destruct Hin as [->|Hin].
    + exists b0. split; [exact Hfa | left; reflexivity].
    + destruct (IH bs' eq_refl Hin) as [x [Hx Hxin]].
      exists x. split; [exact Hx | right; exact Hxin].
Qed.

(* The rows made by the loop are all inl. *)
Lemma extend_inl (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (b : Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj)
    (done : list V) (v : V) (en : En1)
    (tuples ts : list (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)) :
  Spec.eval_inst.ev_extend V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec T q b done v en tuples = Spec.eval_inst.ev_ok ts ->
  (forall t, In t tuples -> esr_row_inl t) ->
  forall t, In t ts -> esr_row_inl t.
Proof.
  intros H Htup t Ht.
  unfold Spec.eval_inst.ev_extend in H.
  destruct (bind_ok_inv _ _ _ H) as [ls [Hls Hcat]].
  cbn in Hcat.
  injection Hcat as Hcat. subst ts.
  apply in_concat in Ht. destruct Ht as [l [Hl Ht]].
  destruct (map_ok_in _ _ _ Hls l Hl) as [tuple [Htu Hf]].
  assert (Htuple : esr_row_inl tuple) by (apply Htup; exact Htu).
  cbn beta in Hf.
  destruct (bind_ok_inv _ _ _ Hf) as [ls2 [Hls2 Hl2]].
  cbn in Hl2. injection Hl2 as Hl2. subst l.
  apply in_concat in Ht. destruct Ht as [ls2' [Hls2' Ht]].
  destruct (map_ok_in _ _ _ Hls2 ls2' Hls2') as [x [Hx Hg]].
  cbn beta in Hg.
  destruct (bind_ok_inv _ _ _ Hg) as [keep [Hkeep Hk]].
  destruct keep; cbn in Hk; injection Hk as Hk.
  - subst ls2'. cbn in Ht. destruct Ht as [<-|[]].
    intros v' c Hin. cbn [Spec.eval_inst.er_cells] in Hin.
    destruct Hin as [Heq|Hin].
    + injection Heq as <- <-. exists x. reflexivity.
    + exact (Htuple v' c Hin).
  - subst ls2'. cbn in Ht. contradiction.
Qed.

Lemma loop_inl
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (b : Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj)
    (plan : list (V * (En1 + Ty))) :
  forall (done : list V)
    (tuples rs : list (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)),
  Spec.eval_inst.ev_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec T q b plan done tuples = Spec.eval_inst.ev_ok rs ->
  (forall t, In t tuples -> esr_row_inl t) ->
  forall t, In t rs -> esr_row_inl t.
Proof.
  induction plan as [|[v [en|ty]] plan IH]; intros done tuples rs H Htup t Ht.
  - cbn [Spec.eval_inst.ev_loop] in H. injection H as <-. exact (Htup t Ht).
  - cbn [Spec.eval_inst.ev_loop] in H.
    destruct (bind_ok_inv _ _ _ H) as [ts [Hext Hrest]].
    eapply IH; [exact Hrest | | exact Ht].
    eapply extend_inl; [exact Hext | exact Htup].
  - cbn [Spec.eval_inst.ev_loop] in H. discriminate H.
Qed.

Lemma block_inl (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (e : En2) (b : Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj)
    (vs : list V) (rs : list (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)) :
  Spec.eval_inst.ev_block V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec T q e b = Spec.eval_inst.ev_ok (vs, rs) ->
  forall t, In t rs -> esr_row_inl t.
Proof.
  intros H t Ht.
  unfold Spec.eval_inst.ev_block in H.
  unfold Spec.eval_inst.ev_first_type_var in H.
  destruct (Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b)) as [|[x ty] l] eqn:Hsk.
  - cbn beta in H.
    destruct (bind_ok_inv _ _ _ H) as [rs' [Hloop Hrs]].
    cbn in Hrs. inversion Hrs. subst.
    eapply loop_inl; [exact Hloop | | exact Ht].
    intros t' Ht' v' c Hin. cbn in Ht'. destruct Ht' as [<-|[]].
    cbn in Hin. contradiction.
  - cbn in H. discriminate H.
Qed.

Lemma ens_inl (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (ens : list (En2 * (list V * list (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)))) :
  Spec.eval_inst.ev_ens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec En2_eq_dec Q T q = Spec.eval_inst.ev_ok ens ->
  forall p, In p ens -> forall t, In t (snd (snd p)) -> esr_row_inl t.
Proof.
  intros H p Hp t Ht.
  unfold Spec.eval_inst.ev_ens in H.
  destruct (map_ok_in _ _ _ H p Hp) as [e' [He' Hf]].
  cbn beta in Hf.
  destruct (bind_ok_inv _ _ _ Hf) as [b0 [Hb0 Hf2]].
  cbn beta in Hf2.
  destruct (bind_ok_inv _ _ _ Hf2) as [pr [Hpr Hf3]].
  destruct pr as [vs rs].
  cbn in Hf3. injection Hf3 as <-.
  cbn [snd] in Ht.
  exact (block_inl _ _ _ _ _ _ Hpr t Ht).
Qed.

End Helpers.

Arguments sum_map_in {_ _ _ _ _ _ A B f l xs a} _ _.

#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* Generic: a two-stage match that ends in inl. *)
Lemma split_inl {X Z E : Type} (S : X + E) (K : X -> Z + E) (e : Z) :
  (match S with inr b => inr b | inl g => K g end) = inl e ->
  exists g, S = inl g /\ K g = inl e.
Proof.
  destruct S as [g|b]; intros H.
  - exists g. split; [reflexivity | exact H].
  - discriminate H.
Qed.

(* A decision on equal elements, read as a boolean. *)
Lemma if_dec_true {X : Type} (x y : X) (d : {x = y} + {x <> y}) :
  (if d then true else false) = true -> x = y.
Proof.
  destruct d as [e|n]; intros H; [exact e | discriminate H].
Qed.

Lemma step_fk_targets_inl_proof : step_fk_targets_inl.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Q T A q reduction R o1 o2 e1 e2 e1' e2' .
  cbv zeta.
  intros H_raw H_eqs1 H_closed r kys k y Hr Hky.
  unfold Spec.eval_inst.eval_inst in H_raw.
  apply bind_ok_inv in H_raw as [ens [Hens H1]].
  cbv beta zeta in H1.
  apply bind_ok_inv in H1 as [fks [Hfks H2]].
  cbv beta zeta in H2.
  apply bind_ok_inv in H2 as [atts [Hatts H3]].
  cbv beta zeta in H3.
  injection H3 as H3.
  subst o1.
  apply map_len in Hfks as Lfks.
  apply map_len in Hatts as Latts.
  cbn [Spec.eval_inst.evo_fks Spec.eval_inst.evo_atts Spec.eval_inst.evo_ens] in Hr.
  destruct (combine_partner _ _ _ r kys Latts Hr) as [z Hz].
  unfold Spec.eval_trans.eval_inst_eqs in H_eqs1.
  cbn [Spec.eval_inst.evo_fks Spec.eval_inst.evo_atts Spec.eval_inst.evo_ens] in H_eqs1.
  apply split_inl in H_eqs1 as [g2 [E2 Hrest]].
  apply split_inl in Hrest as [g3 [E3 Heq]].
  injection Heq as Heq.
  subst e1.
  destruct (sum_map_in (a := ((r, kys), (r, z))) E2 Hz) as [x [Hx Hxg2]].
  cbn beta in Hx.
  unfold Spec.eval_trans.eval_row_eqs in Hx.
  cbn [fst snd] in Hx.
  apply split_inl in Hx as [ag [_ Hx]].
  injection Hx as Hx.
  (* the equation t_fk k (t_gen r) = t_gen y is kept by eval_keep *)
  assert (HI : In (Spec.base_instance.Build_inst_eq
                     (Spec.base_term.t_fk k (Spec.base_term.t_gen r))
                     (Spec.base_term.t_gen y))
                  (List.concat g2 ++ List.concat g3)).
  { apply in_or_app. left. apply in_concat. exists x. split; [exact Hxg2 |].
    rewrite <- Hx. apply in_or_app. left. apply in_concat.
    refine (ex_intro _ _ (conj (in_map _ _ _ Hky) ?[Hi])).
    cbn [fst snd Spec.eval_trans.eval_keep Spec.base_term.term_eqb].
    left. reflexivity. }
  unfold esr_closed in H_closed.
  rewrite forallb_forall in H_closed.
  specialize (H_closed _ HI).
  apply andb_prop in H_closed as [_ Hy].
  cbn [Spec.base_instance.ieq_rhs esr_names_ok] in Hy.
  unfold esr_has_gen in Hy.
  apply existsb_exists in Hy as [p [Hp Hdec]].
  apply if_dec_true in Hdec.
  unfold Spec.eval_trans.eval_inst_pres in Hp.
  cbn [Spec.base_instance.inst_gens] in Hp.
  unfold Spec.eval_trans.eval_inst_gens in Hp.
  apply in_concat in Hp as [l [Hl Hp]].
  apply in_map_iff in Hl as [p0 [<- Hp0]].
  apply in_map_iff in Hp as [r'' [<- Hin]].
  cbn [fst] in Hdec.
  assert (Hyin : In y (snd (snd p0))) by (rewrite Hdec; exact Hin).
  eapply ens_inl; [exact Hens | exact Hp0 | exact Hyin].
Qed.
