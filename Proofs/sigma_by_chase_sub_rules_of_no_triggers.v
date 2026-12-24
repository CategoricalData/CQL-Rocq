(* Sub-step sbc2_rules_of_no_triggers of Spec.sigma_by_chase.sigma_by_chase_iso
: no trigger at a stage
   means every rule of the chase holds in it.
   Route.
   A. Chase side, any types: a one-variable rule
        Build_ed [(x, s_en en)] [] [] c false
      whose frozen equations give no redundancy candidate is asked as its
      own query (ch_ed_query); with no trigger, every row n of en has a
      back row, so every frozen equation passes the WHERE check at n:
      the question function answers "equal" on the two sides with x put
      to the representative of n.
   B. The rules of sbc_rules are such rules (fk and att rules).
   C. The decider is right on well-sorted questions, so the sides at the
      representative are provable; a term w of entity inl s is provably
      its row's representative; congruence moves the equation to w. *)

From Stdlib Require Import List Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_query Spec.rel_chase
  Spec.eval_query_redundancy Spec.eval_inst
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_translate Spec.sigma_pointwise Proofs.base_term.
Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* A. General lists and eval runs.                                     *)
(* ------------------------------------------------------------------ *)

Lemma rnt_ev_map_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B) :
  forall l bs, ev_map f l = ev_ok bs -> Forall2 (fun a b => f a = ev_ok b) l bs.
Proof.
  induction l as [|a l IH]; intros bs H; cbn [ev_map] in H.
  - injection H as <-. constructor.
  - destruct (f a) as [b|w] eqn:Ef; [|discriminate].
    destruct (ev_map f l) as [bs'|w] eqn:El; [|discriminate].
    injection H as <-. constructor; [exact Ef|]. apply IH. reflexivity.
Qed.

Lemma rnt_f2_in_l {A B : Type} (R : A -> B -> Prop) :
  forall l bs a, Forall2 R l bs -> In a l -> exists b, In b bs /\ R a b.
Proof.
  intros l bs a H. induction H as [|a0 b0 l bs Hr Hf IH]; intros Hin; [destruct Hin|].
  destruct Hin as [<-|Hin].
  - exists b0. split; [left; reflexivity|exact Hr].
  - destruct (IH Hin) as (b & Hb & Hab). exists b. split; [right; exact Hb|exact Hab].
Qed.

Lemma rnt_f2_in_r {A B : Type} (R : A -> B -> Prop) :
  forall l bs b, Forall2 R l bs -> In b bs -> exists a, In a l /\ R a b.
Proof.
  intros l bs b H. induction H as [|a0 b0 l bs Hr Hf IH]; intros Hin; [destruct Hin|].
  destruct Hin as [<-|Hin].
  - exists a0. split; [left; reflexivity|exact Hr].
  - destruct (IH Hin) as (a & Ha & Hab). exists a. split; [right; exact Ha|exact Hab].
Qed.

Lemma rnt_dedup_by_sub {A : Type} (eqb : A -> A -> bool) :
  forall l a, In a (dedup_by eqb l) -> In a l.
Proof.
  induction l as [|b l IH]; intros a H; cbn [dedup_by] in H; [destruct H|].
  destruct H as [<-|H]; [left; reflexivity|].
  apply filter_In in H. right. apply IH. exact (proj1 H).
Qed.

Lemma rnt_dedup_by_in {A : Type} (eqb : A -> A -> bool)
    (Hs : forall a b, eqb a b = true -> a = b) :
  forall l a, In a l -> In a (dedup_by eqb l).
Proof.
  induction l as [|b l IH]; intros a H; [destruct H|].
  cbn [dedup_by]. destruct H as [<-|H]; [left; reflexivity|].
  destruct (eqb b a) eqn:Eb.
  - left. exact (Hs _ _ Eb).
  - right. apply filter_In. split; [exact (IH a H)|]. rewrite Eb. reflexivity.
Qed.

Lemma rnt_pair_eqb_sound {V Ty Sym Fk Att Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}) a b :
  eq_pair_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec a b
    = true -> a = b.
Proof.
  unfold eq_pair_eqb. intros H. apply andb_prop in H as [H1 H2].
  apply Proofs.base_term.term_eqb_correct_proof in H1, H2.
  destruct a, b; cbn in *; congruence.
Qed.

(* ------------------------------------------------------------------ *)
(* A. One-variable rules on the chase side.                            *)
(* ------------------------------------------------------------------ *)

Section OneVar.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).

  Local Abbreviation stm := (sch_term V Ty Sym Fk Att Obj).
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation row := (eval_row V Ty ch_en Sym Fk Att Gen Sk Obj).
  Local Abbreviation tables := (sat_tables V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation sub x u t :=
    (Spec.base_translate.term_subst1 V_eq_dec x u
       (Spec.base_translate.sch_term_lift (Gen := Gen) (Sk := Sk) t)).
  Local Abbreviation TR1 T r d t :=
    (ev_trans1 V Ty Sym En Fk Att ch_en ch_fk Empty_set Gen Sk Obj V_eq_dec
       T r d t).

  Lemma rnt_trans1 (x : V) (en : En) (T : tables) (r : row) n (u : tm) :
    assoc_lookup V_eq_dec x (er_cells r) = Some (inl n) ->
    sat_repr T n = Some u ->
    forall (t : stm) o,
      TR1 T r [x] (ch_freeze_term V_eq_dec [(x, s_en en)] t) = ev_ok o ->
      o = Some (sub x u t).
  Proof.
    intros Hc Hu.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Empty_set
              Empty_set Obj _ _ _ _ _ _ _ _).
    - intros y o H. unfold ch_freeze_term in H. cbn [term_fold assoc_lookup] in H.
      destruct (V_eq_dec y x) as [->|Hne].
      + cbn [ev_trans1] in H. unfold ev_mem in H. cbn [existsb] in H.
        destruct (V_eq_dec x x) as [_|Hn]; [|contradiction].
        cbn [orb] in H. unfold ev_cell_row, ev_cell, ev_repr in H.
        rewrite Hc in H. cbn [ev_of_option ev_bind] in H. rewrite Hu in H.
        cbn [ev_of_option ev_bind] in H. injection H as <-.
        cbn. destruct (V_eq_dec x x) as [_|Hn]; [reflexivity|contradiction].
      + cbn [ev_trans1] in H. discriminate.
    - intros f args IH o H. unfold ch_freeze_term in H.
      cbn [term_fold ev_trans1] in H.
      match type of H with
      | ev_bind (?g (map ?F args)) _ = _ =>
          assert (G : forall o', g (map F args) = ev_ok o' ->
                    o' = Some (map (fun t => sub x u t) args))
      end.
      { clear H. induction IH as [|a l Ha Hl IHl]; intros o' Hg.
        - cbn in Hg. injection Hg as <-. reflexivity.
        - cbn [map] in Hg |- *. cbv beta fix in Hg.
          destruct (TR1 T r [x] _) as [o1|w] eqn:E1 in Hg; [|discriminate].
          change (TR1 T r [x] (ch_freeze_term V_eq_dec [(x, s_en en)] a) = ev_ok o1)
            in E1.
          apply Ha in E1. subst o1. cbn [ev_bind] in Hg.
          match type of Hg with ev_bind ?X _ = _ => destruct X as [o2|w] eqn:E2 end;
            [|discriminate].
          specialize (IHl o2 eq_refl). subst o2. cbn in Hg. injection Hg as <-. reflexivity. }
      match type of H with ev_bind ?X _ = _ => destruct X as [o1|w] eqn:E1 end;
        [|discriminate].
      specialize (G o1 eq_refl). subst o1. cbn in H. injection H as <-.
      cbn [Spec.base_translate.term_subst1 Spec.base_translate.sch_term_lift].
      rewrite map_map. reflexivity.
    - intros a t IH o H. unfold ch_freeze_term in H. cbn [term_fold ev_trans1] in H.
      match type of H with ev_bind ?X _ = _ => destruct X as [o1|w] eqn:E1 end;
        [|discriminate].
      apply IH in E1. subst o1. cbn in H. injection H as <-. reflexivity.
    - intros a t IH o H. unfold ch_freeze_term in H. cbn [term_fold ev_trans1] in H.
      match type of H with ev_bind ?X _ = _ => destruct X as [o1|w] eqn:E1 end;
        [|discriminate].
      apply IH in E1. subst o1. cbn in H. injection H as <-. reflexivity.
    - intros [].
    - intros [].
    - intros oo ty o H. cbn in H. injection H as <-. reflexivity.
  Qed.

  Local Abbreviation WH T q r d eqs :=
    (ev_where V Ty Sym En Fk Att ch_en ch_fk Empty_set Gen Sk Obj V_eq_dec
       T q r d eqs).

  Lemma rnt_key_some {X : Type} (l : list (nat * X)) n v :
    In (n, v) l -> exists v', key_lookup Nat.eq_dec n l = Some v'.
  Proof.
    induction l as [|[k w] l IH]; intros H; [destruct H|].
    cbn [key_lookup]. destruct (Nat.eq_dec n k) as [->|Hne]; [eauto|].
    destruct H as [H|H]; [injection H as -> ->; contradiction|exact (IH H)].
  Qed.

  Lemma rnt_sat_en_row (T : tables) en n :
    In n (sat_en En_eq_dec T en) -> exists r, In (n, (en, r)) (sat_rows T).
  Proof.
    unfold sat_en, rows_of. rewrite map_map. intros H.
    apply in_map_iff in H as ([k [e r]] & Hk & Hin). cbn in Hk. subst k.
    apply filter_In in Hin as [Hin He]. cbn in He.
    destruct (En_eq_dec e en) as [->|]; [|discriminate]. eauto.
  Qed.

  Lemma rnt_sat_en_repr (T : tables) en n :
    In n (sat_en En_eq_dec T en) -> exists u, sat_repr T n = Some u.
  Proof.
    intros H. destruct (rnt_sat_en_row T en n H) as (r & Hr).
    destruct (rnt_key_some _ _ _ Hr) as ([e u] & Hk).
    exists u. unfold sat_repr. rewrite Hk. reflexivity.
  Qed.

  Lemma rnt_where (x : V) (en : En) (T : tables) q (r : row) n u :
    assoc_lookup V_eq_dec x (er_cells r) = Some (inl n) ->
    sat_repr T n = Some u ->
    forall eqs,
      WH T q r [x] (ch_freeze_eqs V_eq_dec [(x, s_en en)] eqs) = ev_ok true ->
      forall l rr, In (l, rr) eqs -> q [] (sub x u l) (sub x u rr) = d_equal.
  Proof.
    intros Hc Hu. induction eqs as [|[l0 r0] eqs IH]; intros H l rr Hin;
      [destruct Hin|].
    unfold ch_freeze_eqs in H. cbn [map ev_where ieq_lhs ieq_rhs fst snd] in H.
    match type of H with ev_bind ?X _ = _ => destruct X as [o1|w] eqn:E1 end;
      [|discriminate].
    apply (rnt_trans1 x en T r n u Hc Hu) in E1. subst o1.
    cbn [ev_bind] in H.
    match type of H with ev_bind ?X _ = _ => destruct X as [o2|w] eqn:E2 end;
      [|discriminate].
    apply (rnt_trans1 x en T r n u Hc Hu) in E2. subst o2.
    cbn [ev_bind] in H.
    destruct (q [] (sub x u l0) (sub x u r0)) as [| |why] eqn:Eq;
      [|discriminate|discriminate].
    destruct Hin as [Heq|Hin].
    - injection Heq as <- <-. exact Eq.
    - exact (IH H l rr Hin).
  Qed.

  Local Abbreviation EXT T q b d v en tu :=
    (ev_extend V Ty Sym En Fk Att ch_en ch_fk Empty_set Gen Sk Obj V_eq_dec
       En_eq_dec T q b d v en tu).

  Lemma rnt_extend_out (T : tables) q b d v en (tuples rs : list row) :
    EXT T q b d v en tuples = ev_ok rs ->
    forall a, In a rs -> exists tu n, In tu tuples /\
      In n (sat_en En_eq_dec T en) /\
      a = mk_eval_row (er_en tu) ((v, inl n) :: er_cells tu) /\
      WH T q a d (qb_where b) = ev_ok true.
  Proof.
    unfold ev_extend. intros H a Ha.
    match type of H with ev_bind ?X _ = _ => destruct X as [ls0|w] eqn:E0 end;
      [|discriminate].
    cbn [ev_bind] in H. injection H as <-.
    apply rnt_ev_map_ok in E0.
    apply in_concat in Ha as (l1 & Hl1 & Ha).
    destruct (rnt_f2_in_r _ _ _ _ E0 Hl1) as (tu & Htu & Hf).
    match type of Hf with ev_bind ?X _ = _ => destruct X as [ls1|w] eqn:E1 end;
      [|discriminate].
    cbn [ev_bind] in Hf. injection Hf as <-.
    apply rnt_ev_map_ok in E1.
    apply in_concat in Ha as (l2 & Hl2 & Ha).
    destruct (rnt_f2_in_r _ _ _ _ E1 Hl2) as (n & Hn & Hg).
    match type of Hg with ev_bind ?X _ = _ => destruct X as [keep|w] eqn:E2 end;
      [|discriminate].
    cbn [ev_bind] in Hg. injection Hg as <-.
    destruct keep; [|destruct Ha].
    destruct Ha as [<-|[]].
    exists tu, n. split; [exact Htu|split; [exact Hn|split; [reflexivity|exact E2]]].
  Qed.

  Lemma rnt_extend_in (T : tables) q b d v en E (rs : list row) :
    qb_where b = [] ->
    EXT T q b d v en [mk_eval_row E []] = ev_ok rs ->
    forall n, In n (sat_en En_eq_dec T en) ->
      In (mk_eval_row E [(v, inl n)]) rs.
  Proof.
    unfold ev_extend. intros Hw H n Hn.
    match type of H with ev_bind ?X _ = _ => destruct X as [ls0|w] eqn:E0 end;
      [|discriminate].
    cbn [ev_bind] in H. injection H as <-.
    apply rnt_ev_map_ok in E0.
    destruct (rnt_f2_in_l _ _ _ _ E0 (or_introl eq_refl)) as (l1 & Hl1 & Hf).
    apply in_concat. exists l1. split; [exact Hl1|].
    match type of Hf with ev_bind ?X _ = _ => destruct X as [ls1|w] eqn:E1 end;
      [|discriminate].
    cbn [ev_bind] in Hf. injection Hf as <-.
    apply rnt_ev_map_ok in E1.
    destruct (rnt_f2_in_l _ _ _ _ E1 Hn) as (l2 & Hl2 & Hg).
    apply in_concat. exists l2. split; [exact Hl2|].
    rewrite Hw in Hg. cbn in Hg. injection Hg as <-. left. reflexivity.
  Qed.

  Lemma rnt_first_cand_none
      (cand : q_eq V Ty Sym Fk Att Obj -> option (V * q_term V Ty Sym Fk Att Obj))
      (eqs : list (q_eq V Ty Sym Fk Att Obj)) :
    (forall e, In e eqs -> cand e = None) -> qr_first_cand cand eqs = None.
  Proof.
    induction eqs as [|e eqs IH]; intros H; [reflexivity|].
    cbn [qr_first_cand]. rewrite (H e (or_introl eq_refl)).
    apply IH. intros e' He'. apply H. right. exact He'.
  Qed.

  Local Abbreviation EQB :=
    (eq_pair_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec).
  Local Abbreviation FRZ x en c :=
    (ch_freeze_eqs V_eq_dec [(x, s_en en)] (dedup_by EQB c)).
  Local Abbreviation Q0 S x en c :=
    (Build_query S (ch_ed_schema S)
      [(chq_front, Build_q_block [(x, inl en)] []);
       (chq_back, Build_q_block [(x, inl en)] (FRZ x en c))]
      [] [(chq_unit, Build_q_fk [(x, t_gen x)] [])]).

  Lemma rnt_query (S : schema V Ty En Sym Fk Att Obj) x en (c : list (stm * stm)) :
    ch_ed_query V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec S
      (Build_ed [(x, s_en en)] [] [] c false) = Q0 S x en c.
  Proof. reflexivity. Qed.

  Lemma rnt_get_q (S : schema V Ty En Sym Fk Att Obj) x en (c : list (stm * stm))
      rfuel :
    qr_first_cand (qr_gen_cand V_eq_dec) (FRZ x en c) = None ->
    qr_first_cand (qr_sk_cand V_eq_dec) (FRZ x en c) = None ->
    ch_get_q V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
      None rfuel S (Build_ed [(x, s_en en)] [] [] c false) = inl (Q0 S x en c).
  Proof.
    intros Hg Hs. unfold ch_get_q. rewrite rnt_query.
    unfold q_make_query, q_redundancy_option, q_remove_redundant_vars.
    destruct rfuel; cbn [qr_loop_gen qr_loop_sk qr_find q_ens qr_first_cand
      Spec.base_term_type.mem_dec qb_where];
      cbn -[qr_first_cand qr_gen_cand qr_sk_cand ch_freeze_eqs dedup_by];
      rewrite ?Hg, ?Hs; reflexivity.
  Qed.

  Local Abbreviation EVI Q T A q :=
    (eval_inst V Ty Sym En Fk Att ch_en ch_fk Empty_set Gen Sk Obj V_eq_dec
       En_eq_dec Fk_eq_dec Att_eq_dec ch_en_eq_dec ch_fk_eq_dec
       Spec.rel_sigma_eds.empty_set_eq_dec Gen_eq_dec Sk_eq_dec Q T A q).

  Lemma rnt_eval_rows (S : schema V Ty En Sym Fk Att Obj) x en c (T : tables) A q o :
    EVI (Q0 S x en c) T A q = ev_ok o ->
    exists fr bk,
      assoc_lookup ch_en_eq_dec chq_front (evo_ens o) = Some ([x], fr) /\
      assoc_lookup ch_en_eq_dec chq_back (evo_ens o) = Some ([x], bk) /\
      EXT T q (Build_q_block [(x, inl en)] []) [x] x en
        [mk_eval_row chq_front []] = ev_ok fr /\
      EXT T q (Build_q_block [(x, inl en)] (FRZ x en c)) [x] x en
        [mk_eval_row chq_back []] = ev_ok bk.
  Proof.
    unfold eval_inst. intros H.
    match type of H with ev_bind ?X _ = _ => destruct X as [ens|w] eqn:E end;
      [|discriminate].
    cbn [ev_bind] in H.
    match type of H with ev_bind ?X _ = _ => destruct X as [fks|w] eqn:E1 end;
      [|discriminate].
    cbn [ev_bind] in H.
    match type of H with ev_bind ?X _ = _ => destruct X as [ats|w] eqn:E2 end;
      [|discriminate].
    cbn [ev_bind] in H. injection H as <-. cbn [evo_ens].
    clear E1 E2.
    unfold ev_ens in E. cbn -[ev_extend] in E.
    destruct (EXT T q (Build_q_block [(x, inl en)] []) [x] x en
        [mk_eval_row chq_front []]) as [fr|w] eqn:Ef; [|discriminate].
    destruct (EXT T q (Build_q_block [(x, inl en)] (FRZ x en c)) [x] x en
        [mk_eval_row chq_back []]) as [bk|w] eqn:Eb; [|discriminate].
    injection E as <-. exists fr, bk. cbn.
    split; [reflexivity|split; [reflexivity|split; reflexivity]].
  Qed.

  Local Abbreviation UNMET i Q T A q fr bk :=
    (ch_unmet V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q fr bk).
  Local Abbreviation MET i Q T A q e bk :=
    (ch_met V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q e bk).
  Local Abbreviation EFK Q T A k r :=
    (eval_fk V Ty Sym En Fk Att ch_en ch_fk Empty_set Gen Sk Obj V_eq_dec
       Fk_eq_dec Att_eq_dec ch_en_eq_dec ch_fk_eq_dec Sk_eq_dec Q T A k r).

  Lemma rnt_unmet_nil i Q (T : tables) A q (fr : list row) bk :
    UNMET i Q T A q fr bk = inl [] ->
    forall e, In e fr -> MET i Q T A q e bk = inl true.
  Proof.
    induction fr as [|e0 fr IH]; intros H e He; [destruct He|].
    cbn [ch_unmet] in H.
    destruct (MET i Q T A q e0 bk) as [[|]|w] eqn:Em; [| |discriminate].
    - destruct He as [<-|He]; [exact Em|exact (IH H e He)].
    - destruct (UNMET i Q T A q fr bk) as [r|w]; discriminate.
  Qed.

  Lemma rnt_met_true i Q (T : tables) A q (e : row) bk :
    MET i Q T A q e bk = inl true ->
    exists a aa, In a bk /\ EFK Q T A chq_unit a = ev_ok aa /\
      ch_row_eq V_eq_dec q aa e = inl true.
  Proof.
    induction bk as [|a bk IH]; intros H; [discriminate|].
    cbn [ch_met] in H.
    destruct (EFK Q T A chq_unit a) as [aa|w] eqn:Ef; [|discriminate].
    destruct (ch_row_eq V_eq_dec q aa e) as [[|]|f] eqn:Er; [| |discriminate].
    - exists a, aa. split; [left; reflexivity|split; [exact Ef|exact Er]].
    - destruct (IH H) as (a' & aa' & Ha & H1 & H2).
      exists a', aa'. split; [right; exact Ha|split; [exact H1|exact H2]].
  Qed.

  Lemma rnt_eval_fk (S : schema V Ty En Sym Fk Att Obj) x en c (T : tables) A n :
    EFK (Q0 S x en c) T A chq_unit (mk_eval_row chq_back [(x, inl n)])
      = ev_ok (mk_eval_row chq_front [(x, inl n)]).
  Proof.
    cbn. destruct (V_eq_dec x x) as [_|Hn]; [|contradiction].
    cbn. unfold ev_cell. cbn.
    destruct (V_eq_dec x x) as [_|Hn]; [reflexivity|contradiction].
  Qed.

  Lemma rnt_row_eq (q : question_fn V Ty En Sym Fk Att Gen Sk Obj) (x : V) n m :
    ch_row_eq V_eq_dec q (mk_eval_row chq_front [(x, inl n)] : row)
      (mk_eval_row chq_front [(x, inl m)]) = inl true -> n = m.
  Proof.
    cbn. destruct (V_eq_dec x x) as [_|Hn]; [|contradiction].
    destruct (Nat.eqb n m) eqn:E; [|discriminate].
    intros _. apply Nat.eqb_eq. exact E.
  Qed.

  (* No trigger for a one-variable rule: at every row n of en, the
     decider says each conclusion holds at n's representative. *)
  Lemma rnt_ed_holds rfuel (S : schema V Ty En Sym Fk Att Obj)
      (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) i x en c :
    qr_first_cand (qr_gen_cand V_eq_dec) (FRZ x en c) = None ->
    qr_first_cand (qr_sk_cand V_eq_dec) (FRZ x en c) = None ->
    ch_ed_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec None rfuel S I i
      (Build_ed [(x, s_en en)] [] [] c false) = inl [] ->
    forall n, In n (sat_en En_eq_dec (chi_tables I) en) ->
    exists u, sat_repr (chi_tables I) n = Some u /\
      forall l r, In (l, r) c -> chi_q I [] (sub x u l) (sub x u r) = d_equal.
  Proof.
    intros Hg Hs H n Hn.
    destruct (rnt_sat_en_repr _ _ _ Hn) as (u & Hu). exists u.
    split; [exact Hu|]. intros l r Hlr.
    unfold ch_ed_triggers in H.
    assert (Hne : ch_front_is_empty V_eq_dec En_eq_dec (chi_tables I)
                    (Build_ed [(x, s_en en)] [] [] c false) = false).
    { unfold ch_front_is_empty, ch_front_ctx, dedup_keys.
      cbn [dedup_by filter existsb snd ed_as]. unfold sat_size.
      destruct (sat_en En_eq_dec (chi_tables I) en); [destruct Hn|reflexivity]. }
    rewrite Hne, (rnt_get_q S x en c rfuel Hg Hs) in H.
    destruct (EVI (Q0 S x en c) (chi_tables I) (chi_talg I) (chi_q I))
      as [o|w] eqn:Ev; [|discriminate].
    destruct (rnt_eval_rows _ _ _ _ _ _ _ _ Ev) as (fr & bk & Hf & Hb & Ef & Eb).
    rewrite Hf, Hb in H.
    destruct (UNMET i (Q0 S x en c) (chi_tables I) (chi_talg I) (chi_q I) fr bk)
      as [es|w] eqn:Eu; [|discriminate].
    injection H as Hes. destruct es; [|discriminate].
    pose proof (rnt_extend_in _ _ _ _ _ _ _ _ (eq_refl : qb_where (Build_q_block [(x, inl en)] []) = []) Ef n Hn) as Hfr.
    pose proof (rnt_unmet_nil _ _ _ _ _ _ _ Eu _ Hfr) as Hm.
    destruct (rnt_met_true _ _ _ _ _ _ _ Hm) as (a & aa & Ha & Hfk & Hreq).
    destruct (rnt_extend_out _ _ _ _ _ _ _ _ Eb a Ha)
      as (tu & n' & Htu & Hn' & Ea & Hw).
    destruct Htu as [<-|[]]. cbn [er_en er_cells] in Ea. subst a.
    rewrite rnt_eval_fk in Hfk. injection Hfk as <-.
    apply rnt_row_eq in Hreq. subst n'.
    cbn [qb_where] in Hw.
    eapply rnt_where; [|exact Hu|exact Hw|].
    - cbn. destruct (V_eq_dec x x) as [_|Hx]; [reflexivity|contradiction].
    - apply rnt_dedup_by_in; [apply rnt_pair_eqb_sound|exact Hlr].
  Qed.
End OneVar.

(* ------------------------------------------------------------------ *)
(* D. Sorts and provability under substituting one variable.           *)
(* ------------------------------------------------------------------ *)

Section Cong.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation KS syms c t :=
    (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
       Sk_eq_dec Obj_eq_dec En_eq_dec syms c t).
  Local Abbreviation S1 x w t := (Spec.base_translate.term_subst1 V_eq_dec x w t).

  Lemma rnt_sort_subst syms x (w : tm) sg :
    KS syms [] w = Some sg ->
    forall t : tm, KS syms [] (S1 x w t) = KS syms [(x, sg)] t.
  Proof.
    intros Hw.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
              _ _ _ _ _ _ _ _).
    - intros y. cbn [Spec.base_translate.term_subst1].
      destruct (V_eq_dec x y) as [->|Hne].
      + rewrite Hw. cbn. destruct (V_eq_dec y y) as [_|Hn]; [reflexivity|contradiction].
      + cbn. destruct (V_eq_dec y x) as [->|_]; [contradiction|reflexivity].
    - intros f args IH. cbn [Spec.base_translate.term_subst1 Spec.base_decide_cong.kb_sort].
      destruct (Spec.base_decide_cong.sym_lookup _ _) as [[ss r]|]; [|reflexivity].
      match goal with
      | |- (if ?F1 _ ss then _ else _) = (if ?F2 _ ss then _ else _) =>
          assert (Hf : forall ss', F1 (map (Spec.base_translate.term_subst1 V_eq_dec x w) args) ss' = F2 args ss')
      end.
      { induction IH as [|a l Ha Hl IHl]; intros [|s' ss']; try reflexivity.
        cbn [map]. cbv beta fix. rewrite Ha.
        destruct (KS syms [(x, sg)] a); [|reflexivity].
        rewrite IHl. reflexivity. }
      rewrite Hf. reflexivity.
    - intros a u IH. cbn [Spec.base_translate.term_subst1 Spec.base_decide_cong.kb_sort]. rewrite IH.
      reflexivity.
    - intros k u IH. cbn [Spec.base_translate.term_subst1 Spec.base_decide_cong.kb_sort]. rewrite IH.
      reflexivity.
    - intros g. reflexivity.
    - intros s0. reflexivity.
    - intros o ty. reflexivity.
  Qed.

  Lemma rnt_sym_args syms c f (args : list tm) tau :
    KS syms c (t_sym f args) = Some tau ->
    Forall (fun a => exists s, KS syms c a = Some s) args.
  Proof.
    cbn [Spec.base_decide_cong.kb_sort].
    destruct (Spec.base_decide_cong.sym_lookup _ _) as [[ss r]|]; [|discriminate].
    match goal with
    | |- (if ?F _ ss then _ else _) = _ -> _ =>
        assert (Hf : forall l ss', F l ss' = true ->
                  Forall (fun a => exists s, KS syms c a = Some s) l)
    end.
    { induction l as [|a l IHl]; intros [|s' ss'] H; try discriminate;
        [constructor|].
      cbv beta fix in H. fold (Spec.base_decide_cong.kb_sort (V:=V) V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec) in H.
      destruct (KS syms c a) as [sa|] eqn:Ea; [|discriminate].
      apply andb_prop in H as [_ H]. constructor; [exists sa; exact Ea|].
      exact (IHl ss' H). }
    destruct (_ args ss) eqn:E; [|discriminate]. intros _. exact (Hf _ _ E).
  Qed.

  Local Abbreviation SO th c t :=
    (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
       Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c t).
  Local Abbreviation PV th c t u :=
    (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
       Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th c t u).

  Lemma rnt_subst_cong (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj) x
      (w w' : tm) sg :
    SO th [] w = Some sg -> SO th [] w' = Some sg -> PV th [] w w' ->
    forall (t : tm) tau, SO th [(x, sg)] t = Some tau ->
      PV th [] (S1 x w t) (S1 x w' t).
  Proof.
    unfold Spec.base_decide_sound.sort_of. intros Hw Hw' Hp.
    assert (Hd : Spec.base_decide_sound.ctx_declared th []) by (intros ? ? []).
    pose proof (rnt_sort_subst (Spec.base_decide_free.kb_syms th) x w sg Hw) as E1.
    pose proof (rnt_sort_subst (Spec.base_decide_free.kb_syms th) x w' sg Hw') as E2.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
              _ _ _ _ _ _ _ _).
    - intros y tau H. cbn in H. destruct (V_eq_dec y x) as [->|Hne];
        [|discriminate].
      cbn [Spec.base_translate.term_subst1].
      destruct (V_eq_dec x x) as [_|Hn]; [exact Hp|contradiction].
    - intros f args IH tau H.
      pose proof (rnt_sym_args _ _ _ _ _ H) as Ha.
      eapply Spec.base_decide_sound.pv_sym; [exact Hd| | |].
      + clear H. induction IH as [|a l Hia Hl IHl]; [constructor|].
        inversion Ha as [|? ? [sa Hsa] Hal]; subst.
        constructor; [exact (Hia sa Hsa)|exact (IHl Hal)].
      + unfold Spec.base_decide_sound.sort_of.
        exact (eq_trans (E1 (t_sym f args)) H).
      + unfold Spec.base_decide_sound.sort_of.
        exact (eq_trans (E2 (t_sym f args)) H).
    - intros a u IH tau H.
      assert (Hu : exists su, KS (Spec.base_decide_free.kb_syms th) [(x, sg)] u = Some su).
      { cbn [Spec.base_decide_cong.kb_sort] in H.
        destruct (Spec.base_decide_cong.sym_lookup _ _) as [[[|s0 [|]] r]|];
          try discriminate.
        destruct (KS (Spec.base_decide_free.kb_syms th) [(x, sg)] u); [eauto|discriminate]. }
      destruct Hu as [su Hu].
      eapply Spec.base_decide_sound.pv_att.
      + exact (IH su Hu).
      + unfold Spec.base_decide_sound.sort_of.
        exact (eq_trans (E1 (t_att a u)) H).
      + unfold Spec.base_decide_sound.sort_of.
        exact (eq_trans (E2 (t_att a u)) H).
    - intros k u IH tau H.
      assert (Hu : exists su, KS (Spec.base_decide_free.kb_syms th) [(x, sg)] u = Some su).
      { cbn [Spec.base_decide_cong.kb_sort] in H.
        destruct (Spec.base_decide_cong.sym_lookup _ _) as [[[|s0 [|]] r]|];
          try discriminate.
        destruct (KS (Spec.base_decide_free.kb_syms th) [(x, sg)] u); [eauto|discriminate]. }
      destruct Hu as [su Hu].
      eapply Spec.base_decide_sound.pv_fk.
      + exact (IH su Hu).
      + unfold Spec.base_decide_sound.sort_of.
        exact (eq_trans (E1 (t_fk k u)) H).
      + unfold Spec.base_decide_sound.sort_of.
        exact (eq_trans (E2 (t_fk k u)) H).
    - intros g tau H. eapply Spec.base_decide_sound.pv_refl; [exact Hd|].
      unfold Spec.base_decide_sound.sort_of.
      exact (eq_trans (E1 (t_gen g)) H).
    - intros g tau H. eapply Spec.base_decide_sound.pv_refl; [exact Hd|].
      unfold Spec.base_decide_sound.sort_of.
      exact (eq_trans (E1 (t_sk g)) H).
    - intros o ty tau H. eapply Spec.base_decide_sound.pv_refl; [exact Hd|].
      unfold Spec.base_decide_sound.sort_of.
      exact (eq_trans (E1 (t_obj o ty)) H).
  Qed.

  Lemma rnt_triggers_from rr rfuel (S : schema V Ty En Sym Fk Att Obj)
      (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) (l : list (ed V Ty En Sym Fk Att Obj)) :
    forall i,
    ch_triggers_from V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel S I i l = inl [] ->
    forall e, In e l -> exists j,
      ch_ed_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel S I j e = inl [].
  Proof.
    induction l as [|a l IH]; intros i H e He; [destruct He|].
    cbn [ch_triggers_from] in H.
    destruct (ch_ed_triggers _ _ _ _ _ _ _ _ _ rr rfuel S I i a) as [ts|w] eqn:E1;
      [|discriminate].
    destruct (ch_triggers_from _ _ _ _ _ _ _ _ _ rr rfuel S I (Datatypes.S i) l)
      as [ts'|w] eqn:E2; [|discriminate].
    injection H as H. apply app_eq_nil in H. destruct H as [-> ->].
    destruct He as [<-|He]; [exists i; exact E1|].
    exact (IH _ E2 e He).
  Qed.
End Cong.

(* ------------------------------------------------------------------ *)
(* B. Frozen one-variable rules with a headed left side give no        *)
(*    redundancy candidate.                                            *)
(* ------------------------------------------------------------------ *)

Section Cand.
  Context {V Ty En Sym Fk Att Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y}).

  Local Abbreviation stm := (sch_term V Ty Sym Fk Att Obj).
  Local Abbreviation FT x en t :=
    (ch_freeze_term (Ty := Ty) (En := En) (Sym := Sym) (Fk := Fk) (Att := Att) (Obj := Obj) V_eq_dec [(x, s_en en)] t).

  Lemma rnt_frz_var x en : FT x en (t_var x) = t_gen x.
  Proof.
    cbn. destruct (V_eq_dec x x) as [_|n]; [reflexivity|contradiction].
  Qed.

  Lemma rnt_frz_not_sk x en (t : stm) v : FT x en t <> t_sk v.
  Proof.
    destruct t as [y| | | |g|g|]; cbn; try discriminate; try destruct g.
    destruct (V_eq_dec y x); discriminate.
  Qed.

  Lemma rnt_frz_gen x en (t : stm) v : FT x en t = t_gen v -> t = t_var v.
  Proof.
    destruct t as [y| | | |g|g|]; cbn; try discriminate; try destruct g.
    destruct (V_eq_dec y x); [|discriminate]. intros H; injection H as ->.
    reflexivity.
  Qed.

  Definition rnt_headed x (l : stm) : Prop :=
    (exists k1 k2, l = t_fk k1 (t_fk k2 (t_var x))) \/
    (exists a, l = t_att a (t_var x)).

  Lemma rnt_cand_one x en (l r : stm) :
    rnt_headed x l ->
    qr_gen_cand V_eq_dec (Build_inst_eq (FT x en l) (FT x en r)) = None /\
    qr_sk_cand V_eq_dec (Build_inst_eq (FT x en l) (FT x en r)) = None.
  Proof.
    intros Hl.
    assert (Hocc : qr_gen_occurs V_eq_dec x (FT x en l) = true).
    { destruct Hl as [(k1 & k2 & ->)|(a & ->)]; cbn;
        destruct (V_eq_dec x x) as [_|n]; try contradiction; cbn;
        destruct (V_eq_dec x x) as [_|n]; try contradiction; reflexivity. }
    assert (Hlg : forall v, FT x en l <> t_gen v).
    { intros v H. apply rnt_frz_gen in H. subst l.
      destruct Hl as [(k1 & k2 & H)|(a & H)]; discriminate. }
    split.
    - unfold qr_gen_cand. cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs].
      destruct (FT x en l) eqn:EL; try (exfalso; exact (Hlg _ eq_refl));
        destruct (FT x en r) eqn:ER; try reflexivity;
        pose proof (rnt_frz_gen _ _ _ _ ER) as Er; subst r; cbn in ER;
        (destruct (V_eq_dec _ x) as [->|]; [|discriminate]);
        first [rewrite Hocc; reflexivity | cbn in Hocc; discriminate].
    - unfold qr_sk_cand. cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs].
      destruct (FT x en l) eqn:EL; try (exfalso; exact (rnt_frz_not_sk _ _ _ _ EL));
        destruct (FT x en r) eqn:ER; try reflexivity;
        exfalso; exact (rnt_frz_not_sk _ _ _ _ ER).
  Qed.
End Cand.

Lemma rnt_all_out {A B E : Type} (f : A -> (B + E)%type) (l : list A) bs :
  sbc_all f l = inl bs -> forall b, In b bs -> exists a, In a l /\ f a = inl b.
Proof.
  revert bs. induction l as [|a0 l IH]; intros bs H b Hb.
  - cbn in H. injection H as <-. destruct Hb.
  - cbn in H. destruct (f a0) as [b0|e0] eqn:Ef; [|discriminate].
    destruct (sbc_all f l) as [bs'|e1] eqn:El; [|discriminate].
    injection H as <-. destruct Hb as [<-|Hb].
    + exists a0. split; [left; reflexivity|exact Ef].
    + destruct (IH bs' eq_refl b Hb) as (a & Ha & Hfa).
      exists a. split; [right; exact Ha|exact Hfa].
Qed.

Section Rules.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}).

  Local Abbreviation EdQ := (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj).

  (* Every rule of sbc_rules on s is the one-variable rule on inl s, its
     conclusions those of eds of s. *)
  Lemma rnt_rule_shape x ens (eds : list EdQ) e0 s :
    In e0 (sbc_rules En1_eq_dec x ens eds) -> sbc_ed_en e0 = Some s ->
    exists c, e0 = Build_ed [(x, s_en (inl s))] [] [] c false /\
      forall lr, In lr c -> exists ed0, In ed0 eds /\ In lr (ed_ewh ed0).
  Proof.
    unfold sbc_rules. intros H Hs. apply in_flat_map in H.
    destruct H as (s' & _ & H).
    match type of H with In _ (match ?c with [] => _ | _ :: _ => _ end) =>
      destruct c as [|lr0 c'] eqn:Ec end; [destruct H|].
    destruct H as [<-|[]]. cbn in Hs. injection Hs as ->.
    exists (lr0 :: c'). split; [reflexivity|].
    intros lr Hlr. rewrite <- Ec in Hlr. apply in_flat_map in Hlr.
    destruct Hlr as (ed0 & Hed & Hlr). apply filter_In in Hed.
    exists ed0. split; [exact (proj1 Hed)|exact Hlr].
  Qed.

  Lemma rnt_eds_headed x (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (eds0 : list EdQ) :
    sbc_eds V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0 ->
    forall ed0 l r, In ed0 eds0 -> In (l, r) (ed_ewh ed0) -> rnt_headed x l.
  Proof.
    unfold sbc_eds. intros Heds ed0 l r Hed Hlr.
    destruct (sbc_all (sbc_fk_ed Fk1_eq_dec x M)
                (dedup_keys Fk1_eq_dec (sch_fks (map_src M))))
      as [l1|err] eqn:E1; [|discriminate].
    destruct (sbc_all (sbc_att_ed V_eq_dec Att1_eq_dec x M)
                (dedup_keys Att1_eq_dec (sch_atts (map_src M))))
      as [l2|err] eqn:E2; [|discriminate].
    injection Heds as <-. apply in_app_or in Hed. destruct Hed as [Hed|Hed].
    - destruct (rnt_all_out _ _ _ E1 _ Hed) as ([k [a b]] & _ & Hf).
      unfold sbc_fk_ed in Hf. cbn [fst snd] in Hf.
      destruct (map_fk_img Fk1_eq_dec M k) as [[st path]|]; [|discriminate].
      injection Hf as <-. destruct Hlr as [Hlr|[]]. injection Hlr as <- _.
      left. eauto.
    - destruct (rnt_all_out _ _ _ E2 _ Hed) as ([a [b ty]] & _ & Hf).
      unfold sbc_att_ed in Hf. cbn [fst snd] in Hf.
      destruct (map_att_img Att1_eq_dec M a) as [i|]; [|discriminate].
      injection Hf as <-. destruct Hlr as [Hlr|[]]. injection Hlr as <- _.
      right. eauto.
  Qed.

  (* The conclusions of a rule on s, by case: a foreign key k: s -> b of
     S, or an attribute a: s -> ty of S. *)
  Lemma rnt_rule_cases x (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (eds0 : list EdQ) e0 s l r :
    sbc_eds V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0 ->
    In e0 (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) ->
    sbc_ed_en e0 = Some s -> In (l, r) (ed_ewh e0) ->
    (exists k b st path,
       In (k, (s, b)) (dedup_keys Fk1_eq_dec (sch_fks (map_src M))) /\
       map_fk_img Fk1_eq_dec M k = Some (st, path) /\
       l = t_fk (sbcf_link b) (t_fk (sbcf_src k) (t_var x)) /\
       r = Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path)
             (t_fk (sbcf_link s) (t_var x))) \/
    (exists a ty i,
       In (a, (s, ty)) (dedup_keys Att1_eq_dec (sch_atts (map_src M))) /\
       map_att_img Att1_eq_dec M a = Some i /\
       l = t_att (@inl Att1 Att2 a) (t_var x) /\
       r = Spec.base_translate.term_subst1 V_eq_dec (ai_var i)
             (t_fk (sbcf_link s) (t_var x)) (sbc_lift_dst (ai_term i))).
  Proof.
    intros Heds He0 Hs Hlr.
    unfold sbc_rules in He0. apply in_flat_map in He0.
    destruct He0 as (s' & _ & H).
    match type of H with In _ (match ?c with [] => _ | _ :: _ => _ end) =>
      destruct c as [|lr0 c'] eqn:Ec end; [destruct H|].
    destruct H as [<-|[]]. cbn in Hs. injection Hs as ->.
    cbn [ed_ewh] in Hlr. rewrite <- Ec in Hlr. apply in_flat_map in Hlr.
    destruct Hlr as (ed0 & Hed & Hlr). apply filter_In in Hed.
    destruct Hed as [Hed Hen].
    unfold sbc_eds in Heds.
    destruct (sbc_all (sbc_fk_ed Fk1_eq_dec x M)
                (dedup_keys Fk1_eq_dec (sch_fks (map_src M))))
      as [l1|err] eqn:E1; [|discriminate].
    destruct (sbc_all (sbc_att_ed V_eq_dec Att1_eq_dec x M)
                (dedup_keys Att1_eq_dec (sch_atts (map_src M))))
      as [l2|err] eqn:E2; [|discriminate].
    injection Heds as <-. apply in_app_or in Hed. destruct Hed as [Hed|Hed].
    - destruct (rnt_all_out _ _ _ E1 _ Hed) as ([k [a b]] & Hk & Hf).
      unfold sbc_fk_ed in Hf. cbn [fst snd] in Hf.
      destruct (map_fk_img Fk1_eq_dec M k) as [[st path]|] eqn:Ek; [|discriminate].
      injection Hf as <-. cbn in Hen.
      destruct (En1_eq_dec s a) as [<-|]; [|discriminate].
      destruct Hlr as [Hlr|[]]. injection Hlr as <- <-.
      left. exists k, b, st, path. auto.
    - destruct (rnt_all_out _ _ _ E2 _ Hed) as ([a [b ty]] & Ha & Hf).
      unfold sbc_att_ed in Hf. cbn [fst snd] in Hf.
      destruct (map_att_img Att1_eq_dec M a) as [i|] eqn:Ea; [|discriminate].
      injection Hf as <-. cbn in Hen.
      destruct (En1_eq_dec s b) as [<-|]; [|discriminate].
      destruct Hlr as [Hlr|[]]. injection Hlr as <- <-.
      right. exists a, ty, i. auto.
  Qed.
End Rules.

Section Sat.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y}).
  Local Abbreviation tables := (sat_tables V Ty En Sym Fk Att Gen Sk Obj).

  Lemma rnt_in_sat_en (T : tables) n en r :
    In (n, (en, r)) (sat_rows T) -> In n (sat_en En_eq_dec T en).
  Proof.
    intros H. unfold sat_en, rows_of. rewrite map_map.
    apply in_map_iff. exists (n, (en, r)). split; [reflexivity|].
    apply filter_In. split; [exact H|]. cbn.
    destruct (En_eq_dec en en); [reflexivity|contradiction].
  Qed.

  Lemma rnt_key_nodup {X : Type} (l : list (nat * X)) n v :
    NoDup (map fst l) -> In (n, v) l -> key_lookup Nat.eq_dec n l = Some v.
  Proof.
    induction l as [|[k w] l IH]; intros Hd H; [destruct H|].
    cbn in Hd. inversion Hd as [|? ? Hk Hd']; subst.
    cbn [key_lookup]. destruct (Nat.eq_dec n k) as [->|Hne].
    - destruct H as [H|H]; [injection H as ->; reflexivity|].
      exfalso. apply Hk. apply in_map_iff. exists (k, v). split; [reflexivity|exact H].
    - destruct H as [H|H]; [injection H as -> ->; contradiction|exact (IH Hd' H)].
  Qed.

  Lemma rnt_repr_nodup (T : tables) n en r :
    NoDup (map fst (sat_rows T)) -> In (n, (en, r)) (sat_rows T) ->
    sat_repr T n = Some r.
  Proof.
    intros Hd H. unfold sat_repr. rewrite (rnt_key_nodup _ _ _ Hd H). reflexivity.
  Qed.
End Sat.

Lemma rnt_frz_none {V Ty En Sym Fk Att Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}) x (en : En)
    (c : list (sch_term V Ty Sym Fk Att Obj * sch_term V Ty Sym Fk Att Obj)) :
  (forall l r, In (l, r) c -> rnt_headed x l) ->
  let F := ch_freeze_eqs V_eq_dec [(x, s_en en)]
             (dedup_by (eq_pair_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Obj_eq_dec) c) in
  qr_first_cand (qr_gen_cand V_eq_dec) F = None /\
  qr_first_cand (qr_sk_cand V_eq_dec) F = None.
Proof.
  intros Hc F.
  assert (H : forall e, In e F ->
    qr_gen_cand V_eq_dec e = None /\ qr_sk_cand V_eq_dec e = None).
  { intros e He. unfold F, ch_freeze_eqs in He. apply in_map_iff in He.
    destruct He as ([l r] & <- & Hin). apply rnt_dedup_by_sub in Hin.
    exact (rnt_cand_one V_eq_dec x en l r (Hc l r Hin)). }
  split; apply rnt_first_cand_none; intros e He; apply (H e He).
Qed.


(* ------------------------------------------------------------------ *)
(* C. Assembly.                                                        *)
(* ------------------------------------------------------------------ *)

Lemma rnt_with_nil {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
  Spec.sigma_pointwise.with_lits th [] = th.
Proof.
  destruct th as [a b c]. unfold Spec.sigma_pointwise.with_lits. cbn.
  rewrite app_nil_r. reflexivity.
Qed.

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* E. The two sides of every rule conclusion have one sort, with x of
   sort inl s, in the stage's collage theory. *)
Definition rnt_typed_goal : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc2_stage_pre java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
      C eds0 igb isb J t ->
    forall e0 s l r,
    In e0 (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) ->
    sbc_ed_en e0 = Some s ->
    In (l, r) (ed_ewh e0) ->
    exists tau,
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
        (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J)))
        [(x, inr (inl s))]
        (Spec.base_translate.sch_term_lift (Gen := G) (Sk := S) l) = Some tau /\
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
        (Spec.base_saturate_correct.col_theory (inst_collage (chi_pres J)))
        [(x, inr (inl s))]
        (Spec.base_translate.sch_term_lift (Gen := G) (Sk := S) r) = Some tau.

Lemma rnt_main_of_typed :
  rnt_typed_goal -> Proofs.sigma_by_chase_iface2.sbc2_rules_of_no_triggers.
Proof.
  intros HT. unfold Proofs.sigma_by_chase_iface2.sbc2_rules_of_no_triggers.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t.
  set (En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec).
  set (Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec).
  set (Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec).
  cbv zeta. intros Hpre Htr.
  pose proof (HT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec
    S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb
    isb J t Hpre) as HT1. clear HT.
  unfold sbc2_rules_hold. intros e0 s l r w He0 Hs Hlr Hw.
  destruct (HT1 e0 s l r He0 Hs Hlr) as (tau & Htl & Htr2). clear HT1.
  destruct Hpre as (_ & _ & Heds & _ & Hsat & (fuel' & d & Hdr & Hq) & _).
  destruct Hsat as (_ & _ & Hpres & _).
  destruct Hpres as (Hnd & Hrep & Hall & _).
  destruct (Hall (inl s) w Hw) as (n0 & r' & _ & Hrow & Hwr).
  pose proof (Hrep _ _ _ Hrow) as Hr'.
  destruct (rnt_rule_shape En1_eq_dec x _ eds0 e0 s He0 Hs) as (c & -> & Hc).
  assert (Hhead : forall l0 r0, In (l0, r0) c -> rnt_headed x l0).
  { intros l0 r0 H. destruct (Hc _ H) as (ed0 & Hed & Hin).
    exact (rnt_eds_headed V_eq_dec Fk1_eq_dec Att1_eq_dec x M eds0 Heds
             ed0 l0 r0 Hed Hin). }
  destruct (rnt_frz_none V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
              Obj_eq_dec x (inl s : En1 + En2) c Hhead) as [Hg Hk].
  unfold ch_triggers in Htr. cbn [cs_schema cs_eds] in Htr.
  destruct (rnt_triggers_from V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec None rfuel C J _ 0 Htr _ He0)
    as (j & Hj).
  destruct (rnt_ed_holds V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec rfuel C J j x (inl s) c
              Hg Hk Hj n0 (rnt_in_sat_en En_eq_dec _ _ _ _ Hrow)) as (u & Hu & Heq).
  rewrite (rnt_repr_nodup _ _ _ _ Hnd Hrow) in Hu. injection Hu as <-.
  specialize (Heq l r Hlr).
  rewrite Hq in Heq. unfold ask in Heq.
  destruct (d fuel' (inst_collage (chi_pres J))) as [q|why] eqn:Ed;
    [|discriminate].
  pose proof (Hdr _ _ _ Ed) as Hright.
  unfold Spec.base_saturate_correct.pres_en_term in Hw, Hr'.
  unfold Spec.base_saturate_correct.pres_provable in Hwr.
  unfold Spec.base_decide_sound.sort_of in Hw, Hr', Htl, Htr2.
  unfold Spec.base_saturate_correct.col_theory in *.
  pose proof (rnt_sort_subst V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec _ x _ _ Hr') as E1.
  pose proof (rnt_sort_subst V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec _ x _ _ Hw) as E2.
  assert (Hqok : Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
            (col_to_kb (inst_collage (chi_pres J))) []
            (Spec.base_translate.term_subst1 V_eq_dec x r'
               (Spec.base_translate.sch_term_lift l))
            (Spec.base_translate.term_subst1 V_eq_dec x r'
               (Spec.base_translate.sch_term_lift r))).
  { split; [intros ? ? []|]. exists tau.
    unfold Spec.base_decide_sound.sort_of. rewrite !E1. split; assumption. }
  destruct (Hright [] _ _ Hqok) as [Hp _].
  specialize (Hp Heq).
  assert (Hwr' : Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
            (col_to_kb (inst_collage (chi_pres J))) [] w r') by exact Hwr.
  pose proof (rnt_subst_cong V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec _ x w r' _ Hw Hr' Hwr'
                _ _ Htl) as Cl.
  pose proof (rnt_subst_cong V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec _ x w r' _ Hw Hr' Hwr'
                _ _ Htr2) as Cr.
  unfold sbc2_litp, Spec.sigma_pointwise.lit_provable.
  exists []. split; [constructor|].
  unfold Spec.base_saturate_correct.col_theory. rewrite rnt_with_nil.
  eapply Spec.base_decide_sound.pv_trans; [exact Cl|].
  eapply Spec.base_decide_sound.pv_trans; [exact Hp|].
  apply Spec.base_decide_sound.pv_symm. exact Cr.
Qed.

(* Part E (rnt_typed_goal) is split into pieces in
   Proofs/sigma_by_chase_rnt_iface.v and assembled, with rnt_main_of_typed,
   in Proofs/sigma_by_chase_rnt_assembly.v. *)
