(* Mid piece sbc3_parts_shape of interface round 3 (piece sigma-by-chase).
   Route.
   A. Triggers. Every rule of sbc_rules is the one-variable rule
        Build_ed [(x, s_en (inl s))] [] [] c false
      for an entity s of S, every conclusion headed (rnt_eds_headed's
      shape), so q_make_query's redundancy removal finds no candidate
      (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_frz_none) and
      the query is ch_ed_query's own (psh_get_q). Each trigger of that
      rule is an unmet front row [(x, inl n)] with n a row of inl s.
   B. Parts. One trigger at position k with row n of representative r
      gives front C[x: en], back C[x: en] with the frozen conclusions,
      xxx = [(k x, k x)], aaa = [(k x, r renamed)], no nulls
      (psh_trigger_parts); ch_all_parts runs them in order.
   C. The representative is a term of entity inl s (sat_presents). *)
From Stdlib Require Import List Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_query Spec.rel_chase
  Spec.eval_query_redundancy Spec.eval_inst
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2 Proofs.sigma_by_chase_iface3.
From CqlCoq Require Spec.base_saturate_correct Spec.base_instance_check
  Spec.base_schema_check Proofs.sigma_by_chase_sub_rules_of_no_triggers.
Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* General lists.                                                       *)
(* ------------------------------------------------------------------ *)

Lemma psh_dedup_by_sub {A : Type} (eqb : A -> A -> bool) :
  forall l a, In a (dedup_by eqb l) -> In a l.
Proof.
  induction l as [|b l IH]; intros a H; cbn [dedup_by] in H; [destruct H|].
  destruct H as [<-|H]; [left; reflexivity|].
  apply filter_In in H. right. apply IH. exact (proj1 H).
Qed.

Lemma psh_dedup_by_in {A : Type} (eqb : A -> A -> bool)
    (Hs : forall a b, eqb a b = true -> a = b) :
  forall l a, In a l -> In a (dedup_by eqb l).
Proof.
  induction l as [|b l IH]; intros a H; [destruct H|].
  cbn [dedup_by]. destruct H as [<-|H]; [left; reflexivity|].
  destruct (eqb b a) eqn:Eb.
  - left. exact (Hs _ _ Eb).
  - right. apply filter_In. split; [exact (IH a H)|]. rewrite Eb. reflexivity.
Qed.

Lemma psh_all_out {A B E : Type} (f : A -> (B + E)%type) (l : list A) bs :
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

(* ------------------------------------------------------------------ *)
(* A. Triggers of a one-variable rule.                                  *)
(* ------------------------------------------------------------------ *)

Section Trig.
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
  Local Abbreviation row := (eval_row V Ty ch_en Sym Fk Att Gen Sk Obj).
  Local Abbreviation tables := (sat_tables V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation EQB :=
    (eq_pair_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec).
  Local Abbreviation FRZ x en c :=
    (ch_freeze_eqs V_eq_dec [(x, s_en en)] (dedup_by EQB c)).
  Local Abbreviation Q0 Sc x en c :=
    (Build_query Sc (ch_ed_schema Sc)
      [(chq_front, Build_q_block [(x, inl en)] []);
       (chq_back, Build_q_block [(x, inl en)] (FRZ x en c))]
      [] [(chq_unit, Build_q_fk [(x, t_gen x)] [])]).

  Lemma psh_get_q (Sc : schema V Ty En Sym Fk Att Obj) x en (c : list (stm * stm))
      rfuel :
    qr_first_cand (qr_gen_cand V_eq_dec) (FRZ x en c) = None ->
    qr_first_cand (qr_sk_cand V_eq_dec) (FRZ x en c) = None ->
    ch_get_q V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
      None rfuel Sc (Build_ed [(x, s_en en)] [] [] c false) = inl (Q0 Sc x en c).
  Proof.
    intros Hg Hs. unfold ch_get_q.
    change (ch_ed_query V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
              Obj_eq_dec Sc (Build_ed [(x, s_en en)] [] [] c false))
      with (Q0 Sc x en c).
    unfold q_make_query, q_redundancy_option, q_remove_redundant_vars.
    destruct rfuel; cbn [qr_loop_gen qr_loop_sk qr_find q_ens qr_first_cand
      Spec.base_term_type.mem_dec qb_where];
      cbn -[qr_first_cand qr_gen_cand qr_sk_cand ch_freeze_eqs dedup_by];
      rewrite ?Hg, ?Hs; reflexivity.
  Qed.

  Local Abbreviation EXT T q b d v en tu :=
    (ev_extend V Ty Sym En Fk Att ch_en ch_fk Empty_set Gen Sk Obj V_eq_dec
       En_eq_dec T q b d v en tu).
  Local Abbreviation EVI Q T A q :=
    (eval_inst V Ty Sym En Fk Att ch_en ch_fk Empty_set Gen Sk Obj V_eq_dec
       En_eq_dec Fk_eq_dec Att_eq_dec ch_en_eq_dec ch_fk_eq_dec
       Spec.rel_sigma_eds.empty_set_eq_dec Gen_eq_dec Sk_eq_dec Q T A q).
  Local Abbreviation UNMET i Q T A q fr bk :=
    (ch_unmet V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q fr bk).

  Lemma psh_ev_map_ok {A B : Type}
      (f : A -> eval_run V Ty Sym En Fk Att ch_en ch_fk Empty_set Gen Sk Obj B) :
    forall l bs, ev_map f l = ev_ok bs -> Forall2 (fun a b => f a = ev_ok b) l bs.
  Proof.
    induction l as [|a l IH]; intros bs H; cbn [ev_map] in H.
    - injection H as <-. constructor.
    - destruct (f a) as [b|w] eqn:Ef; [|discriminate].
      destruct (ev_map f l) as [bs'|w] eqn:El; [|discriminate].
      injection H as <-. constructor; [exact Ef|]. apply IH. reflexivity.
  Qed.

  Lemma psh_f2_in_r {A B : Type} (R : A -> B -> Prop) :
    forall l bs b, Forall2 R l bs -> In b bs -> exists a, In a l /\ R a b.
  Proof.
    intros l bs b H. induction H as [|a0 b0 l bs Hr Hf IH]; intros Hin; [destruct Hin|].
    destruct Hin as [<-|Hin].
    - exists a0. split; [left; reflexivity|exact Hr].
    - destruct (IH Hin) as (a & Ha & Hab). exists a. split; [right; exact Ha|exact Hab].
  Qed.

  Lemma psh_extend_out (T : tables) q b d v en (tuples rs : list row) :
    EXT T q b d v en tuples = ev_ok rs ->
    forall a, In a rs -> exists tu n, In tu tuples /\
      In n (sat_en En_eq_dec T en) /\
      a = mk_eval_row (er_en tu) ((v, inl n) :: er_cells tu).
  Proof.
    unfold ev_extend. intros H a Ha.
    match type of H with ev_bind ?X _ = _ => destruct X as [ls0|w] eqn:E0 end;
      [|discriminate].
    cbn [ev_bind] in H. injection H as <-.
    apply psh_ev_map_ok in E0.
    apply in_concat in Ha as (l1 & Hl1 & Ha).
    destruct (psh_f2_in_r _ _ _ _ E0 Hl1) as (tu & Htu & Hf).
    match type of Hf with ev_bind ?X _ = _ => destruct X as [ls1|w] eqn:E1 end;
      [|discriminate].
    cbn [ev_bind] in Hf. injection Hf as <-.
    apply psh_ev_map_ok in E1.
    apply in_concat in Ha as (l2 & Hl2 & Ha).
    destruct (psh_f2_in_r _ _ _ _ E1 Hl2) as (n & Hn & Hg).
    match type of Hg with ev_bind ?X _ = _ => destruct X as [keep|w] eqn:E2 end;
      [|discriminate].
    cbn [ev_bind] in Hg. injection Hg as <-.
    destruct keep; [|destruct Ha].
    destruct Ha as [<-|[]].
    exists tu, n. split; [exact Htu|split; [exact Hn|reflexivity]].
  Qed.

  Lemma psh_eval_rows (Sc : schema V Ty En Sym Fk Att Obj) x en c (T : tables) A q o :
    EVI (Q0 Sc x en c) T A q = ev_ok o ->
    exists fr bk,
      assoc_lookup ch_en_eq_dec chq_front (evo_ens o) = Some ([x], fr) /\
      assoc_lookup ch_en_eq_dec chq_back (evo_ens o) = Some ([x], bk) /\
      EXT T q (Build_q_block [(x, inl en)] []) [x] x en
        [mk_eval_row chq_front []] = ev_ok fr.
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
    split; [reflexivity|split; reflexivity].
  Qed.

  Lemma psh_unmet_sub i Q (T : tables) A q (fr : list row) bk :
    forall es, UNMET i Q T A q fr bk = inl es -> forall e, In e es -> In e fr.
  Proof.
    induction fr as [|e0 fr IH]; intros es H e He.
    - cbn in H. injection H as <-. destruct He.
    - cbn [ch_unmet] in H.
      destruct (ch_met V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q e0 bk)
        as [[|]|w]; [| |discriminate].
      + right. exact (IH es H e He).
      + destruct (UNMET i Q T A q fr bk) as [r|w] eqn:Er; [|discriminate].
        injection H as <-. destruct He as [<-|He]; [left; reflexivity|].
        right. exact (IH r eq_refl e He).
  Qed.

  (* The triggers of a one-variable rule whose frozen conclusions give no
     redundancy candidate: ED query Q0, an unmet front row [(x, inl n)]
     with n a row of en. *)
  Lemma psh_ed_trig rfuel (Sc : schema V Ty En Sym Fk Att Obj)
      (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) i x en c ts :
    qr_first_cand (qr_gen_cand V_eq_dec) (FRZ x en c) = None ->
    qr_first_cand (qr_sk_cand V_eq_dec) (FRZ x en c) = None ->
    ch_ed_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec None rfuel Sc I i
      (Build_ed [(x, s_en en)] [] [] c false) = inl ts ->
    forall t, In t ts ->
      chtr_query t = Q0 Sc x en c /\
      exists n, chtr_row t = mk_eval_row chq_front [(x, inl n)] /\
        In n (sat_en En_eq_dec (chi_tables I) en).
  Proof.
    intros Hg Hs H t Ht.
    unfold ch_ed_triggers in H.
    destruct (ch_front_is_empty V_eq_dec En_eq_dec (chi_tables I)
                (Build_ed [(x, s_en en)] [] [] c false)).
    { injection H as <-. destruct Ht. }
    rewrite (psh_get_q Sc x en c rfuel Hg Hs) in H.
    destruct (EVI (Q0 Sc x en c) (chi_tables I) (chi_talg I) (chi_q I))
      as [o|w] eqn:Ev; [|discriminate].
    destruct (psh_eval_rows _ _ _ _ _ _ _ _ Ev) as (fr & bk & Hf & Hb & Ef).
    rewrite Hf, Hb in H.
    destruct (UNMET i (Q0 Sc x en c) (chi_tables I) (chi_talg I) (chi_q I) fr bk)
      as [es|w] eqn:Eu; [|discriminate].
    injection H as <-.
    apply in_map_iff in Ht as (e & <- & He).
    pose proof (psh_unmet_sub _ _ _ _ _ _ _ _ Eu e He) as Hfr.
    destruct (psh_extend_out _ _ _ _ _ _ _ _ Ef e Hfr) as (tu & n & Htu & Hn & Ee).
    destruct Htu as [<-|[]]. cbn [er_en er_cells] in Ee.
    split; [reflexivity|]. exists n. split; [exact Ee|exact Hn].
  Qed.

  Lemma psh_triggers_from rfuel (Sc : schema V Ty En Sym Fk Att Obj)
      (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) (l : list (ed V Ty En Sym Fk Att Obj)) :
    forall i ts,
    ch_triggers_from V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec None rfuel Sc I i l = inl ts ->
    forall t, In t ts -> exists e j tsj, In e l /\
      ch_ed_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec None rfuel Sc I j e = inl tsj /\
      In t tsj.
  Proof.
    induction l as [|a l IH]; intros i ts H t Ht.
    { cbn in H. injection H as <-. destruct Ht. }
    cbn [ch_triggers_from] in H.
    destruct (ch_ed_triggers _ _ _ _ _ _ _ _ _ None rfuel Sc I i a) as [ts1|w] eqn:E1;
      [|discriminate].
    destruct (ch_triggers_from _ _ _ _ _ _ _ _ _ None rfuel Sc I (Datatypes.S i) l)
      as [ts2|w] eqn:E2; [|discriminate].
    injection H as <-. apply in_app_or in Ht. destruct Ht as [Ht|Ht].
    - exists a, i, ts1. split; [left; reflexivity|split; [exact E1|exact Ht]].
    - destruct (IH _ _ E2 t Ht) as (e & j & tsj & He & Ej & Hj).
      exists e, j, tsj. split; [right; exact He|split; [exact Ej|exact Hj]].
  Qed.
End Trig.

(* ------------------------------------------------------------------ *)
(* B. The parts of a trigger, and of all triggers.                      *)
(* ------------------------------------------------------------------ *)

Section Parts.
  Context {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V).

  Local Abbreviation stm := (sch_term V Ty Sym Fk Att Obj).
  Local Abbreviation tables := (sat_tables V Ty En Sym Fk Att G S Obj).
  Local Abbreviation EQB :=
    (eq_pair_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec).
  Local Abbreviation FRZ x en c :=
    (ch_freeze_eqs V_eq_dec [(x, s_en en)] (dedup_by EQB c)).
  Local Abbreviation Q0 Sc x en c :=
    (Build_query Sc (ch_ed_schema Sc)
      [(chq_front, Build_q_block [(x, inl en)] []);
       (chq_back, Build_q_block [(x, inl en)] (FRZ x en c))]
      [] [(chq_unit, Build_q_fk [(x, t_gen x)] [])]).
  Local Abbreviation PART Sc x en c k r :=
    (mk_ch_parts (Gen := Gen) (Sk := Sk) k
       (Build_inst_pres Sc [(x, en)] [] [])
       (Build_inst_pres Sc [(x, en)] [] (FRZ x en c))
       [(chg_new k x, t_gen (chg_new k x))]
       [(chg_new k x, ch_rename inj_g inj_s r)] [] []).

  Lemma psh_trigger_parts (T : tables) k
      (t : ch_trigger V Ty En Sym Fk Att G S Obj)
      (Sc : schema V Ty En Sym Fk Att Obj) x en c n r :
    chtr_query t = Q0 Sc x en c ->
    chtr_row t = mk_eval_row chq_front [(x, inl n)] ->
    sat_repr T n = Some r ->
    ch_trigger_parts V_eq_dec inj_g inj_s T k t = inl (PART Sc x en c k r).
  Proof.
    intros Hq Hrow Hr. unfold ch_trigger_parts. rewrite Hq, Hrow.
    cbn -[sat_repr ch_freeze_eqs dedup_by ch_rename].
    repeat match goal with
           | |- context [V_eq_dec x x] =>
               destruct (V_eq_dec x x) as [_|Hn]; [|contradiction]
           end.
    cbn -[sat_repr ch_freeze_eqs dedup_by ch_rename].
    rewrite Hr. reflexivity.
  Qed.

  Lemma psh_all_parts (T : tables) (Sc : schema V Ty En Sym Fk Att Obj) x
      (R : En -> list (stm * stm) -> term V Ty Sym Fk Att G S Obj -> Prop) :
    forall ts k,
    (forall t, In t ts -> exists en c n r,
       chtr_query t = Q0 Sc x en c /\
       chtr_row t = mk_eval_row chq_front [(x, inl n)] /\
       sat_repr T n = Some r /\ R en c r) ->
    exists ps,
      ch_all_parts V_eq_dec inj_g inj_s T k ts = inl ps /\
      map chp_pos ps = seq k (length ps) /\
      forall p, In p ps -> exists en c r j, R en c r /\ p = PART Sc x en c j r.
  Proof.
    induction ts as [|t ts IH]; intros k H.
    { exists []. split; [reflexivity|split; [reflexivity|intros p []]]. }
    destruct (H t (or_introl eq_refl)) as (en & c & n & r & Hq & Hrow & Hr & HR).
    destruct (IH (Datatypes.S k) (fun t' Ht' => H t' (or_intror Ht')))
      as (ps & Hps & Hpos & Hall).
    exists (PART Sc x en c k r :: ps).
    split; [|split].
    - cbn [ch_all_parts].
      rewrite (psh_trigger_parts T k t Sc x en c n r Hq Hrow Hr), Hps.
      reflexivity.
    - cbn [map length seq chp_pos]. rewrite Hpos. reflexivity.
    - intros p [<-|Hp].
      + exists en, c, r, k. split; [exact HR|reflexivity].
      + exact (Hall p Hp).
  Qed.
End Parts.

(* ------------------------------------------------------------------ *)
(* The rules of sbc_rules.                                              *)
(* ------------------------------------------------------------------ *)

Section Rules.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}).

  Local Abbreviation EdQ := (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj).

  Lemma psh_rule_shape x ens (eds : list EdQ) e0 :
    In e0 (sbc_rules En1_eq_dec x ens eds) ->
    exists s c, In s ens /\ e0 = Build_ed [(x, s_en (inl s))] [] [] c false /\
      forall lr, In lr c -> exists ed0, In ed0 eds /\ In lr (ed_ewh ed0).
  Proof.
    unfold sbc_rules. intros H. apply in_flat_map in H.
    destruct H as (s & Hs & H).
    match type of H with In _ (match ?c with [] => _ | _ :: _ => _ end) =>
      destruct c as [|lr0 c'] eqn:Ec end; [destruct H|].
    destruct H as [<-|[]].
    exists s, (lr0 :: c'). split; [apply nodup_In in Hs; exact Hs|].
    split; [reflexivity|].
    intros lr Hlr. rewrite <- Ec in Hlr. apply in_flat_map in Hlr.
    destruct Hlr as (ed0 & Hed & Hlr). apply filter_In in Hed.
    exists ed0. split; [exact (proj1 Hed)|exact Hlr].
  Qed.

  Lemma psh_eds_headed x (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (eds0 : list EdQ) :
    sbc_eds V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0 ->
    forall ed0 l r, In ed0 eds0 -> In (l, r) (ed_ewh ed0) ->
      Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_headed x l.
  Proof.
    unfold sbc_eds. intros Heds ed0 l r Hed Hlr.
    destruct (sbc_all (sbc_fk_ed Fk1_eq_dec x M)
                (dedup_keys Fk1_eq_dec (sch_fks (map_src M))))
      as [l1|err] eqn:E1; [|discriminate].
    destruct (sbc_all (sbc_att_ed V_eq_dec Att1_eq_dec x M)
                (dedup_keys Att1_eq_dec (sch_atts (map_src M))))
      as [l2|err] eqn:E2; [|discriminate].
    injection Heds as <-. apply in_app_or in Hed. destruct Hed as [Hed|Hed].
    - destruct (psh_all_out _ _ _ E1 _ Hed) as ([k [a b]] & _ & Hf).
      unfold sbc_fk_ed in Hf. cbn [fst snd] in Hf.
      destruct (map_fk_img Fk1_eq_dec M k) as [[st path]|]; [|discriminate].
      injection Hf as <-. destruct Hlr as [Hlr|[]]. injection Hlr as <- _.
      left. eauto.
    - destruct (psh_all_out _ _ _ E2 _ Hed) as ([a [b ty]] & _ & Hf).
      unfold sbc_att_ed in Hf. cbn [fst snd] in Hf.
      destruct (map_att_img Att1_eq_dec M a) as [i|]; [|discriminate].
      injection Hf as <-. destruct Hlr as [Hlr|[]]. injection Hlr as <- _.
      right. eauto.
  Qed.
End Rules.

(* ------------------------------------------------------------------ *)
(* C. Tables.                                                           *)
(* ------------------------------------------------------------------ *)

Section Sat.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y}).
  Local Abbreviation tables := (sat_tables V Ty En Sym Fk Att Gen Sk Obj).

  Lemma psh_sat_en_row (T : tables) en n :
    In n (sat_en En_eq_dec T en) -> exists r, In (n, (en, r)) (sat_rows T).
  Proof.
    unfold sat_en, rows_of. rewrite map_map. intros H.
    apply in_map_iff in H as ([k [e r]] & Hk & Hin). cbn in Hk. subst k.
    apply filter_In in Hin as [Hin He]. cbn in He.
    destruct (En_eq_dec e en) as [->|]; [|discriminate]. eauto.
  Qed.

  Lemma psh_key_nodup {X : Type} (l : list (nat * X)) n v :
    NoDup (map fst l) -> In (n, v) l -> key_lookup Nat.eq_dec n l = Some v.
  Proof.
    induction l as [|[k w] l IH]; intros Hd H; [destruct H|].
    cbn in Hd. inversion Hd as [|? ? Hk Hd']; subst.
    cbn [key_lookup]. destruct (Nat.eq_dec n k) as [->|Hne].
    - destruct H as [H|H]; [injection H as ->; reflexivity|].
      exfalso. apply Hk. apply in_map_iff. exists (k, v). split; [reflexivity|exact H].
    - destruct H as [H|H]; [injection H as -> ->; contradiction|exact (IH Hd' H)].
  Qed.

  Lemma psh_repr_nodup (T : tables) n en r :
    NoDup (map fst (sat_rows T)) -> In (n, (en, r)) (sat_rows T) ->
    sat_repr T n = Some r.
  Proof.
    intros Hd H. unfold sat_repr. rewrite (psh_key_nodup _ _ _ Hd H). reflexivity.
  Qed.
End Sat.

(* ------------------------------------------------------------------ *)
(* The piece.                                                           *)
(* ------------------------------------------------------------------ *)

Theorem sbc3_parts_shape_proof : Proofs.sigma_by_chase_iface3.sbc3_parts_shape.
Proof.
  unfold Proofs.sigma_by_chase_iface3.sbc3_parts_shape.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx.
  destruct Hctx as (_ & _ & Hst & Htr & _ & _).
  unfold sbc2_stage_pre in Hst. cbv zeta in Hst.
  destruct Hst as (_ & _ & Heds & _ & Hsat & _ & _).
  destruct Hsat as (_ & _ & Hpres & _).
  destruct Hpres as (Hnd & Hrows & _).
  set (En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec) in *.
  set (Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) in *.
  set (Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) in *.
  set (rules := sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) in *.
  set (R := fun (en : En1 + En2) c r =>
    exists s, en = inl s /\ In s (sch_ens (map_src M)) /\
      In (Build_ed [(x, s_en (inl s))] [] [] c false) rules /\
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
        (chi_pres J) (inl s) r).
  destruct (psh_all_parts V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
              Obj_eq_dec (Gen := Gen) (Sk := Sk) inj_g inj_s (chi_tables J) C x R
              (dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                           Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec) ts) 0)
    as (ps & Hps & Hpos & Hall).
  { intros tr Htr0. apply psh_dedup_by_sub in Htr0.
    unfold ch_triggers in Htr. cbn [cs_schema cs_eds] in Htr.
    destruct (psh_triggers_from V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec rfuel C J
                rules 0 ts Htr tr Htr0) as (e & j & tsj & He & Ej & Hj).
    destruct (psh_rule_shape En1_eq_dec x (sch_ens (map_src M)) eds0 e He)
      as (s & c & Hs & -> & Hc).
    assert (Hhd : forall l r, In (l, r) c ->
                Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_headed x l).
    { intros l r Hlr. destruct (Hc (l, r) Hlr) as (ed0 & Hed0 & Hin).
      exact (psh_eds_headed V_eq_dec Fk1_eq_dec Att1_eq_dec x M eds0 Heds
               ed0 l r Hed0 Hin). }
    destruct (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_frz_none
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
                x (@inl En1 En2 s) c Hhd) as [Hg Hsk].
    destruct (psh_ed_trig V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec rfuel C J j x (inl s) c
                tsj Hg Hsk Ej tr Hj) as (Hq & nn & Hrow & Hnn).
    destruct (psh_sat_en_row En_eq_dec (chi_tables J) (inl s) nn Hnn) as (r0 & Hr0).
    exists (inl s), c, nn, r0.
    split; [exact Hq|split; [exact Hrow|split]].
    - exact (psh_repr_nodup (chi_tables J) nn (inl s) r0 Hnd Hr0).
    - exists s. split; [reflexivity|split; [exact Hs|split; [exact He|]]].
      exact (Hrows nn (inl s) r0 Hr0). }
  exists ps. split; [exact Hps|]. split; [exact Hpos|].
  intros p Hp. destruct (Hall p Hp) as (en & c & r & k & HR & ->).
  destruct HR as (s & -> & Hs & He & Hr).
  exists s, r, (Build_ed [(x, s_en (inl s))] [] [] c false).
  cbn [chp_pos chp_xxx chp_aaa chp_yyy chp_bbb chp_front chp_back
       inst_sch inst_gens inst_sks inst_eqs ed_ewh].
  split; [exact Hs|]. split; [exact He|]. split; [reflexivity|].
  split; [exact Hr|].
  do 8 (split; [reflexivity|]).
  intros q. unfold ch_freeze_eqs. rewrite in_map_iff. split.
  - intros ([l r'] & <- & Hin). apply psh_dedup_by_sub in Hin.
    exists l, r'. split; [exact Hin|reflexivity].
  - intros (l & r' & Hin & ->). exists (l, r'). split; [reflexivity|].
    apply psh_dedup_by_in; [|exact Hin].
    apply Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_pair_eqb_sound.
Qed.

Print Assumptions sbc3_parts_shape_proof.
