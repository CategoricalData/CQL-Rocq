(* Proofs for piece pi-inst. Statements: Spec/pi_inst.v.
   Proved here: all five propositions of the spec (see the sections below). *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_transform_check
  Spec.base_term_type Spec.pi_repr Spec.delta_inst Spec.pi_inst.
From CqlCoq Require Spec.base_sig Spec.base_typeside Proofs.delta_functor Proofs.delta_inst_valid
  Proofs.base_saturate_correct.
Set Warnings "-register-all".

Arguments Spec.pi_inst.pi_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B} r f.
Arguments Spec.pi_inst.pi_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B} f l.

(* Inverting a bind that ends in pi_ok. *)
Lemma pib_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
  (r : pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A)
  (f : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B) (b : B) :
  pi_bind r f = pi_ok b -> exists a, r = pi_ok a /\ f a = pi_ok b.
Proof.
  unfold pi_bind. destruct r as [a|w].
  - intro H. exists a. split; [reflexivity | exact H].
  - intro H. discriminate H.
Qed.

(* Inverting a map over a cons that ends in pi_ok. *)
Lemma pi_map_cons_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
  (f : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B)
  (a : A) (l : list A) (bs : list B) :
  Spec.pi_inst.pi_map f (a :: l) = pi_ok bs ->
  exists b bs', bs = b :: bs' /\ f a = pi_ok b /\ Spec.pi_inst.pi_map f l = pi_ok bs'.
Proof.
  cbn [Spec.pi_inst.pi_map]. destruct (f a) as [b|w] eqn:Fa; [|intro H; discriminate H].
  destruct (Spec.pi_inst.pi_map f l) as [bs'|w'] eqn:Fl; [|intro H; discriminate H].
  intro H. inversion H; subst. exists b, bs'. split; [reflexivity|]. split; reflexivity.
Qed.

(* A map that ends in pi_ok: the keys of the answers are the keys of the inputs. *)
Lemma pi_map_key {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B C : Type}
  (f : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B)
  (k : B -> C) (k' : A -> C) (l : list A) (bs : list B) :
  (forall a b, f a = pi_ok b -> k b = k' a) ->
  Spec.pi_inst.pi_map f l = pi_ok bs -> map k bs = map k' l.
Proof.
  revert bs. induction l as [|a l IH]; intros bs Hk H.
  - cbn [Spec.pi_inst.pi_map] in H. inversion H; subst. reflexivity.
  - destruct (pi_map_cons_inv f a l bs H) as (b & bs' & -> & Fa & Fl).
    cbn [map]. f_equal.
    + exact (Hk a b Fa).
    + exact (IH bs' Hk Fl).
Qed.

(* ------------------------------------------------------------------ *)
(* pi_inst_sat_stop_passed                                             *)
(* ------------------------------------------------------------------ *)

Lemma pi_inst_sat_stop_passed_proof : pi_inst_sat_stop_passed.
Proof.
  unfold pi_inst_sat_stop_passed.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP w H.
  unfold Spec.pi_inst.pi_inst. rewrite H. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* pi_parts_are_entities                                               *)
(* ------------------------------------------------------------------ *)

Lemma pi_parts_are_entities_proof : pi_parts_are_entities.
Proof.
  unfold pi_parts_are_entities.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o H.
  unfold Spec.pi_inst.pi_inst in H.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HS.
  - cbn zeta in H. unfold Spec.pi_inst.pi_of_tables in H.
    destruct (pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
    destruct (pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
    destruct (pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
    destruct (pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
    destruct (pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
    destruct (pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
    injection H6 as Ho. subst o. cbn [Spec.pi_inst.po_parts].
    assert (Hk1 : map Spec.pi_inst.pp_en parts = map fst pres).
    { refine (pi_map_key _ _ _ _ _ _ Hparts).
      intros a b Hab. unfold Spec.pi_inst.pi_part_of in Hab. cbv zeta beta in Hab.
      destruct (pib_inv _ _ _ Hab) as (ncs & _ & Hn). cbv beta zeta in Hn.
      destruct (pib_inv _ _ _ Hn) as (es & _ & He). cbv beta zeta in He.
      injection He as <-. reflexivity. }
    assert (Hk2 : map fst pres = map (fun t => t)
                    (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M))).
    { refine (pi_map_key _ _ _ _ _ _ Hpres).
      intros a b Hab. cbv beta in Hab.
      destruct (pib_inv _ _ _ Hab) as (pr & _ & Hpr). cbv beta in Hpr.
      injection Hpr as <-. reflexivity. }
    rewrite Hk1, Hk2. apply map_id.
  - cbn in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* Helpers for the three row propositions.                             *)
(* ------------------------------------------------------------------ *)

(* An element of the output of pi_map comes from an input. *)
Lemma pi_map_in {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
  (f : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B)
  (l : list A) (bs : list B) :
  Spec.pi_inst.pi_map f l = pi_ok bs ->
  forall b, In b bs -> exists a, In a l /\ f a = pi_ok b.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H b Hb.
  - cbn [Spec.pi_inst.pi_map] in H. inversion H; subst. destruct Hb.
  - destruct (pi_map_cons_inv f a l bs H) as (b0 & bs' & -> & Fa & Fl).
    destruct Hb as [<-|Hb].
    + exists a. split; [left; reflexivity | exact Fa].
    + destruct (IH bs' Fl b Hb) as (a' & Ha' & Hf). exists a'. split; [right; exact Ha' | exact Hf].
Qed.

(* NoDup helpers. *)
Lemma nodup_map_inj {A B : Type} (g : A -> B) (l : list A) :
  (forall x y, g x = g y -> x = y) -> NoDup l -> NoDup (map g l).
Proof.
  intros Hg. induction l as [|a l IH]; intro H; cbn [map].
  - constructor.
  - constructor.
    + intro Hin. apply in_map_iff in Hin. destruct Hin as (y & Hy & Hyl).
      apply Hg in Hy. subst y. inversion H; subst. contradiction.
    + apply IH. inversion H; subst. assumption.
Qed.

Lemma nodup_flat_map_key {A A' B C : Type} (p : A -> A') (k : B -> C) (h : C -> A')
  (f : A -> list B) (l : list A) :
  NoDup (map p l) ->
  (forall a, In a l -> NoDup (map k (f a))) ->
  (forall a b, In a l -> In b (f a) -> h (k b) = p a) ->
  NoDup (map k (flat_map f l)).
Proof.
  induction l as [|a l IH]; intros Hp Hf Hh; cbn [flat_map map].
  - constructor.
  - rewrite map_app. apply NoDup_app.
    + apply Hf. left. reflexivity.
    + apply IH.
      * inversion Hp; subst. assumption.
      * intros a0 Ha0. apply Hf. right. exact Ha0.
      * intros a0 b Ha0 Hb. apply Hh; [right; exact Ha0 | exact Hb].
    + intros x Hx Hx2.
      apply in_map_iff in Hx. destruct Hx as (b & <- & Hb).
      apply in_map_iff in Hx2. destruct Hx2 as (b' & Heq & Hb').
      apply in_flat_map in Hb'. destruct Hb' as (a' & Ha' & Hb').
      pose proof (Hh a b (or_introl eq_refl) Hb) as E1.
      pose proof (Hh a' b' (or_intror Ha') Hb') as E2.
      rewrite Heq in E2. rewrite E1 in E2.
      inversion Hp; subst. apply H1. rewrite E2. apply in_map. exact Ha'.
Qed.

Definition pi_nk {A B C : Type} (ch : list (A * (B * C))) : list (A * B) :=
  map (fun p => (fst p, fst (snd p))) ch.

Lemma pi_number_fst {A : Type} (l : list A) (n : nat) :
  map fst (Spec.pi_inst.pi_number n l) = seq n (length l).
Proof.
  revert n. induction l as [|a l IH]; intro n; cbn [Spec.pi_inst.pi_number map length seq].
  - reflexivity.
  - f_equal. apply IH.
Qed.

Lemma nodup_filter_fst {A B : Type} (q : (A * B) -> bool) (l : list (A * B)) :
  NoDup (map fst l) -> NoDup (map fst (filter q l)).
Proof.
  induction l as [|a l IH]; intro H; cbn [map filter] in *; [exact H|].
  inversion H; subst.
  destruct (q a); [|apply IH; assumption].
  cbn [map]. constructor.
  - intro Hin. apply in_map_iff in Hin. destruct Hin as (y & Hy & Hyl).
    apply filter_In in Hyl. apply H2. apply in_map_iff. exists y. split; [exact Hy | apply Hyl].
  - apply IH. assumption.
Qed.


Section PiP.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable cls_enum : Cls -> option (list Obj).
Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

Local Abbreviation PELEMS := (Spec.pi_inst.pi_elems V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
Local Abbreviation PKEEP := (Spec.pi_inst.pi_keep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
Local Abbreviation PCAND := (Spec.pi_inst.pi_candidate V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj Cls En1_eq_dec Att2_eq_dec).
Local Abbreviation PGI := (Spec.pi_inst.pi_gen_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj Cls).
Local Abbreviation CHK := (Spec.base_transform_check.tf_eqs_check java_tys obj_test
  V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
  (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec)
  Gen_eq_dec Sk_eq_dec false).

Lemma keep_ok t dp T :
  PKEEP t dp T = pi_ok true -> CHK dp T = Spec.base_transform_check.tfc_ok.
Proof.
  unfold Spec.pi_inst.pi_keep.
  destruct (CHK dp T) as [|_|err];
    [ intro H; reflexivity
    | intro H; discriminate H
    | destruct err; intro H; discriminate H ].
Qed.

Lemma cand_inv t D IP IT pl a ch T :
  PCAND t D IP IT pl a ch = pi_ok T ->
  exists gens sks, PGI IT a = pi_ok gens
    /\ T = Spec.base_transform.Build_transform D IP gens sks.
Proof.
  unfold Spec.pi_inst.pi_candidate. intro H.
  destruct (pib_inv _ _ _ H) as (gens & Hg & H1). cbv beta in H1.
  destruct (pib_inv _ _ _ H1) as (sks & _ & H2). cbv beta in H2.
  injection H2 as <-. exists gens, sks. split; [exact Hg | reflexivity].
Qed.

Lemma elems_inv t dp D IP IT pl cs es :
  PELEMS t dp D IP IT pl cs = pi_ok es ->
  forall e, In e es -> exists a ch T,
    In (a, ch) cs /\ PCAND t D IP IT pl a ch = pi_ok T
    /\ PKEEP t dp T = pi_ok true
    /\ e = mk_pi_elem a (map (fun p => (fst p, fst (snd p))) ch) T.
Proof.
  revert es. induction cs as [|[a ch] cs IH]; intros es H e He.
  - cbn [Spec.pi_inst.pi_elems] in H. inversion H; subst. destruct He.
  - cbn [Spec.pi_inst.pi_elems] in H.
    destruct (pib_inv _ _ _ H) as (T & HC & H1). cbv beta in H1.
    destruct (pib_inv _ _ _ H1) as (k & HK & H2). cbv beta in H2.
    destruct (pib_inv _ _ _ H2) as (rest & HR & H3). cbv beta in H3.
    injection H3 as <-.
    destruct k.
    + destruct He as [<-|He].
      * exists a, ch, T. repeat split; [left; reflexivity | exact HC | exact HK].
      * destruct (IH rest HR e He) as (a' & ch' & T' & Hin & Hc & Hk & Ee).
        exists a', ch', T'. repeat split; try assumption. right. exact Hin.
    + destruct (IH rest HR e He) as (a' & ch' & T' & Hin & Hc & Hk & Ee).
      exists a', ch', T'. repeat split; try assumption. right. exact Hin.
Qed.

Lemma prep_delta dY fuel size M t YT DO pl :
  Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t = pi_ok (YT, (DO, pl)) ->
  exists YA,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec M YT YA
    = Spec.delta_inst.dl_ok DO.
Proof.
  intro H. unfold Spec.pi_inst.pi_prep in H. cbv zeta in H.
  match type of H with
  | context [match ?x with Spec.pi_repr.rr_stop _ => _ | Spec.pi_repr.rr_ok _ => _ end] =>
      destruct x as [YT0|w] eqn:E1
  end; [|discriminate H].
  match type of H with
  | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x as [YA|w] eqn:E2
  end; [|discriminate H].
  match type of H with
  | context [match ?x with Spec.delta_inst.dl_stop _ => _ | Spec.delta_inst.dl_ok _ => _ end] =>
      destruct x as [DO0|w] eqn:E3
  end; [|discriminate H].
  cbv zeta in H.
  destruct (pib_inv _ _ _ H) as (pl0 & _ & H4). cbv beta in H4.
  injection H4 as <- <- <-. exists YA. exact E3.
Qed.

Lemma part_inv dI dY fuel size M IP o :
  Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pi_ok o ->
  exists IT,
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
      = Spec.base_saturate.run_ok IT /\
    forall P, In P (po_parts o) ->
      exists t YT DO pl vs ncs YA,
        Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
          V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
          En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
          Spec.base_talg.empty_set_eq_dec Obj_eq_dec M YT YA
        = Spec.delta_inst.dl_ok DO
      /\ pp_delta P = DO /\ pp_en P = t
      /\ Spec.pi_inst.pi_null_choices V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
           Ty_eq_dec Att2_eq_dec t (Spec.delta_inst.dlo_pres DO) vs
           (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj pl) = pi_ok ncs
      /\ PELEMS t (dI fuel (pi_dec_collage IP (po_declared o)))
           (Spec.delta_inst.dlo_pres DO) IP IT pl
           (flat_map (fun a => map (fun ch => (a, ch)) ncs)
              (Spec.pi_inst.pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj
                 En1_eq_dec IT (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DO))))
         = pi_ok (pp_elems P).
Proof.
  unfold Spec.pi_inst.pi_inst.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HS.
  - cbn zeta. intro H. exists IT. split; [reflexivity|].
    unfold Spec.pi_inst.pi_of_tables in H.
    destruct (pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
    destruct (pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
    destruct (pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
    destruct (pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
    destruct (pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
    destruct (pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
    injection H6 as Ho. subst o. cbn [po_parts po_declared].
    intros P HP.
    destruct (pi_map_in _ _ _ Hparts P HP) as (tp & Htp & Hpo).
    destruct (pi_map_in _ _ _ Hpres tp Htp) as (t0 & _ & Hprep).
    destruct (pib_inv _ _ _ Hprep) as (pr & Hpr & Hpr2). cbv beta in Hpr2.
    injection Hpr2 as <-.
    destruct pr as [YT [DO pl]].
    destruct (prep_delta _ _ _ _ _ _ _ _ Hpr) as (YA & HD).
    unfold Spec.pi_inst.pi_part_of in Hpo. cbv beta zeta in Hpo. cbn [fst snd] in Hpo.
    destruct (pib_inv _ _ _ Hpo) as (ncs & Hncs & H7). cbv beta in H7.
    destruct (pib_inv _ _ _ H7) as (es & Hes & H8). cbv beta in H8.
    injection H8 as <-.
    cbn [pp_delta pp_en pp_elems].
    exists t0, YT, DO, pl, (match ovs with Some vs => vs | None => [] end), ncs, YA.
    repeat split; try assumption.
  - cbn. intro H. discriminate H.
Qed.

Lemma choices_lookup IT gs a :
  In a (Spec.pi_inst.pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT gs) ->
  (forall r en, In (r, en) gs -> fst r = en) ->
  forall r en, In (r, en) gs ->
    exists i, Spec.base_saturate.key_lookup (pi_row_eq_dec En1_eq_dec) r a = Some i
      /\ In i (Spec.base_saturate.sat_en En1_eq_dec IT en).
Proof.
  revert a. induction gs as [|[r0 e0] gs IH]; intros a Ha Hfst r en Hin.
  - destruct Hin.
  - cbn [Spec.pi_inst.pi_choices] in Ha.
    apply in_flat_map in Ha. destruct Ha as (i & Hi & Ha).
    apply in_map_iff in Ha. destruct Ha as (l & <- & Hl).
    cbn [Spec.base_saturate.key_lookup].
    destruct (pi_row_eq_dec En1_eq_dec r r0) as [E|N].
    + subst r0. exists i. split; [reflexivity|].
      pose proof (Hfst r e0 (or_introl eq_refl)) as E1.
      pose proof (Hfst r en Hin) as E2.
      rewrite <- E2, E1. exact Hi.
    + destruct Hin as [Hin|Hin].
      * injection Hin as <- _. contradiction.
      * destruct (IH l Hl (fun r1 en1 h => Hfst r1 en1 (or_intror h)) r en Hin)
          as (i' & Hk & Hi'). exists i'. split; assumption.
Qed.

Lemma gen_imgs_lookup IT a gens :
  PGI IT a = pi_ok gens ->
  forall r i, Spec.base_saturate.key_lookup (pi_row_eq_dec En1_eq_dec) r a = Some i ->
    exists u, Spec.base_saturate.sat_repr IT i = Some u
      /\ Spec.base_term_type.assoc_lookup (pi_row_eq_dec En1_eq_dec) r gens = Some u.
Proof.
  revert gens. induction a as [|[r0 i0] a IH]; intros gens H r i Hk.
  - cbn in Hk. discriminate Hk.
  - unfold Spec.pi_inst.pi_gen_imgs in H.
    destruct (pi_map_cons_inv _ _ _ _ H) as (b & bs' & -> & Fa & Fl).
    cbn [fst snd] in Fa.
    destruct (Spec.base_saturate.sat_repr IT i0) as [u0|] eqn:ER; [|discriminate Fa].
    injection Fa as <-.
    cbn [Spec.base_saturate.key_lookup] in Hk.
    cbn [Spec.base_term_type.assoc_lookup].
    destruct (pi_row_eq_dec En1_eq_dec r r0) as [E|N].
    + injection Hk as <-. exists u0. split; [exact ER | reflexivity].
    + exact (IH bs' Fl r i Hk).
Qed.

Lemma sat_en_nodup
  (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
          (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
  (fuel : nat) (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj) :
  Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
    = Spec.base_saturate.run_ok IT ->
  forall en, NoDup (Spec.base_saturate.sat_en En1_eq_dec IT en).
Proof.
  intros HS en.
  destruct (Proofs.base_saturate_correct.sat_x En1_eq_dec Fk1_eq_dec Gen_eq_dec
    (Spec.base_instance.inst_sch IP) (fun _ _ => True) (fun _ _ _ _ _ _ => I)
    dI fuel (Spec.base_collage.inst_collage IP) IT (fun _ _ _ => I) HS) as (ND & _ & _).
  unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of.
  rewrite map_map. exact (nodup_filter_fst _ _ ND).
Qed.

Lemma choices_nodup (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj) gs :
  (forall en, NoDup (Spec.base_saturate.sat_en En1_eq_dec IT en)) ->
  NoDup (Spec.pi_inst.pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT gs).
Proof.
  intro HN. induction gs as [|[r en] gs IH]; cbn [Spec.pi_inst.pi_choices].
  - constructor; [intro Hn; destruct Hn | constructor].
  - set (rest := Spec.pi_inst.pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT gs) in *.
    pose proof (nodup_flat_map_key (fun i : nat => i) (fun x => x)
      (fun l : list (delta_row En1 * nat) => match l with (_, i) :: _ => i | [] => 0 end)
      (fun i => map (fun l => (r, i) :: l) rest)
      (Spec.base_saturate.sat_en En1_eq_dec IT en)) as Hk.
    rewrite !map_id in Hk.
    apply Hk.
    + apply HN.
    + intros i _. rewrite map_id. apply nodup_map_inj; [|exact IH].
      intros x y E. injection E as E. exact E.
    + intros i b _ Hb. apply in_map_iff in Hb. destruct Hb as (l & <- & _). reflexivity.
Qed.

Lemma null_choices_nodup t D vs fs ncs :
  Spec.pi_inst.pi_null_choices V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Ty_eq_dec Att2_eq_dec t D vs fs = pi_ok ncs ->
  NoDup (map pi_nk ncs).
Proof.
  revert ncs. induction fs as [|g fs IH]; intros ncs H.
  - cbn [Spec.pi_inst.pi_null_choices] in H. inversion H; subst. cbn. constructor.
    + intro Hn; destruct Hn.
    + constructor.
  - cbn [Spec.pi_inst.pi_null_choices] in H.
    match type of H with
    | context [match ?x with Some _ => _ | None => _ end] => destruct x as [ty|] eqn:Ek
    end; [|discriminate H].
    destruct (pib_inv _ _ _ H) as (l & Hl & H1). cbv beta in H1.
    destruct (pib_inv _ _ _ H1) as (rest & HR & H2). cbv beta in H2.
    injection H2 as <-.
    specialize (IH rest HR).
    apply (nodup_flat_map_key (fun iv : nat * term V Ty Sym Fk1 Att1 Gen Sk Obj => fst iv)
      pi_nk (fun kk : list (talg_gen Empty_set Att2 * nat) =>
               match kk with (_, n) :: _ => n | [] => 0 end)).
    + rewrite pi_number_fst. apply seq_NoDup.
    + intros iv _. rewrite map_map.
      change (NoDup (map (fun c => (g, fst iv) :: pi_nk c) rest)).
      rewrite <- (map_map pi_nk (cons (g, fst iv))).
      apply nodup_map_inj; [|exact IH].
      intros x y E. injection E as E. exact E.
    + intros iv b _ Hb. apply in_map_iff in Hb. destruct Hb as (c & <- & _). reflexivity.
Qed.

Lemma elems_nodup t dp D IP IT pl cs es :
  PELEMS t dp D IP IT pl cs = pi_ok es ->
  NoDup (map (fun c => (fst c, pi_nk (snd c))) cs) ->
  NoDup (map (fun e => (pe_assign e, pe_nulls e)) es).
Proof.
  revert es. induction cs as [|[a ch] cs IH]; intros es H Hnd.
  - cbn [Spec.pi_inst.pi_elems] in H. inversion H; subst. constructor.
  - cbn [Spec.pi_inst.pi_elems] in H.
    destruct (pib_inv _ _ _ H) as (T & HC & H1). cbv beta in H1.
    destruct (pib_inv _ _ _ H1) as (k & HK & H2). cbv beta in H2.
    destruct (pib_inv _ _ _ H2) as (rest & HR & H3). cbv beta in H3.
    injection H3 as <-.
    cbn [map] in Hnd. inversion Hnd as [|? ? Hni Hnd']; subst.
    pose proof (IH rest HR Hnd') as IHr. clear IH.
    destruct k; [|exact IHr].
    cbn [map]. constructor; [|exact IHr].
    intro Hin. apply in_map_iff in Hin. destruct Hin as (e' & Ee & He').
    destruct (elems_inv _ _ _ _ _ _ _ _ HR e' He') as (a' & ch' & T' & Hin' & _ & _ & Ee').
    subst e'. cbn [pe_assign pe_nulls] in Ee. injection Ee as E1 E2.
    apply Hni. apply in_map_iff. exists (a', ch'). split; [|exact Hin'].
    cbn [fst snd]. unfold pi_nk. rewrite E1, E2. reflexivity.
Qed.

End PiP.

Arguments elems_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
  obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  Att2_eq_dec Gen_eq_dec Sk_eq_dec t dp D IP IT pl cs es} H e He.

Arguments choices_lookup {V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT gs a}
  Ha Hfst r en Hin.
Arguments gen_imgs_lookup {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
  En1_eq_dec IT a gens} H r i Hk.

(* ------------------------------------------------------------------ *)
(* pi_rows_pass_check                                                  *)
(* ------------------------------------------------------------------ *)

Lemma pi_rows_pass_check_proof : pi_rows_pass_check.
Proof.
  unfold pi_rows_pass_check.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P a
    H HP Ha.
  apply part_inv in H. destruct H as (IT & HS & Hp).
  destruct (Hp P HP) as (t & YT & DO & pl & vs & ncs & YA & HD & HPd & HPe & _ & HE).
  destruct (elems_inv HE a Ha) as (a' & ch & T & Hin & HC & HK & Ea).
  apply cand_inv in HC. destruct HC as (gens & sks & _ & ET).
  apply keep_ok in HK.
  subst a T. cbn [pe_tf]. rewrite HPd. cbn [Spec.base_transform.tf_src Spec.base_transform.tf_dst].
  repeat split. exact HK.
Qed.

(* ------------------------------------------------------------------ *)
(* pi_rows_gens_are_rows                                               *)
(* ------------------------------------------------------------------ *)

Lemma pi_rows_gens_are_rows_proof : pi_rows_gens_are_rows.
Proof.
  unfold pi_rows_gens_are_rows.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT0 o P a r en
    HS0 H HP Ha Hg.
  apply part_inv in H. destruct H as (IT & HS & Hp).
  rewrite HS0 in HS. injection HS as <-.
  destruct (Hp P HP) as (t & YT & DO & pl & vs & ncs & YA & HD & HPd & HPe & _ & HE).
  destruct (elems_inv HE a Ha) as (a' & ch & T & Hin & HC & HK & Ea).
  apply cand_inv in HC. destruct HC as (gens & sks & HG & ET).
  apply in_flat_map in Hin. destruct Hin as (a0 & Ha0 & Hin).
  apply in_map_iff in Hin. destruct Hin as (ch0 & Eq & _). injection Eq as <- <-.
  subst a T. cbn [pe_assign pe_tf].
  rewrite HPd in Hg.
  pose proof (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
    Spec.base_talg.empty_set_eq_dec Obj_eq_dec M YT YA DO HD) as (Hgens & _).
  rewrite Hgens in Hg. rewrite Hgens in Ha0.
  assert (Hfst : forall r1 en1, In (r1, en1) (Spec.delta_inst.dlo_rows DO) -> fst r1 = en1).
  { intros r1 en1 Hr1.
    pose proof (Proofs.delta_inst_valid.delta_inst_rows_proof V Ty Sym En1 Fk1 Att1
      En2 Fk2 Att2 unit Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec M YT YA DO r1 en1 HD) as Hrows.
    destruct (proj1 Hrows Hr1) as (_ & en2 & x & _ & _ & ->). reflexivity. }
  rewrite <- Hgens in Ha0. rewrite <- Hgens in Hg. rewrite <- Hgens in Hfst.
  destruct (choices_lookup Ha0 Hfst r en Hg) as (i & Hk & Hi).
  destruct (gen_imgs_lookup HG r i Hk) as (u & Hu & Hl).
  exists i, u. repeat split; try assumption.
Qed.

Arguments sat_en_nodup {V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec Fk1_eq_dec
  Gen_eq_dec dI fuel IP IT} HS en.
Arguments choices_nodup {V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT} gs HN.
Arguments null_choices_nodup {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
  Ty_eq_dec Att2_eq_dec t D vs fs ncs} H.
Arguments elems_nodup {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
  obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  Att2_eq_dec Gen_eq_dec Sk_eq_dec t dp D IP IT pl cs es} H Hnd.

(* ------------------------------------------------------------------ *)
(* pi_rows_distinct                                                    *)
(* ------------------------------------------------------------------ *)

Lemma pi_rows_distinct_proof : pi_rows_distinct.
Proof.
  unfold pi_rows_distinct.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P
    H HP.
  apply part_inv in H. destruct H as (IT & HS & Hp).
  destruct (Hp P HP) as (t & YT & DO & pl & vs & ncs & YA & HD & HPd & HPe & Hn & HE).
  apply (elems_nodup HE).
  apply (nodup_flat_map_key (fun a : list (delta_row En1 * nat) => a)
    (fun c => (fst c, pi_nk (snd c))) (fun x => fst x)).
  - rewrite map_id. exact (choices_nodup _ (sat_en_nodup HS)).
  - intros a _. rewrite map_map. cbn [fst snd].
    change (NoDup (map (fun ch => (a, pi_nk ch)) ncs)).
    rewrite <- (map_map pi_nk (pair a)).
    apply nodup_map_inj; [|exact (null_choices_nodup Hn)].
    intros x y E. injection E as E. exact E.
  - intros a b _ Hb. apply in_map_iff in Hb. destruct Hb as (ch & <- & _). reflexivity.
Qed.
