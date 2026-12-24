(* Proofs for piece pi-fk-target-sound (Spec: Spec/pi_fk_target_sound.v).
   Method: unfold pi_inst down to pi_fk_table, find the entry of row (t, j)
   (first match; parts may in principle repeat an entity, which is handled),
   read pi_fk_one's steps backwards (pi_map -> Forall2, pi_index, pi_nulls_agree),
   and read the elements of the part back from pi_elems. *)
From Stdlib Require Import List Lia PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.pi_inst Spec.pi_fk_target_sound.
From CqlCoq Require Spec.base_saturate Spec.base_decide Spec.base_transform
  Spec.delta_inst Spec.base_mapping.
From CqlCoq Require Import Proofs.pi_parts_by_prep.
Set Warnings "-register-all".

Lemma pft_pi_map_cons_inv
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
  (f : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B)
  (a : A) (l : list A) (bs : list B) :
  Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls f (a :: l)
    = pi_ok bs ->
  exists b bs', bs = b :: bs' /\ f a = pi_ok b
    /\ Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls f l
       = pi_ok bs'.
Proof.
  cbn [Spec.pi_inst.pi_map]. intro H.
  destruct (f a) as [b|w] eqn:Fa; [|discriminate H].
  destruct (Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls f l)
    as [bs'|w'] eqn:Fl; [|discriminate H].
  injection H as <-. exists b, bs'. repeat split; reflexivity.
Qed.

Lemma pft_forall2_in_l {A B : Type} (R : A -> B -> Prop) (l : list A) (m : list B) :
  Forall2 R l m -> forall a, In a l -> exists b, In b m /\ R a b.
Proof.
  intro H. induction H as [|a b l m Hr _ IH]; intros a0 Ha; [destruct Ha|].
  destruct Ha as [<-|Ha].
  - exists b. split; [left; reflexivity | exact Hr].
  - destruct (IH a0 Ha) as (b0 & Hb & Hr0). exists b0. split; [right; exact Hb | exact Hr0].
Qed.

Lemma pft_forall2_mono {A B : Type} (R S : A -> B -> Prop) (l : list A) (m : list B) :
  (forall a b, R a b -> S a b) -> Forall2 R l m -> Forall2 S l m.
Proof.
  intros H H1. induction H1 as [|a b l m Hr _ IH]; constructor; [exact (H _ _ Hr) | exact IH].
Qed.

Lemma pft_key_lookup_in :
  forall (K X : Type) (dec : forall x y : K, {x = y} + {x <> y})
         (k : K) (l : list (K * X)) (v : X),
    Spec.base_saturate.key_lookup dec k l = Some v -> In (k, v) l.
Proof.
  intros K X dec k l v. induction l as [| [k' v'] l IH]; intro H.
  - discriminate H.
  - cbn [Spec.base_saturate.key_lookup] in H. destruct (dec k k') as [<- | _].
    + injection H as <-. left. reflexivity.
    + right. exact (IH H).
Qed.

Lemma pft_key_lookup_app :
  forall (K X : Type) (dec : forall x y : K, {x = y} + {x <> y})
         (k : K) (l1 l2 : list (K * X)),
    Spec.base_saturate.key_lookup dec k (l1 ++ l2)
    = match Spec.base_saturate.key_lookup dec k l1 with
      | Some v => Some v
      | None => Spec.base_saturate.key_lookup dec k l2
      end.
Proof.
  intros K X dec k l1 l2. induction l1 as [| [k' v'] l1 IH].
  - reflexivity.
  - cbn [app Spec.base_saturate.key_lookup]. destruct (dec k k'); [reflexivity | exact IH].
Qed.

Lemma pft_assign_eqb_true (En1 : Type) (dec : forall x y : En1, {x = y} + {x <> y}) :
  forall a b, Spec.pi_inst.pi_assign_eqb En1 dec a b = true -> a = b.
Proof.
  induction a as [|[r i] a IH]; intros [|[s k] b] H; cbn [Spec.pi_inst.pi_assign_eqb] in H;
    try reflexivity; try discriminate H.
  destruct (Spec.pi_inst.pi_row_eq_dec dec r s) as [<-|]; [|discriminate H].
  destruct (Nat.eq_dec i k) as [<-|]; [|discriminate H].
  f_equal. f_equal. exact (IH _ H).
Qed.

Section Hlp.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
Local Abbreviation run := (pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
Local Abbreviation elem := (pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).

Lemma pft_nulls_agree_true
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
  (t : En2) (fk : Fk2) (dp : Spec.base_decide.built V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (beta : elem) (want : list (_ * _)) :
  Spec.pi_inst.pi_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Att2_eq_dec t fk dp beta want = pi_ok true ->
  forall g v, In (g, v) want ->
    exists w, Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                (pe_tf beta) g = Some w
      /\ Spec.base_decide.ask dp [] w v = Spec.base_decide.d_equal.
Proof.
  induction want as [|[g0 v0] want IH]; intros H g v Hin; [destruct Hin|].
  cbn [Spec.pi_inst.pi_nulls_agree] in H.
  destruct (Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
              (pe_tf beta) g0) as [w|] eqn:Hw; [|discriminate H].
  destruct (Spec.base_decide.ask dp [] w v0) eqn:Ha; try discriminate H.
  destruct Hin as [Hin|Hin].
  - injection Hin as <- <-. exists w. split; assumption.
  - exact (IH H g v Hin).
Qed.

Lemma pft_index_inv
  (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
  (t : En2) (fk : Fk2) (dp : Spec.base_decide.built V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  a want (es : list elem) (n m : nat) :
  Spec.pi_inst.pi_index V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    En1_eq_dec Att2_eq_dec t fk dp a want es n = pi_ok (Some m) ->
  n <= m /\ exists e, nth_error es (m - n) = Some e
    /\ a = pe_assign e
    /\ Spec.pi_inst.pi_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
         Att2_eq_dec t fk dp e want = pi_ok true.
Proof.
  revert n. induction es as [|e es IH]; intros n H; cbn [Spec.pi_inst.pi_index] in H.
  - discriminate H.
  - destruct (Spec.pi_inst.pi_assign_eqb En1 En1_eq_dec a (pe_assign e)) eqn:Hq.
    + apply pft_assign_eqb_true in Hq.
      destruct (Spec.pi_inst.pi_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
                  Obj Cls Att2_eq_dec t fk dp e want) as [b|w] eqn:Hn; cbn [Spec.pi_inst.pi_bind] in H;
        [|discriminate H].
      destruct b.
      * injection H as <-. split; [lia|]. exists e.
        rewrite Nat.sub_diag. cbn [nth_error]. repeat split; try reflexivity; assumption.
      * destruct (IH _ H) as [Hle (e' & Hn' & Ha' & Hn'')].
        split; [lia|]. exists e'. repeat split; try assumption.
        replace (m - n) with (S (m - S n)) by lia. exact Hn'.
    + destruct (IH _ H) as [Hle (e' & Hn' & Ha' & Hn'')].
      split; [lia|]. exists e'. repeat split; try assumption.
      replace (m - n) with (S (m - S n)) by lia. exact Hn'.
Qed.

(* One part's block of the table: row i numbered from n. *)
Lemma pft_row_block
  {E X Y : Type} (dec : forall x y : E * nat, {x = y} + {x <> y}) (e : E)
  (g : nat -> X -> run Y) (xs : list X) (n : nat) (lP : list ((E * nat) * Y)) :
  Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    (fun ja => Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                 (g (fst ja) (snd ja))
                 (fun fs => pi_ok ((e, fst ja), fs)))
    (Spec.pi_inst.pi_number n xs) = pi_ok lP ->
  (forall e' i, e' <> e -> Spec.base_saturate.key_lookup dec (e', i) lP = None)
  /\ (forall i x, nth_error xs i = Some x ->
        exists fs, g (n + i) x = pi_ok fs
                   /\ Spec.base_saturate.key_lookup dec (e, n + i) lP = Some fs).
Proof.
  revert n lP. induction xs as [| x0 xs IH]; intros n lP H.
  - cbn [Spec.pi_inst.pi_number Spec.pi_inst.pi_map] in H. injection H as <-.
    split.
    + intros. reflexivity.
    + intros i x Hx. destruct i; discriminate Hx.
  - cbn [Spec.pi_inst.pi_number] in H.
    destruct (pft_pi_map_cons_inv _ _ _ _ H) as (b & lP' & -> & Hb & Hl).
    destruct (pib_inv _ _ _ Hb) as (fs0 & Hg0 & Hb2).
    cbn beta in Hb2. injection Hb2 as <-. cbn [fst snd] in Hg0.
    destruct (IH (S n) lP' Hl) as [IH1 IH2].
    split.
    + intros e' i Hne. cbn [Spec.base_saturate.key_lookup].
      destruct (dec (e', i) (e, n)) as [Heq | _].
      * injection Heq as Heq _. contradiction.
      * apply IH1. exact Hne.
    + intros i x Hx. destruct i as [| i].
      * cbn [nth_error] in Hx. injection Hx as <-.
        replace (n + 0) with n by lia. exists fs0. split; [exact Hg0|].
        cbn [Spec.base_saturate.key_lookup].
        destruct (dec (e, n) (e, n)) as [_ | Hne]; [reflexivity | contradiction].
      * cbn [nth_error] in Hx.
        destruct (IH2 i x Hx) as (fs & Hg & Hk).
        replace (n + S i) with (S n + i) by lia.
        exists fs. split; [exact Hg|].
        cbn [Spec.base_saturate.key_lookup].
        destruct (dec (e, S n + i) (e, n)) as [Heq | _].
        -- injection Heq as Heq. lia.
        -- exact Hk.
Qed.

(* A whole table, parts found by first match on their entity. *)
Lemma pft_table_lookup
  {Pt E X Y : Type} (dec : forall x y : E * nat, {x = y} + {x <> y})
  (edec : forall x y : E, {x = y} + {x <> y})
  (en : Pt -> E) (elems : Pt -> list X)
  (g : Pt -> nat -> X -> run Y) (parts : list Pt) (ls : list (list ((E * nat) * Y))) :
  Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    (fun P => Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
       (fun ja => Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                    (g P (fst ja) (snd ja))
                    (fun fs => pi_ok ((en P, fst ja), fs)))
       (Spec.pi_inst.pi_number 0 (elems P))) parts = pi_ok ls ->
  forall t P j x,
    Spec.base_saturate.key_lookup edec t (map (fun q => (en q, q)) parts) = Some P ->
    nth_error (elems P) j = Some x ->
    exists fs, g P j x = pi_ok fs
      /\ Spec.base_saturate.key_lookup dec (t, j) (List.concat ls) = Some fs.
Proof.
  revert ls. induction parts as [| P0 parts IH]; intros ls H t P j x HP Hx.
  - discriminate HP.
  - destruct (pft_pi_map_cons_inv _ _ _ _ H) as (lP & ls' & -> & H0 & Hr).
    destruct (pft_row_block dec (en P0) (g P0) (elems P0) 0 lP H0) as [B1 B2].
    cbn [List.concat]. rewrite pft_key_lookup_app.
    cbn [map Spec.base_saturate.key_lookup] in HP.
    destruct (edec t (en P0)) as [Ht|Ht].
    + injection HP as <-. subst t.
      destruct (B2 j x Hx) as (fs & Hg & Hk). cbn [Nat.add] in Hg, Hk.
      exists fs. rewrite Hk. split; [exact Hg | reflexivity].
    + rewrite (B1 t j Ht). exact (IH ls' Hr t P j x HP Hx).
Qed.
End Hlp.

Section Elems.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
Context (java_tys : list (Ty * Cls))
  (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
  (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
  (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
  (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
  (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
  (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
  (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
  (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}).

Lemma pft_elems_inv t dp D IP IT pl cs es e :
  Spec.pi_inst.pi_elems V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec t dp D IP IT pl cs = pi_ok es ->
  In e es ->
  exists a ch gens sks,
    Spec.pi_inst.pi_gen_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls IT a
      = pi_ok gens
    /\ Spec.pi_inst.pi_apply_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
         En1_eq_dec Att2_eq_dec t D IP gens ch pl [] = pi_ok sks
    /\ e = Spec.pi_inst.mk_pi_elem a (map (fun p => (fst p, fst (snd p))) ch)
             (Spec.base_transform.Build_transform D IP gens sks).
Proof.
  revert es. induction cs as [|[a ch] cs IH]; intros es H Hin.
  - cbn [Spec.pi_inst.pi_elems] in H. injection H as <-. destruct Hin.
  - cbn [Spec.pi_inst.pi_elems] in H.
    destruct (pib_inv _ _ _ H) as (T & HT & H1). cbv beta in H1.
    destruct (pib_inv _ _ _ H1) as (keep & _ & H2). cbv beta in H2.
    destruct (pib_inv _ _ _ H2) as (rest & Hrest & H3). cbv beta in H3.
    injection H3 as <-.
    assert (Hcand : exists gens sks,
      Spec.pi_inst.pi_gen_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls IT a
        = pi_ok gens
      /\ Spec.pi_inst.pi_apply_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
           En1_eq_dec Att2_eq_dec t D IP gens ch pl [] = pi_ok sks
      /\ T = Spec.base_transform.Build_transform D IP gens sks).
    { unfold Spec.pi_inst.pi_candidate in HT.
      destruct (pib_inv _ _ _ HT) as (gens & Hg & HT1). cbv beta in HT1.
      destruct (pib_inv _ _ _ HT1) as (sks & Hs & HT2). cbv beta in HT2.
      injection HT2 as <-. exists gens, sks. repeat split; assumption. }
    destruct keep.
    + destruct Hin as [<-|Hin].
      * destruct Hcand as (gens & sks & Hg & Hs & ->).
        exists a, ch, gens, sks. repeat split; assumption.
      * exact (IH _ Hrest Hin).
    + exact (IH _ Hrest Hin).
Qed.
End Elems.

Theorem pi_fk_target_sound_proof : Spec.pi_fk_target_sound.pi_fk_target_sound.
Proof.
  unfold Spec.pi_fk_target_sound.pi_fk_target_sound.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o
    t j P alpha l fk t' j' HS Hpi HP Halpha Hl Hfk.
  unfold Spec.pi_inst.pi_inst in Hpi. rewrite HS in Hpi. cbv iota in Hpi.
  unfold Spec.pi_inst.pi_of_tables in Hpi.
  destruct (pib_inv _ _ _ Hpi) as (pres & Hpres & H1). cbv beta in H1.
  destruct (pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
  destruct (pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
  destruct (pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
  destruct (pib_inv _ _ _ H4) as (fks & Hfks & H5). cbv beta zeta in H5.
  destruct (pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
  injection H6 as Ho. subst o.
  cbn [Spec.pi_inst.po_parts Spec.pi_inst.po_fks Spec.pi_inst.po_declared] in HP, Hl |- *.
  cbv zeta.
  set (dp := dI fuel (Spec.pi_inst.pi_dec_collage IP js)).
  (* the entry of row (t, j) in po_fks *)
  assert (Hen : Spec.pi_inst.pp_en P = t).
  { apply pft_key_lookup_in in HP. apply in_map_iff in HP.
    destruct HP as (q & Hq & _). injection Hq as Hq1 Hq2. subst P. exact Hq1. }
  unfold Spec.pi_inst.pi_fk_table in Hfks.
  destruct (pib_inv _ _ _ Hfks) as (lsf & Hlsf & Hf2). cbv beta in Hf2.
  injection Hf2 as Hf2. subst fks.
  destruct (pft_table_lookup (E := En2) (Spec.delta_inst.delta_row_eq_dec En2_eq_dec)
              En2_eq_dec Spec.pi_inst.pp_en Spec.pi_inst.pp_elems
              (fun P i x =>
                 Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                   (Spec.pi_inst.pi_fk_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                      En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec dp parts P i x)
                   (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec
                      (Spec.base_mapping.map_dst M) (Spec.pi_inst.pp_en P)))
              parts lsf Hlsf t P j alpha HP Halpha) as (fs & Hfs & Hkf).
  pose proof (eq_trans (eq_sym Hkf) Hl) as Hfl. injection Hfl as Hfl. subst fs.
  rewrite Hen in Hfs. cbv beta in Hfs.
  apply pi_map_forall2 in Hfs.
  apply pft_key_lookup_in in Hfk.
  destruct (forall2_in_r _ _ _ Hfs _ Hfk) as ([fk0 t0] & Hinp & Hp).
  cbn [fst snd] in Hp.
  unfold Spec.pi_inst.pi_fk_one in Hp. cbv beta zeta in Hp. cbn [fst snd] in Hp.
  destruct (Spec.base_saturate.key_lookup En2_eq_dec t0
              (map (fun q => (Spec.pi_inst.pp_en q, q)) parts)) as [P'|] eqn:HP';
    [|discriminate Hp].
  destruct (pib_inv _ _ _ Hp) as (a & Ha & Hp1). cbv beta in Hp1.
  destruct (pib_inv _ _ _ Hp1) as (want & Hw & Hp2). cbv beta in Hp2.
  destruct (pib_inv _ _ _ Hp2) as (oj & Hidx & Hp3). cbv beta in Hp3.
  destruct oj as [j0|]; [|discriminate Hp3].
  injection Hp3 as Hfk0 Ht0 Hj0. subst fk0 t0 j0.
  destruct (pft_index_inv _ _ _ _ _ _ _ _ _ _ Hidx) as [_ (beta & Hnth & Hab & Hagree)].
  rewrite Nat.sub_0_r in Hnth.
  apply pi_map_forall2 in Ha. apply pi_map_forall2 in Hw.
  (* beta, read back from pi_elems *)
  assert (HPin : In P' parts).
  { apply pft_key_lookup_in in HP'. apply in_map_iff in HP'.
    destruct HP' as (q & Hq & Hqin). injection Hq as Hq1 Hq2. subst P'. exact Hqin. }
  assert (HPen : Spec.pi_inst.pp_en P' = t').
  { apply pft_key_lookup_in in HP'. apply in_map_iff in HP'.
    destruct HP' as (q & Hq & Hqin). injection Hq as Hq1 Hq2. subst P'. exact Hq1. }
  assert (Hc : exists gens ch sks,
    Spec.pi_inst.pi_gen_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls IT
      (Spec.pi_inst.pe_assign beta) = pi_ok gens
    /\ Spec.pi_inst.pi_apply_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
         En1_eq_dec Att2_eq_dec t'
         (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P')) IP gens ch
         (Spec.pi_inst.pp_plan P') [] = pi_ok sks
    /\ Spec.pi_inst.pe_tf beta
       = Spec.base_transform.Build_transform
           (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P')) IP gens sks
    /\ Spec.pi_inst.pe_nulls beta = map (fun p => (fst p, fst (snd p))) ch).
  { apply pi_map_forall2 in Hparts.
    destruct (forall2_in_r _ _ _ Hparts _ HPin) as (tp & _ & Htp).
    unfold Spec.pi_inst.pi_part_of in Htp. cbv beta zeta in Htp.
    destruct (pib_inv _ _ _ Htp) as (ncs & _ & Hn). cbv beta zeta in Hn.
    destruct (pib_inv _ _ _ Hn) as (es & Hes & He). cbv beta zeta in He.
    injection He as <-.
    cbn [Spec.pi_inst.pp_elems Spec.pi_inst.pp_delta Spec.pi_inst.pp_plan
         Spec.pi_inst.pp_en] in Hnth, HPen |- *.
    apply nth_error_In in Hnth.
    destruct (pft_elems_inv java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec _ _ _ _ _ _ _ _ _
                Hes Hnth) as (a0 & ch & gens & sks & Hg & Hs & Hb).
    rewrite <- HPen. rewrite Hb. cbn [Spec.pi_inst.pe_assign Spec.pi_inst.pe_tf
      Spec.pi_inst.pe_nulls].
    exists gens, ch, sks. repeat split; assumption. }
  destruct Hc as (gens & ch & sks & Hg & Hs & Htf & Hnl).
  split.
  - (* (1) *)
    exact Hinp.
  - exists P', beta.
    split; [exact HP'|].
    split; [exact Hnth|].
    split.
    + (* (a) *)
      rewrite <- Hab.
      refine (pft_forall2_mono _ _ _ _ _ Ha).
      intros gp r Hr. cbv beta zeta in Hr.
      destruct (pib_inv _ _ _ Hr) as (x & Hx & Hm). cbv beta in Hm.
      destruct (Spec.base_saturate.key_lookup (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                  (fst (fst gp), x) (Spec.pi_inst.pe_assign alpha)) as [i|] eqn:Hk;
        [|discriminate Hm].
      injection Hm as <-. cbn [fst snd]. split; [reflexivity|].
      exists x. split; [exact Hx | exact Hk].
    + split.
      * (* (b) *)
        intros x' att Hin.
        destruct (pft_forall2_in_l _ _ _ Hw _ Hin) as (r & Hrin & Hr).
        cbv iota beta in Hr.
        destruct (pib_inv _ _ _ Hr) as (x & Hx & Hm). cbv beta in Hm.
        destruct (Spec.base_transform.tf_sk_img
                    (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                    (Spec.pi_inst.pe_tf alpha) (inr (x, att))) as [v|] eqn:Hv;
          [|discriminate Hm].
        injection Hm as <-.
        destruct (pft_nulls_agree_true _ _ _ _ _ _ Hagree _ _ Hrin) as (w & Hw1 & Hw2).
        exists x, v, w. repeat split; assumption.
      * exists gens, ch, sks. repeat split; assumption.
Qed.
