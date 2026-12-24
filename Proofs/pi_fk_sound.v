(* Proofs for pi_fk_sound (piece pi-fk-sound).

   pi_fk_sound is not proved in this folder: pi_fk_sound_proof is absent.
   What is proved here (Qed, closed):
     - pfs_ytab_eq_paths_proof (U1), via Proofs/pi_fk_sound_u1.v u1_core:
       the path equation, as an axiom of y(t)'s collage substituted at
       the generator, makes ks1(gen) = ks2(gen) provable in y(t);
       sat_presents puts both in one row; sat_nf along rep's path p
       then agrees.
     - pi_fk_sound_from_parts: pfs_enum_all -> pi_fk_path_comp ->
       pfs_ytab_eq_paths -> pfs_obs_case -> pi_fk_sound
       (pi_fk_sound_from is the same).
     - pi_fk_sound_from_obs: pfs_enum_all -> pi_fk_path_comp ->
       pfs_obs_case -> pi_fk_sound (U1 discharged).
       So the path-equation case is done, given pi_fk_path_comp.
     - pfs_eval_var_hit, pfs_eval_var_miss, pfs_eval_obj,
       key_lookup_nodup_hit, pfs_eval_fk_hit, pfs_eval_att_hit: the
       one-step unfoldings of pfs_eval on a variable and a constant.
     - pfs_key_lookup_app, pfs_key_lookup_in, pfs_row_block,
       pfs_table_lookup, pfs_inst_tables, pfs_row_entries.
       pfs_row_entries is the entry point: a row (t,j) found by pu_row has
       a part P with pp_en P = t, its element alpha, and its po_fks /
       po_atts entries, which are exactly pi_map (pi_fk_one... P j alpha)
       (fks_from.. t) and pi_map (pi_att_one... P j alpha) (atts_from.. t).
   Open questions (hypotheses of pi_fk_sound_from_obs):
     - pfs_obs_case (OBS): the observation-equation half. Its route, and
       where pfl_inhab_I / pfl_inhab_D enter, is in the comment above
       pfs_obs_case.
     - Spec.pi_fk_path_comp.pi_fk_path_comp: not proved here; reduced to
       pfc_inhab_all in Proofs/pi_fk_path_comp.v.
     - pfs_enum_all: see the comment above it.
   The observation equations need two facts no stated lemma gives:
   D(y(t))'s presentation proves the translated equations of y(t), and a
   transform passing the check respects all provable equations (extend
   tf_eqs_check_sound from listed equations to provable ones), plus
   monotonicity of provability when adding declared values (dp theory to
   the pu_eqI theory of pu_val_same).
   No Admitted, no Axiom, no Parameter, no Section Variable. Closed by Qed only. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.pi_fk_sound.
From CqlCoq Require Spec.pi_universal Spec.pi_inst Spec.base_term Spec.base_schema Spec.base_saturate.
From CqlCoq Require Proofs.pi_inst.
From CqlCoq Require Spec.pi_fk_path_comp Spec.base_schema_check Spec.base_term_type
  Spec.base_transform Spec.base_mapping Spec.base_decide Spec.base_collage Spec.base_instance.
From CqlCoq Require Proofs.pi_fk_sound_path Proofs.pi_fk_sound_uniq Proofs.pi_fk_sound_u1
  Proofs.pi_fk_path_comp_want.
From Stdlib Require Import Lia.

(* Helper 1: a variable equal to the bound variable gives the row. *)
Lemma pfs_eval_var_hit :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (x : V) (r : En2 * nat),
    pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x r
      (@Spec.base_term.t_var V Ty Sym Fk2 Att2 Empty_set Empty_set Obj x)
    = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r).
Proof.
  intros. cbn [pfs_eval].
  destruct (V_eq_dec x x) as [_ | Hne]; [reflexivity | contradiction].
Qed.

(* Helper 2: a variable other than the bound one gives the variable error. *)
Lemma pfs_eval_var_miss :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (x v : V) (r : En2 * nat),
    v <> x ->
    pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x r
      (@Spec.base_term.t_var V Ty Sym Fk2 Att2 Empty_set Empty_set Obj v)
    = Spec.pi_universal.pu_fail (Spec.pi_universal.pus_variable v).
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x v r Hne.
  cbn [pfs_eval].
  destruct (V_eq_dec v x) as [Heq | _]; [contradiction | reflexivity].
Qed.

(* Helper 3: an external constant evaluates to itself, as a term of I. *)
Lemma pfs_eval_obj :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (x : V) (r : En2 * nat) (c : Obj) (ty : Ty),
    pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x r
      (@Spec.base_term.t_obj V Ty Sym Fk2 Att2 Empty_set Empty_set Obj c ty)
    = Spec.pi_universal.pu_ok
        (Spec.pi_universal.pv_tm (@Spec.base_term.t_obj V Ty Sym Fk1 Att1 Gen Sk Obj c ty)).
Proof.
  intros. cbn [pfs_eval].
  reflexivity.
Qed.

(* Helper 4: first-match lookup on a list with distinct keys finds the entry. *)
Lemma key_lookup_nodup_hit :
  forall (K X : Type) (dec : forall x y : K, {x = y} + {x <> y})
         (l : list (K * X)) (k : K) (v : X),
    NoDup (map fst l) -> In (k, v) l ->
    Spec.base_saturate.key_lookup dec k l = Some v.
Proof.
  intros K X dec l. induction l as [| [k' v'] l IH]; intros k v Hnd Hin.
  - destruct Hin.
  - cbn [Spec.base_saturate.key_lookup]. destruct (dec k k') as [Heq | Hne].
    + subst k'. destruct Hin as [Hin | Hin].
      * inversion Hin; reflexivity.
      * exfalso. inversion Hnd as [| ? ? Hnotin _]; subst.
        apply Hnotin. apply in_map_iff. exists (k, v). split; [reflexivity | exact Hin].
    + destruct Hin as [Hin | Hin].
      * inversion Hin; subst. contradiction.
      * inversion Hnd; subst. apply IH; assumption.
Qed.

(* Helper 5: a foreign key applied to a term that evaluates to a row reads po_fks. *)
Lemma pfs_eval_fk_hit :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (x : V) (r r0 r' : En2 * nat) (fk : Fk2)
         (a : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj)
         (l : list (Fk2 * (En2 * nat))),
    pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x r a
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r0) ->
    Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec) r0
      (Spec.pi_inst.po_fks o) = Some l ->
    Spec.base_saturate.key_lookup Fk2_eq_dec fk l = Some r' ->
    pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x r
      (@Spec.base_term.t_fk V Ty Sym Fk2 Att2 Empty_set Empty_set Obj fk a)
    = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r').
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x r r0 r' fk a l Ha Hl Hf.
  cbn [pfs_eval]. rewrite Ha, Hl, Hf. reflexivity.
Qed.

(* Helper 6: an attribute applied to a term that evaluates to a row reads po_atts. *)
Lemma pfs_eval_att_hit :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (x : V) (r r0 : En2 * nat) (att : Att2)
         (a : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj)
         (l : list (Att2 * Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
         (w : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x r a
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r0) ->
    Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec) r0
      (Spec.pi_inst.po_atts o) = Some l ->
    Spec.base_saturate.key_lookup Att2_eq_dec att l = Some w ->
    pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x r
      (@Spec.base_term.t_att V Ty Sym Fk2 Att2 Empty_set Empty_set Obj att a)
    = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm w).
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x r r0 att a l w Ha Hl Hw.
  cbn [pfs_eval]. rewrite Ha, Hl, Hw. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Reading the tables po_fks and po_atts.                            *)
(* ------------------------------------------------------------------ *)

(* First match on an appended list. *)
Lemma pfs_key_lookup_app :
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

(* A first-match hit is an entry of the list. *)
Lemma pfs_key_lookup_in :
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

(* One part's block of a table (pi_fk_table / pi_att_table): the rows
   numbered from n, each with the entries g gives it. *)
Lemma pfs_row_block :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (E X Y : Type) (dec : forall x y : E * nat, {x = y} + {x <> y})
         (e : E)
         (g : nat -> X -> Spec.pi_inst.pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Y)
         (xs : list X) (n : nat) (lP : list ((E * nat) * Y)),
    Spec.pi_inst.pi_map
      (fun ja => Spec.pi_inst.pi_bind (g (fst ja) (snd ja))
                   (fun fs => Spec.pi_inst.pi_ok ((e, fst ja), fs)))
      (Spec.pi_inst.pi_number n xs) = Spec.pi_inst.pi_ok lP ->
    (forall e' i, e' <> e -> Spec.base_saturate.key_lookup dec (e', i) lP = None)
    /\ (forall i x, nth_error xs i = Some x ->
          exists fs, g (n + i) x = Spec.pi_inst.pi_ok fs
                     /\ Spec.base_saturate.key_lookup dec (e, n + i) lP = Some fs).
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls E X Y dec e g xs.
  induction xs as [| x0 xs IH]; intros n lP H.
  - cbn [Spec.pi_inst.pi_number Spec.pi_inst.pi_map] in H. injection H as <-.
    split.
    + intros. reflexivity.
    + intros i x Hx. destruct i; discriminate Hx.
  - cbn [Spec.pi_inst.pi_number] in H.
    destruct (Proofs.pi_inst.pi_map_cons_inv _ _ _ _ H) as (b & lP' & -> & Hb & Hl).
    destruct (Proofs.pi_inst.pib_inv _ _ _ Hb) as (fs0 & Hg0 & Hb2).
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

(* A whole table: parts with distinct entities, rows numbered from 0 in
   each part; row j of part P is found by first match at (en P, j). *)
Lemma pfs_table_lookup :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (Pt E X Y : Type) (dec : forall x y : E * nat, {x = y} + {x <> y})
         (en : Pt -> E) (elems : Pt -> list X)
         (g : Pt -> nat -> X -> Spec.pi_inst.pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Y)
         (parts : list Pt) (ls : list (list ((E * nat) * Y))),
    Spec.pi_inst.pi_map
      (fun P => Spec.pi_inst.pi_map
         (fun ja => Spec.pi_inst.pi_bind (g P (fst ja) (snd ja))
                      (fun fs => Spec.pi_inst.pi_ok ((en P, fst ja), fs)))
         (Spec.pi_inst.pi_number 0 (elems P))) parts = Spec.pi_inst.pi_ok ls ->
    NoDup (map en parts) ->
    forall P j x, In P parts -> nth_error (elems P) j = Some x ->
      exists fs, g P j x = Spec.pi_inst.pi_ok fs
                 /\ Spec.base_saturate.key_lookup dec (en P, j) (List.concat ls) = Some fs.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Pt E X Y dec en elems g parts.
  induction parts as [| P0 parts IH]; intros ls H Hnd P j x HP Hx.
  - destruct HP.
  - destruct (Proofs.pi_inst.pi_map_cons_inv _ _ _ _ H) as (lP & ls' & -> & H0 & Hr).
    destruct (pfs_row_block _ _ _ _ _ _ _ _ _ _ _ _ _ E X Y dec (en P0) (g P0)
                (elems P0) 0 lP H0) as [B1 B2].
    cbn [List.concat]. rewrite pfs_key_lookup_app.
    cbn [map] in Hnd. inversion Hnd as [| ? ? Hnotin Hnd']; subst.
    destruct HP as [<- | HP].
    + destruct (B2 j x Hx) as (fs & Hg & Hk). cbn [Nat.add] in Hg, Hk.
      exists fs. rewrite Hk. split; [exact Hg | reflexivity].
    + rewrite B1.
      * exact (IH ls' Hr Hnd' P j x HP Hx).
      * intro Heq. apply Hnotin. rewrite <- Heq. apply in_map. exact HP.
Qed.

(* A finished Pi: its two tables are pi_fk_table and pi_att_table of
   its parts, with the decider built on I's collage with the declared
   values. *)
Lemma pfs_inst_tables :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = Spec.pi_inst.pi_ok o ->
    Spec.pi_inst.pi_fk_table V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (dI fuel (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)))
      M (Spec.pi_inst.po_parts o) = Spec.pi_inst.pi_ok (Spec.pi_inst.po_fks o)
    /\ Spec.pi_inst.pi_att_table V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
         En2_eq_dec Fk2_eq_dec Att2_eq_dec M (Spec.pi_inst.po_parts o)
       = Spec.pi_inst.pi_ok (Spec.pi_inst.po_atts o).
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o.
  unfold Spec.pi_inst.pi_inst.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HS.
  - cbn zeta. intro H.
    unfold Spec.pi_inst.pi_of_tables in H.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H4) as (fks & Hfks & H5). cbv beta zeta in H5.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H5) as (atts & Hatts & H6). cbv beta zeta in H6.
    injection H6 as Ho. subst o. cbn [Spec.pi_inst.po_parts Spec.pi_inst.po_declared
      Spec.pi_inst.po_fks Spec.pi_inst.po_atts].
    split; assumption.
  - cbn. intro H. discriminate H.
Qed.

(* Row (t, j) of a finished Pi: its part, and its entries in po_fks and
   po_atts, which are what pi_fk_one / pi_att_one give it. *)
Lemma pfs_row_entries :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (t : En2) (j : nat)
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj),
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = Spec.pi_inst.pi_ok o ->
    NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
    exists P fs vs,
      In P (Spec.pi_inst.po_parts o) /\ Spec.pi_inst.pp_en P = t
      /\ nth_error (Spec.pi_inst.pp_elems P) j = Some alpha
      /\ Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec) (t, j)
           (Spec.pi_inst.po_fks o) = Some fs
      /\ Spec.pi_inst.pi_map
           (Spec.pi_inst.pi_fk_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              (dI fuel (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)))
              (Spec.pi_inst.po_parts o) P j alpha)
           (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t)
         = Spec.pi_inst.pi_ok fs
      /\ Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec) (t, j)
           (Spec.pi_inst.po_atts o) = Some vs
      /\ Spec.pi_inst.pi_map
           (Spec.pi_inst.pi_att_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Fk2_eq_dec Att2_eq_dec P j alpha)
           (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec (Spec.base_mapping.map_dst M) t)
         = Spec.pi_inst.pi_ok vs.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t j alpha Hpi Hnd Hrow.
  pose proof (Proofs.pi_inst.pi_parts_are_entities_proof _ _ _ _ _ _ _ _ _ _ _ _ _
                java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o Hpi) as Hens.
  assert (Hnd' : NoDup (map Spec.pi_inst.pp_en (Spec.pi_inst.po_parts o))).
  { rewrite Hens. exact Hnd. }
  unfold Spec.pi_universal.pu_row, Spec.pi_universal.pu_part in Hrow. cbn [fst snd] in Hrow.
  destruct (Spec.base_saturate.key_lookup En2_eq_dec t
              (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o)))
    as [P|] eqn:HP; [|discriminate Hrow].
  apply pfs_key_lookup_in in HP. apply in_map_iff in HP.
  destruct HP as (q & Hq & HinP). injection Hq as Hen HqP. subst P.
  destruct (pfs_inst_tables _ _ _ _ _ _ _ _ _ _ _ _ _
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o Hpi) as [Hf Ha].
  unfold Spec.pi_inst.pi_fk_table in Hf.
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hf) as (lsf & Hlsf & Hf2). cbv beta in Hf2.
  injection Hf2 as Hf2.
  unfold Spec.pi_inst.pi_att_table in Ha.
  destruct (Proofs.pi_inst.pib_inv _ _ _ Ha) as (lsa & Hlsa & Ha2). cbv beta in Ha2.
  injection Ha2 as Ha2.
  destruct (pfs_table_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
              Spec.pi_inst.pp_en Spec.pi_inst.pp_elems
              (fun P i x =>
                 Spec.pi_inst.pi_map
                   (Spec.pi_inst.pi_fk_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                      En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                      (dI fuel (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)))
                      (Spec.pi_inst.po_parts o) P i x)
                   (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec
                      (Spec.base_mapping.map_dst M) (Spec.pi_inst.pp_en P)))
              _ _ Hlsf Hnd' q j alpha HinP Hrow) as (fs & Hfs & Hkf).
  destruct (pfs_table_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
              Spec.pi_inst.pp_en Spec.pi_inst.pp_elems
              (fun P i x =>
                 Spec.pi_inst.pi_map
                   (Spec.pi_inst.pi_att_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                      Fk2_eq_dec Att2_eq_dec P i x)
                   (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec
                      (Spec.base_mapping.map_dst M) (Spec.pi_inst.pp_en P)))
              _ _ Hlsa Hnd' q j alpha HinP Hrow) as (vs & Hvs & Hka).
  rewrite Hen in Hkf, Hka, Hfs, Hvs.
  exists q, fs, vs. rewrite <- Hf2, <- Ha2.
  repeat split; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The reduction.                                                    *)
(* ------------------------------------------------------------------ *)

(* (U1). Two paths of one path equation of T, both leading from t
   to t', send every row of y(t') to the same row of y(t)'s tables.
   The two shifted representatives are provably equal in y(t) (the
   equation, under the context of the representative), and talg_nf on
   y(t)'s saturated tables respects provable equality
   (saturate_correct). Proved below as pfs_ytab_eq_paths_proof. *)
Definition pfs_ytab_eq_paths : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (fk_var : V)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (t : En2) (j : nat)
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
         (e : Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj),
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
    In e (Spec.base_schema.sch_eqs (Spec.base_mapping.map_dst M)) ->
    Spec.base_schema.sch_eq_en e = t ->
    forall (ks1 ks2 : list Fk2) (t' : En2)
           (P P' : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec (Spec.base_schema.sch_eq_var e)
      (Spec.base_schema.sch_eq_lhs e) = Some ks1 ->
    Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec (Spec.base_schema.sch_eq_var e)
      (Spec.base_schema.sch_eq_rhs e) = Some ks2 ->
    Spec.pi_fk_path_comp.pfc_path_end En2_eq_dec Fk2_eq_dec
      (Spec.base_mapping.map_dst M) t ks1 = Some t' ->
    Spec.pi_fk_path_comp.pfc_path_end En2_eq_dec Fk2_eq_dec
      (Spec.base_mapping.map_dst M) t ks2 = Some t' ->
    Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
    Spec.pi_universal.pu_part En2_eq_dec o t' = Some P' ->
    forall xn,
      Spec.pi_fk_path_comp.pfc_path_row Fk2_eq_dec P P' ks1 xn
      = Spec.pi_fk_path_comp.pfc_path_row Fk2_eq_dec P P' ks2 xn.

(* OPEN (OBS). The theorem for observation equations (both sides of a
   type). Route (not yet in Coq), at row alpha of part
   P (entity t), y(t)'s generator row xg:
     1. Evaluation: for a type-sorted side u, pfs_eval succeeds with a
        term a; each attribute leaf att(ks(x)) reads po_atts at the row
        beta that pi_fk_path_comp gives for ks, i.e. pi_att_one: the
        image IMG beta (inr (xg', att)), xg' y(t')'s generator row.
     2. pfl_agree_path (Proofs/pi_fk_path_comp_long.v): that image is
        EQI-equal to IMG alpha (inr (x, att)), x the row of ks(gen) in
        y(t). NEEDS pfl_fixed_step (proved from faithful + pfl_inhab_D
        + pfl_inhab_I, pfl_fixed_step_proof) and pfl_inhab_I.
     3. Congruence of EQI over typeside symbols, so a is EQI-equal to
        tf_apply alpha (delta_embed (trans_x (lhs[gen]))). Each
        argument's equality is in a theory with only that argument's
        values declared; moving to the whole term's theory is
        monotone (declare_monotone), no inhabitation needed.
     4. Proofs.delta_pres_obs_eqs gives the two translated sides
        provably equal in D = dlo_pres (pp_delta P) ([] declared);
        pi_kept_preserves_eqI_proof sends this to I, but with
        po_declared ++ ppf_d_values D declared. Dropping ppf_d_values
        NEEDS pfl_inhab_I (as pfl_eqI_trans does).
     5. Chain eval(lhs) ~ alpha(L) ~ alpha(R) ~ eval(rhs): each link is
        EQI in a theory with its own two terms' values declared;
        pu_eq_with_trans_proof gives the chain with the middle terms'
        values declared, and dropping them NEEDS pfl_inhab_I
        (declare_conservative_inhabited_th_with_proof).
   So OBS needs pfl_inhab_I at steps 2, 4, 5 and pfl_inhab_D through
   step 2's pfl_fixed_step, the same premises pi_fk_path_comp waits on.
   They are avoidable only if EQI were transitive outright, which fails
   in many-sorted equational logic when a middle term's value is the
   only closed term of its type. *)
Definition pfs_obs_case : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (fk_var : V)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (t : En2) (j : nat)
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
         (e : Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj),
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
    In e (Spec.base_schema.sch_eqs (Spec.base_mapping.map_dst M)) ->
    Spec.base_schema.sch_eq_en e = t ->
    (exists ty,
       Spec.base_schema_check.sch_has_sort java_tys obj_test
         (Spec.base_mapping.map_dst M) e (Spec.base_schema.sch_eq_lhs e)
         (Spec.base_term_type.s_ty ty)
       /\ Spec.base_schema_check.sch_has_sort java_tys obj_test
            (Spec.base_mapping.map_dst M) e (Spec.base_schema.sch_eq_rhs e)
            (Spec.base_term_type.s_ty ty)) ->
    exists a b,
      pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o
        (Spec.base_schema.sch_eq_var e) (t, j)
        (Spec.base_schema.sch_eq_lhs e) = Spec.pi_universal.pu_ok a
      /\ pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o
           (Spec.base_schema.sch_eq_var e) (t, j)
           (Spec.base_schema.sch_eq_rhs e) = Spec.pi_universal.pu_ok b
      /\ Spec.pi_universal.pu_val_same java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           IP o a b.

(* U1, proved: from Proofs/pi_fk_sound_u1.v, u1_core. *)
Lemma pfs_ytab_eq_paths_proof : pfs_ytab_eq_paths.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size
    M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen ks1 ks2 t' P P' Hf1 Hf2 He1 He2
    HP HP' xn.
  pose proof Hset as Hset'.
  destruct Hset' as (_ & Hwf2 & _ & _ & _ & _ & _ & _ & HdY & Hpi).
  destruct Hwf2 as (_ & _ & _ & _ & _ & Heqs).
  destruct (Heqs e Hin) as (Hent & _).
  rewrite Hen in Hent.
  pose proof (Proofs.pi_fk_path_comp_want.pfw_dY_right V Ty Sym En2 Fk2 Att2 Obj Cls
              java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec dY fuel HdY) as Hans.
  destruct (Proofs.pi_fk_path_comp_want.pfw_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpi HP)
    as (_ & HT & _).
  destruct (Proofs.pi_fk_path_comp_want.pfw_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t' P' Hpi HP')
    as (_ & HT' & _).
  unfold Spec.pi_fk_path_comp.pfc_path_row.
  exact (Proofs.pi_fk_sound_u1.u1_core V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel
           (Spec.base_mapping.map_dst M) t t' _ _ e ks1 ks2 xn HT HT' Hans Hin Hen
           Hent Hf1 Hf2 He1 He2).
Qed.

(* The path case is done here: from pi_fk_path_comp (both sides), U1
   (the two precomposites agree) and pfs_rows_unique (a part has no two
   rows with the same assignment and provably equal free nulls). *)
(* pi_fk_path_comp carries a premise Spec.pi_universal.pu_enum_complete;
   the pi_fk_sound statement has no such premise to pass on.
   pfs_enum_all supplies it for every input. It is not provable in
   general (it is false for some java_tys/cls_enum), so
   pi_fk_sound_from_parts is conditional on it as well. This records the
   reduction only; pi_fk_sound is not proved. *)
Definition pfs_enum_all : Prop :=
  forall (Ty Obj Cls : Type) (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (cls_enum : Cls -> option (list Obj)),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum.

Theorem pi_fk_sound_from_parts :
  pfs_enum_all ->
  Spec.pi_fk_path_comp.pi_fk_path_comp ->
  pfs_ytab_eq_paths ->
  pfs_obs_case ->
  Spec.pi_fk_sound.pi_fk_sound.
Proof.
  intros Henum Hpfc HU1 Hobs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size
    M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen.
  pose proof Hset as Hset'.
  destruct Hset' as (_ & Hwf2 & _ & _ & _ & _ & _ & HdI & _ & Hpi).
  destruct Hwf2 as (_ & _ & _ & _ & _ & Heqs).
  destruct (Heqs e Hin) as (_ & s & Hl & Hr).
  destruct s as [ty | en].
  { exact (Hobs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
             cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
             dI dY fuel size M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen
             (ex_intro _ ty (conj Hl Hr))). }
  unfold Spec.base_schema_check.sch_has_sort, Spec.base_schema_check.eq_ctxt,
    Spec.base_schema_check.eq_ctxe in Hl, Hr.
  rewrite Hen in Hl, Hr.
  destruct (Proofs.pi_fk_sound_path.pfs_classify _ _ _ _ _ _ _ _ V_eq_dec En2_eq_dec
              Fk2_eq_dec java_tys obj_test _ _ _ _ _ Hl) as (ks1 & Hf1 & He1).
  destruct (Proofs.pi_fk_sound_path.pfs_classify _ _ _ _ _ _ _ _ V_eq_dec En2_eq_dec
              Fk2_eq_dec java_tys obj_test _ _ _ _ _ Hr) as (ks2 & Hf2 & He2).
  destruct (Hpfc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
              cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
              dI dY fuel size M IP o t j alpha _ _ ks1 en
              (Henum _ _ _ java_tys obj_test cls_enum) Hset Hnd1 Hrow Hf1 He1)
    as (j1 & beta1 & P & P1 & a1 & want1 &
        Hev1 & Hrow1 & HP & HP1 & Ha1 & Hass1 & Hw1 & Hwv1).
  destruct (Hpfc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
              cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
              dI dY fuel size M IP o t j alpha _ _ ks2 en
              (Henum _ _ _ java_tys obj_test cls_enum) Hset Hnd1 Hrow Hf2 He2)
    as (j2 & beta2 & Q & Q1 & a2 & want2 &
        Hev2 & Hrow2 & HQ & HQ1 & Ha2 & Hass2 & Hw2 & Hwv2).
  rewrite HP in HQ. injection HQ as <-.
  rewrite HP1 in HQ1. injection HQ1 as <-.
  pose proof (HU1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
              cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
              dI dY fuel size M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen
              ks1 ks2 en P P1 Hf1 Hf2 He1 He2 HP HP1) as Hrows.
  (* The two precomposites agree. *)
  assert (Hpa : Spec.pi_fk_path_comp.pfc_pre_assign En1_eq_dec Fk2_eq_dec P P1 ks1 alpha
                = Spec.pi_fk_path_comp.pfc_pre_assign En1_eq_dec Fk2_eq_dec P P1 ks2 alpha).
  { unfold Spec.pi_fk_path_comp.pfc_pre_assign.
    apply Proofs.pi_fk_sound_path.pfs_omap_ext. intro gp. cbv beta.
    rewrite (Hrows (snd (fst gp))). reflexivity. }
  assert (Hpw : Spec.pi_fk_path_comp.pfc_pre_want Fk2_eq_dec Att2_eq_dec P P1 ks1 alpha
                = Spec.pi_fk_path_comp.pfc_pre_want Fk2_eq_dec Att2_eq_dec P P1 ks2 alpha).
  { unfold Spec.pi_fk_path_comp.pfc_pre_want.
    apply Proofs.pi_fk_sound_path.pfs_omap_ext. intros [g0 | [x' att]].
    - destruct g0.
    - cbv beta iota. rewrite (Hrows x'). reflexivity. }
  rewrite Hpa, Ha2 in Ha1. injection Ha1 as Ha12.
  rewrite Hpw, Hw2 in Hw1. injection Hw1 as Hw12. subst want2.
  (* Rows of the part P1. *)
  assert (HinP1 : In P1 (Spec.pi_inst.po_parts o)).
  { unfold Spec.pi_universal.pu_part in HP1.
    apply pfs_key_lookup_in in HP1. apply in_map_iff in HP1.
    destruct HP1 as (q & Hq & Hq'). injection Hq as _ <-. exact Hq'. }
  assert (Hn1 : nth_error (Spec.pi_inst.pp_elems P1) j1 = Some beta1).
  { unfold Spec.pi_universal.pu_row in Hrow1. cbn [fst snd] in Hrow1.
    rewrite HP1 in Hrow1. exact Hrow1. }
  assert (Hn2 : nth_error (Spec.pi_inst.pp_elems P1) j2 = Some beta2).
  { unfold Spec.pi_universal.pu_row in Hrow2. cbn [fst snd] in Hrow2.
    rewrite HP1 in Hrow2. exact Hrow2. }
  assert (Hj : j1 = j2).
  { apply (Proofs.pi_fk_sound_uniq.pfs_rows_unique _ _ _ _ _ _ _ _ _ _ _ _ _
             java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
             Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P1 j1 j2 beta1 beta2
             Hpi Hnd2 HdI HinP1 Hn1 Hn2).
    - rewrite Hass1, Hass2. symmetry. exact Ha12.
    - intros g wa we Hg Hga Hge.
      assert (Hex : exists v, In (g, v) want1).
      { eapply Proofs.pi_fk_sound_path.pfs_omap_fst; [| exact Hw2 | exact Hg].
        intros [g0 | [x' att]] b Hb.
        - destruct g0.
        - cbv beta iota in Hb.
          destruct (Spec.pi_fk_path_comp.pfc_path_row Fk2_eq_dec P P1 ks2 x');
            [| discriminate Hb].
          destruct (Spec.base_transform.tf_sk_img
                      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                      (Spec.pi_inst.pe_tf alpha) _); [| discriminate Hb].
          injection Hb as <-. reflexivity. }
      destruct Hex as (v & Hv).
      destruct (Hwv1 g v Hv) as (w1 & Hi1 & Hq1).
      destruct (Hwv2 g v Hv) as (w2 & Hi2 & Hq2).
      rewrite Hga in Hi1. injection Hi1 as <-.
      rewrite Hge in Hi2. injection Hi2 as <-.
      exists v. split; assumption. }
  subst j2.
  exists (Spec.pi_universal.pv_row (en, j1)), (Spec.pi_universal.pv_row (en, j1)).
  split; [exact Hev1 |]. split; [exact Hev2 |]. reflexivity.
Qed.

(* The same, given pi_fk_path_comp and the two open parts. *)
Theorem pi_fk_sound_from :
  pfs_enum_all ->
  Spec.pi_fk_path_comp.pi_fk_path_comp ->
  pfs_ytab_eq_paths -> pfs_obs_case -> Spec.pi_fk_sound.pi_fk_sound.
Proof. exact pi_fk_sound_from_parts. Qed.

(* With U1 proved, the reduced form: only pi_fk_path_comp and OBS remain. *)
Theorem pi_fk_sound_from_obs :
  pfs_enum_all ->
  Spec.pi_fk_path_comp.pi_fk_path_comp -> pfs_obs_case -> Spec.pi_fk_sound.pi_fk_sound.
Proof.
  intros Henum Hpfc Hobs.
  exact (pi_fk_sound_from_parts Henum Hpfc pfs_ytab_eq_paths_proof Hobs).
Qed.

Print Assumptions pi_fk_sound_from_parts.
Print Assumptions pfs_ytab_eq_paths_proof.
Print Assumptions pi_fk_sound_from_obs.

(* OPEN: pi_fk_sound_proof. Needs pi_fk_path_comp_proof and a proof of
   pfs_obs_case (then pi_fk_sound_from_obs closes it). *)
