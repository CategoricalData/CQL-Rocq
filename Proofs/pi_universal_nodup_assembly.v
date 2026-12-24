(* Assembly for piece pi-universal-nodup.
   pun_assembly: the statement
   Spec.pi_universal_nodup.pi_universal_nodup follows from the step Props
   of Proofs/pi_universal_nodup_iface.v, taken as hypotheses (no Axiom,
   no Parameter: each step is an explicit premise of pun_assembly).

   Also here: pun_onto_from_inv_g, a copy of
   Proofs.pi_universal_nodup_onto.pun_onto_from_inv whose (HE) premise is
   only asked for generator parts hg that also satisfy INV at every
   generator (the original asks (HE) for every hg with (HG) only, which
   fails when J has an entity equation between two generators).

   Where each step is used:
     claim (1): pun_step_flat_ok, pun_step_flat_valid.
     claim (2): Proofs.pi_universal_nodup_base.pun_claim2_pic (proved).
     claim (3): pun_step_claim3_rows + pun_step_rows_unique_pic for
                generators; pun_claim3_sks (proved) for nulls.
     claim (4): pun_onto_from_inv_g with INV:= pun_inv_e f and
                pun_step_onto_HB / HS / HRG / HRA / HE.
     naturality: Proofs.pi_universal_nodup_natural.pnn_hk_valid with
                pun_step_nat_Trow / Ttm / on and pun_eval_sound_wide;
                pun_step_flat_ok at J' (pu_setting_K is pu_setting_J at
                J'); pun_step_nat_gens / sks. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.pi_universal_nodup.
From CqlCoq Require Spec.pi_inst Spec.base_transform Spec.pi_inst_complete
  Spec.base_term Spec.base_collage Spec.base_decide
  Spec.base_saturate Spec.base_instance Spec.pi_universal Spec.base_talg
  Spec.delta_inst Spec.delta_trans Spec.base_term_type Spec.base_mapping
  Spec.base_schema
  Proofs.pi_universal Proofs.pi_universal_nodup_base
  Proofs.pi_universal_nodup_onto Proofs.pi_universal_nodup_natural.
From CqlCoq Require Import Proofs.pi_universal_nodup_iface.

Set Warnings "-register-all".

Section OntoG.

Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type}.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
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
Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

Local Abbreviation tmI := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation presI :=
  (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation presJ :=
  (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
Local Abbreviation tabJ :=
  (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
Local Abbreviation row := (Spec.delta_inst.delta_row En1).
Local Abbreviation yJ := (Spec.base_talg.talg_gen SkJ Att2).
Local Abbreviation presD :=
  (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 row yJ Obj).
Local Abbreviation TFD :=
  (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 row yJ Gen Sk Obj).
Local Abbreviation out :=
  (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
Local Abbreviation hom := (Spec.pi_universal.pu_hom En2 GenJ SkJ tmI).
Local Abbreviation decJ := (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
    (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)).
Local Abbreviation rowEq := (Spec.pi_universal.pu_row_eq_dec En1_eq_dec).
Local Abbreviation yJEq := (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec).
Local Abbreviation picEq IP := (Spec.pi_inst_complete.pic_eq java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En1_eq_dec IP).
Local Abbreviation picSort IP := (Spec.pi_inst_complete.pic_sort java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En1_eq_dec IP).
Local Abbreviation flatJ := (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec).
Local Abbreviation flat_gen := (Spec.pi_universal.pu_flat_gen En1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec).
Local Abbreviation flat_sk := (Spec.pi_universal.pu_flat_sk En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec).
Local Abbreviation SETJ M dJ fuelJ JP JT JA DJ := (Spec.pi_universal.pu_setting_J
    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    M dJ fuelJ JP JT JA DJ).

Local Abbreviation tmJ := (Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj).

Theorem pun_onto_from_inv_g M (dJ : decJ) fuelJ (IP : presI) (o : out)
    (JP : presJ) (JT : tabJ) JA DJ (f : TFD) (INV : tmJ -> En2 * nat -> Prop) :
  let D := Spec.delta_inst.dlo_pres DJ in
  SETJ M dJ fuelJ JP JT JA DJ ->
  Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP D f ->
  (* (HB) *)
  (forall g t,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
     exists j alpha,
       Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha
       /\ INV (Spec.base_term.t_gen g) (t, j)) ->
  (* (HS) *)
  (forall fk u t t' a,
     Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u t ->
     In (fk, t') (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec
                    (Spec.base_mapping.map_dst M) t) ->
     INV u a ->
     exists l a',
       Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
         a (Spec.pi_inst.po_fks o) = Some l
       /\ Spec.base_saturate.key_lookup Fk2_eq_dec fk l = Some a'
       /\ INV (Spec.base_term.t_fk fk u) a') ->
  (* (HRG) *)
  (forall r en,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens D) r en ->
     exists u t,
       Spec.base_saturate.sat_repr JT (snd r) = Some u /\
       Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u t /\
       forall (h' : hom) a,
         INV u a ->
         Spec.pi_universal.pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec
           GenJ_eq_dec SkJ_eq_dec o h' JT (snd r) = Spec.pi_universal.pu_ok a ->
         exists u1 u2,
           flat_gen o h' JT r = Spec.pi_universal.pu_ok u1 /\
           Spec.base_transform.tf_gen_img rowEq f r = Some u2 /\
           picEq IP u1 u2) ->
  (* (HRA) *)
  (forall x att ty,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_sks D) (inr (x, att)) ty ->
     exists u t,
       Spec.base_saturate.sat_repr JT x = Some u /\
       Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u t /\
       forall (h' : hom) a,
         INV u a ->
         Spec.pi_universal.pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec
           GenJ_eq_dec SkJ_eq_dec o h' JT x = Spec.pi_universal.pu_ok a ->
         exists u1 u2,
           flat_sk o h' JT (inr (x, att)) = Spec.pi_universal.pu_ok u1 /\
           Spec.base_transform.tf_sk_img yJEq f (inr (x, att)) = Some u2 /\
           picEq IP u1 u2) ->
  (* (HE), asked only of hg with INV at every generator *)
  (forall hg : list (GenJ * (En2 * nat)),
     (forall g t,
        Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
        exists j alpha,
          Spec.base_saturate.key_lookup GenJ_eq_dec g hg = Some (t, j)
          /\ Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha
          /\ INV (Spec.base_term.t_gen g) (t, j)) ->
     forall e,
       In e (Spec.base_instance.inst_eqs JP) ->
       exists a b,
         Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
           GenJ_eq_dec SkJ_eq_dec o
           (Proofs.pi_universal_nodup_onto.pun_onto_h hg f)
           (Spec.base_instance.ieq_lhs e) = Spec.pi_universal.pu_ok a /\
         Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
           GenJ_eq_dec SkJ_eq_dec o
           (Proofs.pi_universal_nodup_onto.pun_onto_h hg f)
           (Spec.base_instance.ieq_rhs e) = Spec.pi_universal.pu_ok b /\
         Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec IP a b) ->
  exists h0 f',
    Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP h0
    /\ flatJ IP o JT D h0 = Spec.pi_universal.pu_ok f'
    /\ Spec.pi_universal_nodup.pun_flat_same_tf java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
         Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP D f' f.
Proof.
  intros D HJ Hf HB HS HRG HRA HE.
  destruct (Proofs.pi_universal_nodup_onto.pun_choose_hg En2_eq_dec GenJ_eq_dec
              o JP INV HB) as (hg & Hhg).
  set (h := Proofs.pi_universal_nodup_onto.pun_onto_h hg f).
  assert (HG : forall g t,
            Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
            exists j alpha,
              Spec.base_saturate.key_lookup GenJ_eq_dec g hg = Some (t, j)
              /\ Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha).
  { intros g t Ht. destruct (Hhg g t Ht) as (j & alpha & H1 & H2 & _).
    exists j, alpha. split; assumption. }
  assert (HP : forall u t,
            Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u t ->
            exists a, Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
                        GenJ_eq_dec SkJ_eq_dec o h u
                      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row a)
                      /\ INV u a).
  { apply Proofs.pi_universal_nodup_onto.pun_eval_path; [|exact HS].
    intros g t Ht. destruct (Hhg g t Ht) as (j & alpha & H1 & _ & H3).
    exists (t, j). unfold h, Proofs.pi_universal_nodup_onto.pun_onto_h.
    cbn [Spec.pi_universal.ph_gens].
    split; [exact H1|exact H3]. }
  apply (Proofs.pi_universal_nodup_onto.pun_onto_from_eqs java_tys obj_test
           V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
           SkJ_eq_dec Obj_eq_dec M dJ fuelJ IP o JP JT JA DJ hg f HJ Hf HG).
  - intros r en Hm. destruct (HRG r en Hm) as (u & t & Hr & Hp & Hm').
    destruct (HP u t Hp) as (a & Ha & Hi).
    apply (Hm' h a Hi). unfold Spec.pi_universal.pu_eval_row.
    rewrite Hr, Ha. reflexivity.
  - intros x att ty Hm. destruct (HRA x att ty Hm) as (u & t & Hr & Hp & Hm').
    destruct (HP u t Hp) as (a & Ha & Hi).
    apply (Hm' h a Hi). unfold Spec.pi_universal.pu_eval_row.
    rewrite Hr, Ha. reflexivity.
  - exact (HE hg Hhg).
Qed.

End OntoG.

(* ------------------------------------------------------------------ *)
(* The assembly.                                                       *)
(* ------------------------------------------------------------------ *)

Lemma pun_assembly :
  pun_eval_sound_wide ->
  pun_step_flat_ok -> pun_step_flat_valid ->
  pun_step_rows_unique_pic -> pun_step_claim3_rows ->
  pun_step_onto_HB -> pun_step_onto_HS -> pun_step_onto_HRG ->
  pun_step_onto_HRA -> pun_step_onto_HE ->
  pun_step_nat_Trow -> pun_step_nat_Ttm -> pun_step_nat_on ->
  pun_step_nat_gens -> pun_step_nat_sks ->
  Spec.pi_universal_nodup.pi_universal_nodup.
Proof.
  intros S0 B1 B2 B3 B4 HB HS HRG HRA HE N1 N2 N3 N5 N6.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ.
  intros Henum Hpi Hn1 Hn2 HJ.
  split.
  - unfold Spec.pi_universal_nodup.pun_bijection. cbv zeta.
    split; [|split; [|split]].
    + (* claim (1) *)
      intros h Hh.
      destruct (B1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h Henum Hpi Hn1 Hn2 HJ Hh) as [f Hf].
      exists f. split; [exact Hf|].
      exact (B2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h f Henum Hpi Hn1 Hn2 HJ Hh Hf).
    + (* claim (2) *)
      intros h1 h2 f1 f2 _ _ Hs Hf1 Hf2.
      eapply Proofs.pi_universal_nodup_base.pun_claim2_pic; eassumption.
    + (* claim (3) *)
      intros h1 h2 f1 f2 Hv1 Hv2 Hf1 Hf2 Hs. split.
      * intros g t Hg.
        destruct (B4 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h1 h2 f1 f2 g t Henum Hpi Hn1 Hn2 HJ Hv1 Hv2 Hf1 Hf2 Hs Hg)
          as (j1 & j2 & P & a1 & a2 & L1 & L2 & HP & E1 & E2 & Hsame).
        pose proof (B3 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ t P j1 j2 a1 a2 Henum Hpi Hn1 Hn2 HJ HP E1 E2 Hsame) as Ej.
        subst j2. exists (t, j1). split; [exact L1|exact L2].
      * eapply Proofs.pi_universal_nodup_base.pun_claim3_sks; eassumption.
    + (* claim (4) *)
      intros f Hf.
      eapply (pun_onto_from_inv_g java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                M dJ fuelJ IP o JP JT JA DJ f ((pun_inv_e java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT) f) HJ Hf).
      * exact (fun g t Hg => HB V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f g t Henum Hpi Hn1 Hn2 HJ Hf Hg).
      * exact (fun fk u t t' a Hp Hin Hi =>
                 HS V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f fk u t t' a Henum Hpi Hn1 Hn2 HJ Hf Hp Hin Hi).
      * exact (fun r en Hm => HRG V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f r en Henum Hpi Hn1 Hn2 HJ Hf Hm).
      * exact (fun x att ty Hm => HRA V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f x att ty Henum Hpi Hn1 Hn2 HJ Hf Hm).
      * exact (fun hg Hhg e He => HE V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f hg e Henum Hpi Hn1 Hn2 HJ Hf Hhg He).
  - (* naturality *)
    intros dK fuelK KP KT KA DK HK.
    unfold Spec.pi_universal_nodup.pun_natural_J.
    intros k h f dk Hk Hh Hf Hdk.
    assert (Hhk : exists hk, (Spec.pi_universal.pu_precomp En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec o KP) h k = Spec.pi_universal.pu_ok hk
                             /\ (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenK_eq_dec SkK_eq_dec IP o KP) hk).
    { eapply Proofs.pi_universal_nodup_natural.pnn_hk_valid.
      - exact Hk.
      - exact (fun u en Hu => N1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h u en Henum Hpi Hn1 Hn2 HJ Hh Hu).
      - exact (fun u ty Hu => N2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h u ty Henum Hpi Hn1 Hn2 HJ Hh Hu).
      - exact (fun l r Hlr => S0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h l r Henum Hpi Hn1 Hn2 HJ Hh Hlr).
      - exact (N3 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ dK fuelK KP KT KA DK HK). }
    destruct Hhk as (hk & Hpre & Hvk).
    destruct (B1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenK SkK Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dK fuelK KP KT KA DK hk Henum Hpi Hn1 Hn2 HK Hvk) as [fk Hfk].
    exists hk, fk.
    split; [exact Hpre|]. split; [exact Hvk|]. split; [exact Hfk|]. split.
    + exact (N5 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ dK fuelK KP KT KA DK k h f dk hk fk Henum Hpi Hn1 Hn2 HJ HK Hk Hh Hf Hdk Hpre Hvk Hfk).
    + exact (N6 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ dK fuelK KP KT KA DK k h f dk hk fk Henum Hpi Hn1 Hn2 HJ HK Hk Hh Hf Hdk Hpre Hvk Hfk).
Qed.

Print Assumptions pun_onto_from_inv_g.
Print Assumptions pun_assembly.
