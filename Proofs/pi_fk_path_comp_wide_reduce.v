(* Piece pi-fk-path-comp-wide: the outer
   assembly of pi_fk_path_comp_reduce.v, copied with the last conjunct
   read wide (lit_provable on I's collage theory). Paths of length 0
   and 1 come from the narrow pfs_want_nil / pfs_want_one through
   pfcw_wide_of_eqI; paths of length >= 2 are the named hypothesis
   pfcw_want_long. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.pi_inst Spec.pi_fk_path_comp.
From CqlCoq Require Spec.base_saturate Spec.base_schema Spec.base_mapping Spec.delta_inst
  Spec.pi_universal Spec.sigma_pointwise Spec.base_collage Spec.base_instance
  Spec.base_saturate_correct Spec.pi_fk_path_comp_wide Spec.lit_bridge.
From CqlCoq Require Import Proofs.pi_fk_path_comp_reduce.
From CqlCoq Require Proofs.pi_fk_path_comp_short Proofs.lit_bridge
  Proofs.pi_declared_accepted.

Set Warnings "-register-all".

Section WideReduce.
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
Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variables fuel size : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.

Local Abbreviation PART := (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
Local Abbreviation ELEM := (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).
Local Abbreviation PI := (@Spec.pi_inst.pi_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP).
Local Abbreviation LKP t := (Spec.base_saturate.key_lookup En2_eq_dec t
    (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o))).
Local Abbreviation GENS P := (Spec.base_instance.inst_gens
    (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))).


Local Abbreviation WIDE w v := (Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage IP))
    (Spec.sigma_pointwise.lit_ok java_tys obj_test (Spec.base_instance.inst_sch IP))
    [] w v).
Local Abbreviation EQI w v := (Spec.pi_universal.pu_eqI java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec IP o w v).

(* Every value o declared is lit_ok for I's schema. *)
Lemma pfcw_declared_ok :
  PI = Spec.pi_inst.pi_ok o ->
  Forall (Spec.sigma_pointwise.lit_ok java_tys obj_test (Spec.base_instance.inst_sch IP))
    (Spec.pi_inst.po_declared o).
Proof.
  intro Hrun. apply Forall_forall. intros p Hp.
  apply (proj2 (Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof _ _ _ _ _ _ _ _
           java_tys obj_test Ty_eq_dec _ p)).
  exact (Proofs.pi_declared_accepted.pi_declared_accepted_proof
           _ _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test cls_enum V_eq_dec
           Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
           Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel
           size M IP o Hrun p Hp).
Qed.

(* One equation: narrow gives wide. *)
Lemma pfcw_wide_of_eqI w v : PI = Spec.pi_inst.pi_ok o -> EQI w v -> WIDE w v.
Proof.
  intros Hrun Heq.
  apply (proj2 (Proofs.lit_bridge.lit_bridge_pu_eq_proof _ _ _ _ _ _ _ _ _ _
           java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
           Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP w v)).
  exists (Spec.pi_inst.po_declared o). split.
  - exact (pfcw_declared_ok Hrun).
  - exact Heq.
Qed.

(* The want part, wide. *)
Definition pfcw_want_ok (P P' : PART) (ks : list Fk2) (alpha beta : ELEM) : Prop :=
  exists want,
    pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' ks alpha = Some want
    /\ forall g v, In (g, v) want ->
       exists w,
         Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
           (Spec.pi_inst.pe_tf beta) g = Some w
         /\ WIDE w v.

Lemma pfcw_of_narrow_gen (Hrun : PI = Spec.pi_inst.pi_ok o) P P' ks alpha beta :
  (exists want,
    pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' ks alpha = Some want
    /\ forall g v, In (g, v) want ->
       exists w,
         Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
           (Spec.pi_inst.pe_tf beta) g = Some w
         /\ EQI w v) ->
  pfcw_want_ok P P' ks alpha beta.
Proof.
  intros (want & Hw & H). exists want. split; [exact Hw|].
  intros g v Hin. destruct (H g v Hin) as (w & Hg & Heq).
  exists w. split; [exact Hg|]. exact (pfcw_wide_of_eqI w v Hrun Heq).
Qed.

Lemma pfcw_main_of_want (fk_var : V) t j (alpha : ELEM) (x : V)
    (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) ks t' :
  Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY
    fuel size M IP o ->
  NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
  Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
  pfc_path_fks V_eq_dec x u = Some ks ->
  pfc_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t ks = Some t' ->
  (forall j' (P P' : PART) (beta : ELEM),
     LKP t = Some P -> nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
     Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x (t, j) u
       = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j')) ->
     LKP t' = Some P' -> nth_error (Spec.pi_inst.pp_elems P') j' = Some beta ->
     Forall2 (pfc_rel V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj En1_eq_dec
                Fk2_eq_dec P P' ks alpha) (GENS P') (Spec.pi_inst.pe_assign beta) ->
     pfcw_want_ok P P' ks alpha beta) ->
  exists (j' : nat) (beta : ELEM) (P P' : PART)
         (a : list (Spec.delta_inst.delta_row En1 * nat))
         (want : list (Spec.base_talg.talg_gen Empty_set Att2
                       * term V Ty Sym Fk1 Att1 Gen Sk Obj)),
    Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x (t, j) u
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j'))
    /\ Spec.pi_universal.pu_row En2_eq_dec o (t', j') = Some beta
    /\ Spec.pi_universal.pu_part En2_eq_dec o t = Some P
    /\ Spec.pi_universal.pu_part En2_eq_dec o t' = Some P'
    /\ pfc_pre_assign En1_eq_dec Fk2_eq_dec P P' ks alpha = Some a
    /\ Spec.pi_inst.pe_assign beta = a
    /\ pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' ks alpha = Some want
    /\ (forall g v, In (g, v) want ->
          exists w,
            Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
              (Spec.pi_inst.pe_tf beta) g = Some w
            /\ WIDE w v).
Proof.
  intros Hset HS Hrow Hks Hend W.
  destruct Hset as (_ & _ & _ & _ & _ & _ & _ & _ & HdY & Hpi).
  unfold Spec.pi_universal.pu_row, Spec.pi_universal.pu_part in Hrow. cbn [fst snd] in Hrow.
  destruct (LKP t) as [P|] eqn:HP; [|discriminate Hrow].
  destruct (pfc_reach_rel V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
              obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              dI dY fuel size M IP o x u Hpi HdY HS ks t j P alpha t' HP Hrow Hks Hend)
    as (j' & P' & beta & Hev & HP' & Hb & HF).
  destruct (W j' P P' beta eq_refl Hrow Hev HP' Hb HF) as (want & Hw & Hwv).
  exists j', beta, P, P', (Spec.pi_inst.pe_assign beta), want.
  split; [exact Hev|].
  split; [unfold Spec.pi_universal.pu_row, Spec.pi_universal.pu_part; cbn [fst snd];
          rewrite HP'; exact Hb|].
  split; [unfold Spec.pi_universal.pu_part; exact HP|].
  split; [unfold Spec.pi_universal.pu_part; exact HP'|].
  split; [exact (pfc_rel_assign V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                   En1_eq_dec Fk2_eq_dec P P' ks alpha beta HF)|].
  split; [reflexivity|].
  split; [exact Hw | exact Hwv].
Qed.


(* The one hypothesis left: the wide want part for every path of
   length >= 2 (pi_fk_path_comp_reduce.v's pfc_want_long, wide). *)
Definition pfcw_want_long : Prop :=
  forall (fk_var x : V) (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj)
         (ks : list Fk2) (t : En2) (j : nat) (alpha : ELEM) (t' : En2) (j' : nat)
         (P P' : PART) (beta : ELEM),
    2 <= length ks ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY
      fuel size M IP o ->
    NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    pfc_path_fks V_eq_dec x u = Some ks ->
    pfc_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t ks = Some t' ->
    LKP t = Some P -> nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
    Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x (t, j) u
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j')) ->
    LKP t' = Some P' -> nth_error (Spec.pi_inst.pp_elems P') j' = Some beta ->
    Forall2 (pfc_rel V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj En1_eq_dec
               Fk2_eq_dec P P' ks alpha) (GENS P') (Spec.pi_inst.pe_assign beta) ->
    pfcw_want_ok P P' ks alpha beta.

Lemma pfcw_main_of_long (fk_var : V) t j (alpha : ELEM) (x : V)
    (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) ks t' :
  pfcw_want_long ->
  Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY
    fuel size M IP o ->
  NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
  Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
  pfc_path_fks V_eq_dec x u = Some ks ->
  pfc_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t ks = Some t' ->
  exists (j' : nat) (beta : ELEM) (P P' : PART)
         (a : list (Spec.delta_inst.delta_row En1 * nat))
         (want : list (Spec.base_talg.talg_gen Empty_set Att2
                       * term V Ty Sym Fk1 Att1 Gen Sk Obj)),
    Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x (t, j) u
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j'))
    /\ Spec.pi_universal.pu_row En2_eq_dec o (t', j') = Some beta
    /\ Spec.pi_universal.pu_part En2_eq_dec o t = Some P
    /\ Spec.pi_universal.pu_part En2_eq_dec o t' = Some P'
    /\ pfc_pre_assign En1_eq_dec Fk2_eq_dec P P' ks alpha = Some a
    /\ Spec.pi_inst.pe_assign beta = a
    /\ pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' ks alpha = Some want
    /\ (forall g v, In (g, v) want ->
          exists w,
            Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
              (Spec.pi_inst.pe_tf beta) g = Some w
            /\ WIDE w v).
Proof.
  intros Hlong Hset HS Hrow Hks Hend.
  apply (pfcw_main_of_want fk_var t j alpha x u ks t' Hset HS Hrow Hks Hend).
  intros j' P P' beta HP Ha Hev HP' Hb HF.
  pose proof Hset as Hset'.
  destruct Hset' as (_ & _ & _ & _ & _ & Hsch & _ & HdI & HdY & Hpi).
  destruct ks as [|k [|k2 ks]].
  - cbn [pfc_path_end] in Hend. injection Hend as <-.
    rewrite (pfc_eval_nil V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x u (t, j) Hks) in Hev. injection Hev as <-.
    rewrite HP in HP'. injection HP' as <-. rewrite Ha in Hb. injection Hb as <-.
    apply (pfcw_of_narrow_gen Hpi).
    exact (Proofs.pi_fk_path_comp_short.pfs_want_nil V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
             En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P alpha
             Hpi HdI HdY Hsch HP (nth_error_In _ _ Ha)).
  - destruct (pfc_path_end_snoc En2_eq_dec Fk2_eq_dec _ [] k t t' Hend)
      as (tm & Htm & Hk). cbn [pfc_path_end] in Htm. injection Htm as <-.
    destruct (pfc_step_exists java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t j P alpha k t'
                Hpi HP Ha Hk) as (l & j1 & Hl & Hk1).
    rewrite (pfc_eval_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x u k (t, j) l (t', j1) Hks Hl Hk1) in Hev.
    injection Hev as <-.
    apply (pfcw_of_narrow_gen Hpi).
    exact (Proofs.pi_fk_path_comp_short.pfs_want_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
             En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t j P alpha l k t' j1 P' beta
             Hpi HdI HdY Hsch HP Ha Hl Hk1 HP' Hb Hend).
  - apply (Hlong fk_var x u (k :: k2 :: ks) t j alpha t' j' P P' beta);
      try assumption.
    cbn [length]. apply le_n_S, le_n_S, le_0_n.
Qed.

End WideReduce.

Definition pfcw_want_long_all : Prop :=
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
    pfcw_want_long V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
      M IP o.

Lemma pfcw_main_of_long_all : pfcw_want_long_all -> Spec.pi_fk_path_comp_wide.pi_fk_path_comp_wide.
Proof.
  intros H. unfold Spec.pi_fk_path_comp_wide.pi_fk_path_comp_wide.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o t j alpha
    x u ks t' Hset HS Hrow Hks Hend.
  exact (pfcw_main_of_long V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
           obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
           M IP o fk_var t j alpha x u ks t'
           (H V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o)
           Hset HS Hrow Hks Hend).
Qed.

Print Assumptions pfcw_main_of_long_all.
