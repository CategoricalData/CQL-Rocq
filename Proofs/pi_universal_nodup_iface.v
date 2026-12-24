(* Interface for piece pi-universal-nodup: the remaining
   steps of the proof of Spec.pi_universal_nodup.pi_universal_nodup, each
   one a closed Prop (no Section variables), and two auxiliary
   definitions (pun_graft, pun_inv) that the claim-(4) steps share.
   Proofs/pi_universal_nodup_assembly.v proves
     pun_assembly: <all steps below> -> pi_universal_nodup
   from these and the proved helpers of _base.v, _onto.v, _natural.v.

   Every step carries the setting of the statement: pu_enum_complete,
   pu_setting_pi, NoDup of both entity lists, pu_setting_J (HYPS below);
   the naturality steps add pu_setting_K. A step's proof may use the
   other steps' Props as hypotheses only by first proving them; the
   assembly is the one place where they are combined.

   Nothing here is assumed: this file has only Definitions and one
   Fixpoint. Sizes are rough guesses for a proof in Coq 9.3 in the style
   of the existing pi_universal_nodup_*.v files. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.pi_universal_nodup Spec.pi_universal
  Spec.pi_inst_complete Spec.pi_inst Spec.base_term Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_saturate Spec.base_decide
  Spec.base_collage Spec.base_term_type Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.delta_trans
  Proofs.pi_universal Proofs.pi_universal_nodup_onto.
Set Warnings "-register-all".

(* ================================================================== *)
(* Step (c): evaluation soundness, wide.                               *)
(* ================================================================== *)

(* pun_eval_sound_wide. Plain words: under the setting, a valid
   h: J -> Pi_M(I) sends any two J-terms provably equal in J (pu_eq_with
   JP []) to the same row, or to pic_eq terms of I. This is
   Proofs.pi_universal_nodup_evalsound.pun_eval_sound with its
   Spec.pi_fk_sound.pi_fk_sound hypothesis removed (and its DJ argument,
   a section variable fixed by an equation, instantiated: pu_eq_with JP []
   already declares the values of u and v).
   Comes from: pun_eval_sound_cond's proof, with schs_of_fk re-proved
   from Proofs.pi_fk_sound_wide.pi_fk_sound_wide_proof through the
   bridge being written in pi_universal_nodup_wide_bridge.v.
   Size: ~150 lines once the bridge exists (a copy of the Setting
   section's last two theorems plus schs_of_fk_wide). *)
Definition pun_eval_sound_wide : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (u v : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) u v ->
    exists a b, (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o) h u = Spec.pi_universal.pu_ok a
      /\ (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o) h v = Spec.pi_universal.pu_ok b
      /\ (Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP) a b.

(* ================================================================== *)
(* Claim (1): h^b is a transform when h is.                            *)
(* ================================================================== *)

(* pun_step_flat_ok. Plain words: for a valid h, pu_flat finds h^b: every
   generator (s, x) of Delta_M(J) has its row x's representative
   evaluate under h to a row a (of entity M(s)) of Pi_M(I), whose part
   has y(t)'s generator row xg and whose transform has an image at
   (s, xg); every null x.att has an attribute value at a.
   Comes from: pun_path of J's representatives (pun_repr_on,
   Proofs.base_saturate_correct), pun_eval_path with INV = "row exists
   at entity", pu_row facts of Proofs.pi_inst (part_inv, elems_inv),
   pfs_row_entries (atts), pun_tf_keys.
   Size: ~250 lines. *)
Definition pun_step_flat_ok : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    exists f, (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h = Spec.pi_universal.pu_ok f.

(* pun_step_flat_valid. Plain words: the h^b found is a transform
   Delta_M(J) -> I in the reading: source/target right, each
   generator image of entity sort s, each null image of pic_sort ty,
   each equation of Delta_M(J) pic_eq under h^b.
   Comes from: pun_flat_gen_sorted / pun_flat_sk_att_sorted (sorts, then
   pun_eqI_pic-style widening of pu_sortI to pic_sort; may need a lemma
   that shrinks or widens the declared list for pic_sort, cf.
   Spec.declare_monotone), Proofs.delta_functor for the equations of
   Delta_M(J) (they are J's tables' fk/att equations and typeside
   equations), and pun_eval_sound_wide for J's provable equalities.
   Useful sub-steps: (i) sorts of gens, (ii) sorts of
   nulls, (iii) equations.
   Size: ~400 lines. *)
Definition pun_step_flat_valid : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h = Spec.pi_universal.pu_ok f ->
    (Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ)) f.

(* ================================================================== *)
(* Claim (3), generator half.                                          *)
(* ================================================================== *)

(* pun_step_rows_unique_pic. Plain words: two rows j1, j2 of the part P
   of entity t of Pi_M(I) whose transforms Delta_M(y t) -> I are the
   same up to pic_eq are the same row (j1 = j2).
   Comes from: Proofs.pi_fk_sound_wide_uniq.pfsw_rows_unique_lemma (same
   assignment + provably equal free-null images => same row), with
   pic_eq turned into lit_provable via the wide bridge, and "same
   transform => same assignment" from pe_assign = generator images
   (pfc_elem_keys, pi_candidate) and Pi's rows being sat-normal.
   SUSPECT: pic_eq declares extra accepted external values. If the
   typeside has an equation with a variable of a type tau that has no
   closed term (e.g. forall x:tau. c1 = c2) and some accepted external
   value of tau is not in po_declared o, pic_eq may prove c1 = c2 while
   Pi kept two rows told apart by c1 /= c2. Check whether pi_inst's
   distinctness test runs with the same declared values; if not, this
   step (and the statement) may fail on such a typeside.
   Size: ~250 lines. *)
Definition pun_step_rows_unique_pic : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (t : En2)
      (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (j1 j2 : nat)
      (a1 a2 : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
    nth_error (Spec.pi_inst.pp_elems P) j1 = Some a1 ->
    nth_error (Spec.pi_inst.pp_elems P) j2 = Some a2 ->
    Spec.pi_universal.pu_tf_same (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP)
      (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))
      (Spec.pi_inst.pe_tf a1) (Spec.pi_inst.pe_tf a2) ->
    j1 = j2.

(* pun_step_claim3_rows. Plain words: if h1, h2 are valid and h1^b, h2^b
   are the same (pic_eq), then for each generator g of J (entity t) the
   rows h1(g) = (t, j1) and h2(g) = (t, j2) carry the same transform up
   to pic_eq. Reason: alpha_i at a generator (s, x') of Delta_M(y t) is
   h_i^b at (s, J's row of g.(repr x')), by evaluation through Pi's fk
   table (pi_fk_target_sound) and pun_eval_sound_wide; same for nulls.
   Comes from: Yoneda comparison of y(t) with J at g (see pun_inv),
   pi_fk_target_sound, pun_eval_sound_wide, pun_pic_trans / symm.
   Size: ~350 lines (shares its Yoneda lemma with pun_step_onto_HB/HS). *)
Definition pun_step_claim3_rows : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (h1 h2 : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (f1 f2 : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (g : GenJ) (t : En2),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h1 -> (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h2 ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h1 = Spec.pi_universal.pu_ok f1 ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h2 = Spec.pi_universal.pu_ok f2 ->
    (Spec.pi_universal_nodup.pun_flat_same_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ)) f1 f2 ->
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
    exists j1 j2 P a1 a2,
      Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h1)
        = Some (t, j1)
      /\ Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h2)
        = Some (t, j2)
      /\ Spec.pi_universal.pu_part En2_eq_dec o t = Some P
      /\ nth_error (Spec.pi_inst.pp_elems P) j1 = Some a1
      /\ nth_error (Spec.pi_inst.pp_elems P) j2 = Some a2
      /\ Spec.pi_universal.pu_tf_same (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP)
           (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))
           (Spec.pi_inst.pe_tf a1) (Spec.pi_inst.pe_tf a2).

(* ================================================================== *)
(* Claim (4): onto. The invariant of pun_onto_from_inv, made concrete.  *)
(* ================================================================== *)

(* Graft a term of y(t) (paths from its one generator tt) onto a term u
   of J: tt.fk1...fkn becomes u.fk1...fkn. Anything else: None. *)
Fixpoint pun_graft {V Ty Sym Fk2 Att2 GenJ SkJ Obj : Type}
    (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj)
    (w : Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj)
    : option (Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) :=
  match w with
  | Spec.base_term.t_gen _ => Some u
  | Spec.base_term.t_fk fk w' =>
      match pun_graft u w' with
      | Some u' => Some (Spec.base_term.t_fk fk u')
      | None => None
      end
  | _ => None
  end.

(* pun_inv f u a: the row a = (t, j) of Pi_M(I) is, up to pic_eq, the
   transform T_u: Delta_M(y t) -> I given by
     T_u(s, x')     = f(s, x)       and
     T_u(x'.att)    = f(x.att),
   where x is a row of J whose representative is provably equal in J
   (pu_eq_with JP []) to u grafted onto x''s representative in y(t).
   This is the "intended INV" of Proofs/pi_universal_nodup_onto.v. *)
Definition pun_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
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
    (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
    (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
    (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
    (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
           Gen Sk Obj)
    (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj)
    (a : En2 * nat) : Prop :=
  exists P alpha,
    Spec.pi_universal.pu_part En2_eq_dec o (fst a) = Some P
    /\ nth_error (Spec.pi_inst.pp_elems P) (snd a) = Some alpha
    /\ (forall s x' en,
          Spec.base_term_type.maps_to
            (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))
            (s, x') en ->
          exists w u' x rx u1 u2,
            Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P) x' = Some w
            /\ pun_graft u w = Some u'
            /\ Spec.base_saturate.sat_repr JT x = Some rx
            /\ (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) u' rx
            /\ Spec.base_transform.tf_gen_img (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) (Spec.pi_inst.pe_tf alpha) (s, x') = Some u1
            /\ Spec.base_transform.tf_gen_img (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) f (s, x) = Some u2
            /\ (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) u1 u2)
    /\ (forall x' att ty,
          Spec.base_term_type.maps_to
            (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))
            (inr (x', att)) ty ->
          exists w u' x rx u1 u2,
            Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P) x' = Some w
            /\ pun_graft u w = Some u'
            /\ Spec.base_saturate.sat_repr JT x = Some rx
            /\ (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) u' rx
            /\ Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) (Spec.pi_inst.pe_tf alpha) (inr (x', att)) = Some u1
            /\ Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f (inr (x, att)) = Some u2
            /\ (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) u1 u2).

(* pun_inv_e f u a: the row a lies at the entity that the path u of J
   ends at (pun_path u (fst a)), and pun_inv f u a. The entity part is
   what pun_inv alone misses (Examples/..._hs_wrong_entity.v). *)
Definition pun_inv_e {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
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
    (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
    (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
    (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
    (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
           Gen Sk Obj)
    (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj)
    (a : En2 * nat) : Prop :=
  Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u (fst a)
  /\ (pun_inv java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP JT) f u a.

(* pun_step_onto_HB. Plain words: for valid f: Delta_M(J) -> I, every
   generator g of J (entity t) has a row (t, j) of Pi_M(I) that is
   T_g up to pic_eq (pun_inv f (g) (t, j)).
   Comes from: building T_g (Yoneda comparison: rows of y(t) at M(s) are
   paths from tt, their grafts onto g are J paths with J rows; provable
   equality in y(t) gives provable equality in J after grafting),
   showing T_g valid under pic_sort / pic_eq, then
   Proofs.pi_inst_complete.pi_inst_complete_proof for a kept row ~ T_g.
   SUSPECT: types with no closed term but an accepted external value: T_g
   may need a value of such a type that Pi's value lists (po_values)
   miss; pi_inst_complete must cover exactly the pic_sort reading.
   Size: ~500 lines (the Yoneda lemma ~250 of them). *)
Definition pun_step_onto_HB : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (g : GenJ) (t : En2),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ)) f ->
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
    exists j alpha,
      Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha
      /\ (pun_inv_e java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT) f (Spec.base_term.t_gen g) (t, j).

(* REFUTED, see Examples/pi_universal_nodup_step_hs_wrong_entity.v
   (hs_false): pun_inv does not tie the row a to the end entity of u, so
   it holds vacuously at a row of an entity with an empty Delta_M(y t),
   and that row need not have u's next foreign key. Kept only so that
   the example has its object; not used by pun_assembly. Replaced by
   pun_step_onto_HS below (with pun_inv_e).
   pun_step_onto_HS_old. Old plain words: pun_inv is carried along Pi's
   foreign-key table: if row a is T_u and fk: t -> t' is a foreign key
   of T, then Pi's fk table has an entry at a for fk, and the row a' it
   gives is T_{u.fk}.
   Comes from: pfc_step_exists (entry exists), pi_fk_target_sound_proof
   (a' is alpha precomposed with Delta_M(y fk)), the Yoneda comparison
   (graft of x' under y(fk) is graft of fk.x'), pun_pic_trans.
   Size: ~300 lines. *)
Definition pun_step_onto_HS_old : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (fk : Fk2) (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj)
      (t t' : En2) (a : En2 * nat),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ)) f ->
    (Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP) u t ->
    In (fk, t') (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec
                   (Spec.base_mapping.map_dst M) t) ->
    (pun_inv java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP JT) f u a ->
    exists l a',
      Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
        a (Spec.pi_inst.po_fks o) = Some l
      /\ Spec.base_saturate.key_lookup Fk2_eq_dec fk l = Some a'
      /\ (pun_inv java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP JT) f (Spec.base_term.t_fk fk u) a'.

(* pun_step_onto_HS. Plain words: pun_inv_e is carried along Pi's
   foreign-key table: if row a lies at u's end entity t and is T_u and fk: t -> t' is a foreign key
   of T, then Pi's fk table has an entry at a for fk, and the row a' it
   gives is T_{u.fk}.
   Comes from: pfc_step_exists (entry exists), pi_fk_target_sound_proof
   (a' is alpha precomposed with Delta_M(y fk)), the Yoneda comparison
   (graft of x' under y(fk) is graft of fk.x'), pun_pic_trans.
   Size: ~300 lines. *)
Definition pun_step_onto_HS : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (fk : Fk2) (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj)
      (t t' : En2) (a : En2 * nat),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ)) f ->
    (Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP) u t ->
    In (fk, t') (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec
                   (Spec.base_mapping.map_dst M) t) ->
    (pun_inv_e java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT) f u a ->
    exists l a',
      Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
        a (Spec.pi_inst.po_fks o) = Some l
      /\ Spec.base_saturate.key_lookup Fk2_eq_dec fk l = Some a'
      /\ (pun_inv_e java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT) f (Spec.base_term.t_fk fk u) a'.

(* pun_step_onto_HRG. Plain words: for each generator (s, x) of
   Delta_M(J), x's representative u is a path of J, and whenever an h'
   sends x to a row a with pun_inv f u a, h'^b's image of (s, x) is
   found and pic_eq to f(s, x).
   Comes from: pun_repr_on + saturation (repr is a path), pu_flat_gen
   unfolded, pun_inv at (s, xg) (xg = y(t)'s row of tt, repr t_gen tt,
   graft = u), J's rows distinct up to provability
   (Proofs.base_saturate_correct) to identify x.
   Size: ~200 lines. *)
Definition pun_step_onto_HRG : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (r : Spec.delta_inst.delta_row En1) (en : En1),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ)) f ->
    Spec.base_term_type.maps_to
      (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DJ)) r en ->
    exists u t,
      Spec.base_saturate.sat_repr JT (snd r) = Some u /\ (Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP) u t /\
      forall (h' : Spec.pi_universal.pu_hom En2 GenJ SkJ
                     (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)) a,
        (pun_inv_e java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT) f u a ->
        (Spec.pi_universal.pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o) h' JT (snd r) = Spec.pi_universal.pu_ok a ->
        exists u1 u2,
          (Spec.pi_universal.pu_flat_gen En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o) h' JT r = Spec.pi_universal.pu_ok u1 /\
          Spec.base_transform.tf_gen_img (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) f r = Some u2 /\
          (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) u1 u2.

(* pun_step_onto_HRA. Plain words: the same as HRG for each null x.att of
   Delta_M(J): h'^b's image is Pi's attribute att at a, pic_eq to
   f(x.att).
   Comes from: as HRG, plus pfs_row_entries / pi_img_sorted for the
   attribute table entry at a (po_atts) being alpha's image of the null
   xg.att of Delta_M(y t).
   Size: ~200 lines. *)
Definition pun_step_onto_HRA : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (x : nat) (att : Att2) (ty : Ty),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ)) f ->
    Spec.base_term_type.maps_to
      (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) (inr (x, att)) ty ->
    exists u t,
      Spec.base_saturate.sat_repr JT x = Some u /\ (Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP) u t /\
      forall (h' : Spec.pi_universal.pu_hom En2 GenJ SkJ
                     (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)) a,
        (pun_inv_e java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT) f u a ->
        (Spec.pi_universal.pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o) h' JT x = Spec.pi_universal.pu_ok a ->
        exists u1 u2,
          (Spec.pi_universal.pu_flat_sk En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o) h' JT (inr (x, att)) = Spec.pi_universal.pu_ok u1 /\
          Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f (inr (x, att)) = Some u2 /\
          (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) u1 u2.

(* pun_step_onto_HE. Plain words: for valid f and a generator part hg
   that sends each generator g of J to a row (t, j) that is T_g
   (pun_inv), the built h = pun_onto_h hg f (nulls s |-> f(inl s))
   satisfies J's equations in Pi_M(I) (third clause of pun_hom_valid).
   This is the direct lemma: pun_eval_sound(_wide) cannot give it, it
   assumes it. Reason: pun_eval_path gives every path of J a row with
   pun_inv; for an entity equation l = r of J, the rows of l and r are
   T_l and T_r, and T_l ~ T_r (l, r provably equal in J, so their grafts
   name the same J rows), so they are equal by pun_step_rows_unique_pic;
   for a type equation, evaluate both sides: attributes via HRA-style
   facts become f's images of nulls x.att of Delta_M(J), nulls via
   f(inl s), typeside symbols commute; then f's validity (Delta_M(J)'s
   equations hold under f, pic_eq) closes it.
   Note: the earlier HE hypothesis of pun_onto_from_inv quantifies over
   every hg with only (HG); that is false when J has an entity equation
   g1 = g2 (two arbitrary rows need not agree), so the assembly uses a
   copy of pun_onto_from_inv whose HE also gets pun_inv at generators.
   Size: ~450 lines. *)
Definition pun_step_onto_HE : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (hg : list (GenJ * (En2 * nat)))
      (e : Spec.base_instance.inst_eq V Ty Sym Fk2 Att2 GenJ SkJ Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ)) f ->
    (forall g t,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
       exists j alpha,
         Spec.base_saturate.key_lookup GenJ_eq_dec g hg = Some (t, j)
         /\ Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha
         /\ (pun_inv_e java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT) f (Spec.base_term.t_gen g) (t, j)) ->
    In e (Spec.base_instance.inst_eqs JP) ->
    exists a b,
      (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o) (Proofs.pi_universal_nodup_onto.pun_onto_h hg f)
        (Spec.base_instance.ieq_lhs e) = Spec.pi_universal.pu_ok a /\
      (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o) (Proofs.pi_universal_nodup_onto.pun_onto_h hg f)
        (Spec.base_instance.ieq_rhs e) = Spec.pi_universal.pu_ok b /\
      (Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP) a b.

(* ================================================================== *)
(* Naturality in J.                                                    *)
(* ================================================================== *)

(* pun_step_nat_Trow. Plain words (HTrow of pnn_hk_valid): a valid h
   sends a J-term of entity sort en (pu_sort_with JP []) to a row
   (en, j) of Pi_M(I).
   Comes from: induction on the term (an entity term is a path, pun_ent_on),
   pun_eval_path with INV = "row exists at that entity", pfc_step_exists.
   Size: ~150 lines. *)
Definition pun_step_nat_Trow : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) (en : En2),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    (Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) u = Some (inr en) ->
    exists j alpha,
      (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o) h u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (en, j))
      /\ Spec.pi_universal.pu_row En2_eq_dec o (en, j) = Some alpha.

(* pun_step_nat_Ttm. Plain words (HTtm of pnn_hk_valid): a valid h
   sends a J-term of type ty to a term of I of pic_sort ty.
   Comes from: induction on the term; nulls by pun_hom_valid's second
   clause; attributes via po_atts sorts (pi_img_sorted_proof,
   delta_null_types_proof) widened to pic_sort; typeside symbols and
   external values by pic_sort's kb_sort clauses (the accepted values of
   the whole term are declared: needs the declared-list lemma, pic_sort
   of a subterm with fewer declared values -> pic_sort of the whole).
   SUSPECT: external values of J at a type whose Obj is accepted in J's
   reading (pu_sort_with JP []) but where I's java_tys entry differs --
   both use the same java_tys/obj_test, so it should be fine.
   Size: ~300 lines. *)
Definition pun_step_nat_Ttm : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) (ty : Ty),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    (Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) u = Some (inl ty) ->
    exists w,
      (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o) h u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm w)
      /\ (Spec.pi_inst_complete.pic_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) w = Some (inl ty).

(* pun_step_nat_on. Plain words (HON of pnn_hk_valid): every equation of
   J' mentions only generators and labelled nulls of J'.
   Comes from: inst_wf KP (pu_setting_K's second conjunct) via
   Proofs.base_instance_check / sort-check lemmas (a term with a sort
   in KP's collage uses only KP's gens and sks; cf. pun_ent_on).
   Size: ~80 lines. *)
Definition pun_step_nat_on : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y})
      (SkK_eq_dec : forall x y : SkK, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (dK : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenK SkK Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenK SkK Obj))
      (fuelK : nat)
      (KP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
      (KT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
      (KA : Spec.base_talg.talg V Ty Sym SkK Att2 Obj)
      (DK : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkK Att2 Obj)
      ,
    Spec.pi_universal.pu_setting_K java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec
      SkK_eq_dec Obj_eq_dec M dK fuelK KP KT KA DK ->
    forall e, In e (Spec.base_instance.inst_eqs KP) ->
      Proofs.pi_universal.pu_tm_on
        (fun g => exists en, Spec.base_term_type.maps_to (Spec.base_instance.inst_gens KP) g en)
        (fun s => exists ty, Spec.base_term_type.maps_to (Spec.base_instance.inst_sks KP) s ty)
        (Spec.base_instance.ieq_lhs e)
      /\ Proofs.pi_universal.pu_tm_on
        (fun g => exists en, Spec.base_term_type.maps_to (Spec.base_instance.inst_gens KP) g en)
        (fun s => exists ty, Spec.base_term_type.maps_to (Spec.base_instance.inst_sks KP) s ty)
        (Spec.base_instance.ieq_rhs e).

(* pun_step_nat_gens. Plain words: on every generator r = (s, x) of
   Delta_M(J'), (h o k)^b's image is pic_eq to f applied to
   Delta_M(k)'s image of r.
   Comes from: Proofs.delta_functor / delta_trans facts (Delta_M(k)(s, x)
   = (s, J's row of k(repr x))), pnn_transport (eval_{h o k} = eval_h o k),
   pun_eval_sound_wide (k(repr x) and the repr of its J row evaluate to
   the same row), pu_flat_gen unfolded on both sides.
   Size: ~250 lines. *)
Definition pun_step_nat_gens : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y})
      (SkK_eq_dec : forall x y : SkK, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (dK : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenK SkK Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenK SkK Obj))
      (fuelK : nat)
      (KP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
      (KT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
      (KA : Spec.base_talg.talg V Ty Sym SkK Att2 Obj)
      (DK : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkK Att2 Obj)
      (k : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 GenK SkK GenJ SkJ Obj)
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (dk : Spec.delta_trans.delta_trans_out V Ty Sym En1 Fk1 Att1 SkK SkJ Att2 Obj)
      (hk : Spec.pi_universal.pu_hom En2 GenK SkK
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (fk : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkK Att2)
             Gen Sk Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    Spec.pi_universal.pu_setting_K java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec
      SkK_eq_dec Obj_eq_dec M dK fuelK KP KT KA DK ->
    (Spec.pi_universal.pu_tf_valid GenK_eq_dec SkK_eq_dec (Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) KP JP) k ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h = Spec.pi_universal.pu_ok f ->
    (Spec.delta_trans.delta_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenK SkK GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M) k KT KA JT JA = Spec.delta_trans.dtr_ok dk ->
    (Spec.pi_universal.pu_precomp En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec o KP) h k = Spec.pi_universal.pu_ok hk ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenK_eq_dec SkK_eq_dec IP o KP) hk ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec IP o KT (Spec.delta_inst.dlo_pres DK)) hk = Spec.pi_universal.pu_ok fk ->
    forall r en,
      Spec.base_term_type.maps_to
        (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DK)) r en ->
      exists w u1 u2,
        Spec.base_transform.tf_gen_img (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) (Spec.delta_trans.dto_trans dk) r = Some w
        /\ Spec.base_transform.tf_gen_img (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) fk r = Some u1
        /\ Spec.base_transform.tf_apply (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f w = inl u2
        /\ (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) u1 u2.

(* pun_step_nat_sks. Plain words: the same for every labelled null y of
   Delta_M(J') (inl s: k's image of s evaluated under h, against f
   applied to Delta_M(k)'s image; inr (x, att): Pi's attribute at the
   row of x under h o k).
   Comes from: as pun_step_nat_gens, plus f's validity on the equations
   of Delta_M(J) (to rewrite f applied to Delta_M(k)(s) when k(s) is a
   compound J-term: tf_apply f commutes with typeside symbols and
   attributes up to pic_eq).
   SUSPECT: tf_apply f w for w a compound term of Delta_M(J) must equal
   (inl) the evaluation; tf_apply returns inr on a missing image, so
   all of Delta_M(k)'s image symbols must be in f's keys.
   Size: ~350 lines. *)
Definition pun_step_nat_sks : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y})
      (SkK_eq_dec : forall x y : SkK, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (dK : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenK SkK Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenK SkK Obj))
      (fuelK : nat)
      (KP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
      (KT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
      (KA : Spec.base_talg.talg V Ty Sym SkK Att2 Obj)
      (DK : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkK Att2 Obj)
      (k : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 GenK SkK GenJ SkJ Obj)
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj)
      (dk : Spec.delta_trans.delta_trans_out V Ty Sym En1 Fk1 Att1 SkK SkJ Att2 Obj)
      (hk : Spec.pi_universal.pu_hom En2 GenK SkK
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (fk : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkK Att2)
             Gen Sk Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    Spec.pi_universal.pu_setting_K java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec
      SkK_eq_dec Obj_eq_dec M dK fuelK KP KT KA DK ->
    (Spec.pi_universal.pu_tf_valid GenK_eq_dec SkK_eq_dec (Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) KP JP) k ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h = Spec.pi_universal.pu_ok f ->
    (Spec.delta_trans.delta_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenK SkK GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M) k KT KA JT JA = Spec.delta_trans.dtr_ok dk ->
    (Spec.pi_universal.pu_precomp En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec o KP) h k = Spec.pi_universal.pu_ok hk ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenK_eq_dec SkK_eq_dec IP o KP) hk ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec IP o KT (Spec.delta_inst.dlo_pres DK)) hk = Spec.pi_universal.pu_ok fk ->
    forall y ty,
      Spec.base_term_type.maps_to
        (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DK)) y ty ->
      exists w u1 u2,
        Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkK_eq_dec) (Spec.delta_trans.dto_trans dk) y = Some w
        /\ Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkK_eq_dec) fk y = Some u1
        /\ Spec.base_transform.tf_apply (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f w = inl u2
        /\ (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) u1 u2.
