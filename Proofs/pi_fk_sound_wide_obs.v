(* Helpers for pi_fk_sound_wide: the
   observation half pfsw_obs_case reduced to two named premises.

   The reference value of a type-sorted side u of an equation at the row
   alpha of part P (entity t): u with its variable replaced by y(t)'s
   generator tt, translated into y(t)'s type algebra (trans_x on
   pp_ytab P), embedded into Delta_M(y(t)) (delta_embed), and sent into
   I by alpha's transform (tf_apply (pe_tf alpha)). This is the term the
   narrow route (comment above pfs_obs_case in Proofs/pi_fk_sound.v)
   calls tf_apply alpha (delta_embed (trans_x (lhs[gen]))).

   - pfsw_obs_eval_side (route steps 1-3): each type-sorted side
     evaluates (pfs_eval) to a term a, its reference value r exists, and
     a = r is provable in the wide reading.
   - pfsw_obs_ref_eq (route step 4): the reference values of the two
     sides of an observation equation are wide-equal.
   - pfsw_obs_case_from (route step 5, Qed): the two give pfsw_obs_case
     by symmetry and transitivity of lit_provable (lit_bridge, Qed), so
     the inhabitation premises of the narrow route are not needed here.
   No Admitted, no Axiom, no Parameter. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_fk_sound_wide Spec.pi_universal Spec.pi_inst
  Spec.pi_fk_sound Spec.sigma_pointwise Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_decide Spec.base_collage
  Spec.base_saturate_correct Spec.base_term_type Spec.base_schema_check
  Spec.base_talg Spec.delta_inst Spec.base_transform Spec.lit_bridge
  Spec.pi_plan_fixed_provable Spec.base_sig Spec.base_typeside.
From CqlCoq Require Proofs.lit_bridge Proofs.pi_fk_path_comp_reduce
  Proofs.pi_plan_fixed_provable Proofs.delta_null_types
  Proofs.pi_declared_accepted.

Set Warnings "-register-all".

(* r is the reference value of the side u (variable x) at the row alpha
   of part P. *)
Definition pfsw_ref
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
    (x : V) (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj)
    (r : term V Ty Sym Fk1 Att1 Gen Sk Obj) : Prop :=
  exists (l : Spec.base_talg.talg_term V Ty Sym Empty_set Att2 Obj)
         (b : term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Empty_set Att2) Obj),
    Spec.base_talg.trans_x Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      (Spec.pi_inst.pp_ytab P)
      (Spec.base_talg.subst1 V_eq_dec x
         (@t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt)
         (Spec.base_collage.col_sch_lift u))
    = Spec.base_talg.ta_ok l
    /\ Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
         Empty_set Obj l = Spec.delta_inst.dl_ok b
    /\ Spec.base_transform.tf_apply (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
         (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) (Spec.pi_inst.pe_tf alpha) b
       = inl r.

(* OPEN (route steps 1-3). A type-sorted side u of the equation e
   evaluates at (t, j) to a term a, and a is wide-equal to u's reference
   value at alpha in t's part. *)
Definition pfsw_obs_eval_side : Prop :=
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
    forall (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) (ty : Ty),
    Spec.base_schema_check.sch_has_sort java_tys obj_test
      (Spec.base_mapping.map_dst M) e u (Spec.base_term_type.s_ty ty) ->
    exists P a r,
      Spec.pi_universal.pu_part En2_eq_dec o t = Some P
      /\ Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o
           (Spec.base_schema.sch_eq_var e) (t, j) u
         = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm a)
      /\ pfsw_ref V_eq_dec En1_eq_dec Fk2_eq_dec Att2_eq_dec P alpha (Spec.base_schema.sch_eq_var e) u r
      /\ Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
           (Spec.base_saturate_correct.col_theory
              (Spec.base_collage.inst_collage IP))
           (Spec.sigma_pointwise.lit_ok java_tys obj_test
              (Spec.base_instance.inst_sch IP))
           [] a r.

(* OPEN (route step 4). The reference values of the two sides of an
   observation equation of T are wide-equal. Expected from
   delta_pres_obs_eqs_prep (D proves the translated sides, at w = t_gen
   tt), then carried into I along pe_tf alpha (wide reading). *)
Definition pfsw_obs_ref_eq : Prop :=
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
    forall P rl rr,
    Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
    pfsw_ref V_eq_dec En1_eq_dec Fk2_eq_dec Att2_eq_dec P alpha (Spec.base_schema.sch_eq_var e) (Spec.base_schema.sch_eq_lhs e) rl ->
    pfsw_ref V_eq_dec En1_eq_dec Fk2_eq_dec Att2_eq_dec P alpha (Spec.base_schema.sch_eq_var e) (Spec.base_schema.sch_eq_rhs e) rr ->
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
           (Spec.base_saturate_correct.col_theory
              (Spec.base_collage.inst_collage IP))
           (Spec.sigma_pointwise.lit_ok java_tys obj_test
              (Spec.base_instance.inst_sch IP))
           [] rl rr.

(* The observation half, as in Proofs/pi_fk_sound_wide.v's pfsw_obs_case. *)
Definition pfsw_obs_case_stmt : Prop :=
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
      Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o
        (Spec.base_schema.sch_eq_var e) (t, j)
        (Spec.base_schema.sch_eq_lhs e) = Spec.pi_universal.pu_ok a
      /\ Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o
           (Spec.base_schema.sch_eq_var e) (t, j)
           (Spec.base_schema.sch_eq_rhs e) = Spec.pi_universal.pu_ok b
      /\ Spec.pi_fk_sound_wide.pfsw_val_same java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec IP a b.

(* Route step 5: the chain eval(lhs) ~ ref(lhs) ~ ref(rhs) ~ eval(rhs). *)
Lemma pfsw_obs_case_from :
  pfsw_obs_eval_side -> pfsw_obs_ref_eq -> pfsw_obs_case_stmt.
Proof.
  intros Hev Href.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size
    M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen Hsort.
  pose proof Hsort as (ty & Hl & Hr).
  destruct (Hev V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
              cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
              dI dY fuel size M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen
              _ ty Hl) as (P1 & a & rl & HP1 & Hea & Hrl & Hwa).
  destruct (Hev V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
              cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
              dI dY fuel size M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen
              _ ty Hr) as (P2 & b & rr & HP2 & Heb & Hrr & Hwb).
  rewrite HP1 in HP2. injection HP2 as <-.
  pose proof (Href V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
              cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
              dI dY fuel size M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen Hsort
              P1 rl rr HP1 Hrl Hrr) as Hlr.
  exists (Spec.pi_universal.pv_tm a), (Spec.pi_universal.pv_tm b).
  split; [exact Hea |]. split; [exact Heb |].
  cbn [Spec.pi_fk_sound_wide.pfsw_val_same].
  apply (Proofs.lit_bridge.lit_provable_trans_proof _ _ _ _ _ _ _ _ _
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec En1_eq_dec _ _ _ a rl b Hwa).
  apply (Proofs.lit_bridge.lit_provable_trans_proof _ _ _ _ _ _ _ _ _
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec En1_eq_dec _ _ _ rl rr b Hlr).
  apply (Proofs.lit_bridge.lit_provable_sym_proof _ _ _ _ _ _ _ _ _
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec En1_eq_dec _ _ _ b rr Hwb).
Qed.

Print Assumptions pfsw_obs_case_from.

(* ------------------------------------------------------------------ *)
(* Route step 4 split: the D side (open) and the transport to I (Qed). *)
(* ------------------------------------------------------------------ *)

(* OPEN (route step 4, D side). At the row alpha of part P (entity t),
   the two sides of an observation equation, at y(t)'s generator tt,
   translate and embed as terms bl, br of D = dlo_pres (pp_delta P) that
   are provably equal in D (pu_eq_with D []), bl having a sort in D.
   Expected from Proofs.delta_pres_obs_eqs (dpoe_obs_eqs at w = t_gen
   tt; needs talg_nf (pp_ytab P) (t_gen tt) = Some x with x a row of t,
   and sch_side_is_entity lhs = false from the type sort), with
   trans_x / delta_embed being functions; the sort of bl in D from
   lit_provable_well_sorted through lit_bridge_pu_eq / lit_bridge_pu_sort
   on D with js = []. *)
Definition pfsw_obs_D : Prop :=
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
    forall P ll bl lr br,
    Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
    Spec.base_talg.trans_x Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      (Spec.pi_inst.pp_ytab P)
      (Spec.base_talg.subst1 V_eq_dec (Spec.base_schema.sch_eq_var e)
         (@t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt)
         (Spec.base_collage.col_sch_lift (Spec.base_schema.sch_eq_lhs e)))
    = Spec.base_talg.ta_ok ll ->
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj ll = Spec.delta_inst.dl_ok bl ->
    Spec.base_talg.trans_x Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      (Spec.pi_inst.pp_ytab P)
      (Spec.base_talg.subst1 V_eq_dec (Spec.base_schema.sch_eq_var e)
         (@t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt)
         (Spec.base_collage.col_sch_lift (Spec.base_schema.sch_eq_rhs e)))
    = Spec.base_talg.ta_ok lr ->
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj lr = Spec.delta_inst.dl_ok br ->
    (exists s,
       Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
         (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
         (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)) [] bl = Some s)
    /\ Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
         (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
         (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)) [] bl br.

(* Route step 4, transport (Qed): pi_kept_preserves_eqI_proof carries
   the D equation into I with po_declared o ++ ppf_d_values D declared;
   every one of those values is accepted by I's schema, so the result is
   the wide equation. No inhabitation premise is needed. *)
Lemma pfsw_obs_ref_eq_from : pfsw_obs_D -> pfsw_obs_ref_eq.
Proof.
  intros HD.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size
    M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen Hsort
    P rl rr HP (ll & bl & HtL & HeL & HaL) (lr & br & HtR & HeR & HaR).
  destruct (HD V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
              cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
              dI dY fuel size M IP o t j alpha e Hset Hnd1 Hnd2 Hrow Hin Hen Hsort
              P ll bl lr br HP HtL HeL HtR HeR) as ((s & Hs) & Heq).
  destruct Hset as (Hwf1 & _ & _ & _ & _ & Hsch & Hiwf & HdI & _ & Hpi).
  assert (HinA : In alpha (Spec.pi_inst.pp_elems P)).
  { unfold Spec.pi_universal.pu_row in Hrow. cbn [fst snd] in Hrow.
    rewrite HP in Hrow. exact (nth_error_In _ _ Hrow). }
  unfold Spec.pi_universal.pu_part in HP.
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts _ _ _ _ _ _ _ _ _ _ _ _ _
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpi HP)
    as (_ & HinP & _ & YA & Hdl).
  destruct (Proofs.delta_null_types.dnt_delta_out
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec _ _ Obj_eq_dec _ _ _ _ Hdl)
    as (HschD & _).
  assert (HwfI : Spec.base_schema_check.sch_wf java_tys obj_test
                   (Spec.base_instance.inst_sch IP)).
  { rewrite Hsch. exact Hwf1. }
  destruct (Proofs.pi_plan_fixed_provable.pi_kept_preserves_eqI_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test cls_enum V_eq_dec
              Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel
              size M IP o P alpha bl br s HdI HwfI Hiwf Hsch Hpi HinP HinA Hs Heq)
    as (u & u' & Hu & Hu' & Heqi & _).
  rewrite HaL in Hu. injection Hu as <-.
  rewrite HaR in Hu'. injection Hu' as <-.
  apply (proj2 (Proofs.lit_bridge.lit_bridge_pu_eq_proof _ _ _ _ _ _ _ _ _ _
           java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
           Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP rl rr)).
  eexists. split; [| exact Heqi].
  apply Forall_app. split.
  - apply Forall_forall. intros p Hp.
    apply (proj2 (Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof _ _ _ _ _ _ _ _
             java_tys obj_test Ty_eq_dec _ p)).
    exact (Proofs.pi_declared_accepted.pi_declared_accepted_proof
             _ _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test cls_enum V_eq_dec
             Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
             Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel
             size M IP o Hpi p Hp).
  - apply Forall_forall. intros p Hp.
    unfold Spec.pi_plan_fixed_provable.ppf_d_values,
      Spec.pi_universal.pu_term_values in Hp.
    apply filter_In in Hp. destruct Hp as (_ & Hacc).
    apply (proj2 (Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof _ _ _ _ _ _ _ _
             java_tys obj_test Ty_eq_dec _ p)).
    unfold Spec.lit_bridge.lb_accepted.
    unfold Spec.base_collage.inst_collage, Spec.base_collage.sch_collage in Hacc.
    cbn [Spec.base_collage.col_sig] in Hacc.
    rewrite HschD, <- Hsch in Hacc. exact Hacc.
Qed.

Print Assumptions pfsw_obs_ref_eq_from.
