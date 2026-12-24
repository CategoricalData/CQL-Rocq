(* sd-natural: the gap G3L split into lemma-sized steps.

   Target: Proofs.sd_nat_lits_gaps.sdnl_gap_sigma_valid (G3L): when
   sigma_trans finishes with s, the transform T = sto_trans s from
   P1 = Sigma_M(I1) to P2 = Sigma_M(I2) is valid in the sense of
   Spec.sd_natural_lits.sdn_tf_valid_lits.

   Steps (each a closed Prop; the assembly sdnl_g3_assembly at the end
   proves G3L from them, Qed, no axioms):
     step_shape      sigma_trans finishes -> P1, P2 are sigma_pres of
                     I1, I2, and T's images are h's images translated
                     (PROVED here: sdnl_g3_step_shape_proof)
     step_pres_keys  what sigma_pres keeps: null list, generator keys,
                     the entity of a generator, the equations
     step_names      translation keeps "names only declared gens/nulls"
     step_sort_decl  translation keeps sorts, I -> Sigma_M(I), in the
                     theories with explicit lists of declared literals
     step_lits_incl  the accepted literals of v are among those of its
                     translation
     step_eq_names   an equation of a well-formed instance names only
                     its own generators and nulls
     step_commute    tf_apply T (M v) = M (tf_apply h v)
     step_eq         translation keeps pu_eq_with, I -> Sigma_M(I)
                     (the equations conjunct; isolated, see its comment)
   Conjunct by conjunct of sdn_tf_valid_lits T:
     total       step_shape, step_pres_keys
     names       step_shape, step_pres_keys, step_names
     gen sorts   step_shape, step_pres_keys, step_sort_decl, step_lits_incl
     null sorts  step_shape, step_pres_keys, step_sort_decl, step_lits_incl
     equations   step_shape, step_pres_keys, step_eq_names, step_commute,
                 step_eq
   sdnl_g3_assembly' is the assembly with step_shape discharged.
   Steps 2-7 are proved in their own files (Proofs/sd_nat_lits_g3_*.v).
   step_eq is false as stated; see its comment.
   Only step_eq is about provability, so a refutation of the equations
   conjunct can only hit step_eq; every other step stays as it is. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_mapping Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_transform
  Spec.sigma_pres Spec.pi_inst.
From CqlCoq Require Spec.sigma_trans Spec.sd_natural Spec.sd_natural_lits
  Spec.pi_universal Spec.map_respects_lits Spec.base_transform_id_comp
  Spec.base_transform_check Spec.base_instance_check
  Proofs.sd_nat_lits_gaps Proofs.sigma_trans Proofs.sigma_tables.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

(* ------------------------------------------------------------------ *)
(* Step 1. Shape of a finished sigma_trans.                            *)
(* ------------------------------------------------------------------ *)

(* Mirror: Proofs/sigma_trans.v (sigma_trans_ok_iff_proof,
   sigma_trans_gen_img_proof, sigma_trans_sk_img_proof) and
   Proofs.sigma_tables.sigma_tables_ok_iff_proof (first conjunct:
   sigma_pres M I = sp_ok (sgt_out_pres o)); has_key -> In _ (map fst _)
   by in_map. *)
Definition sdnl_g3_step_shape : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
         (fuel2 : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
         (s : Spec.sigma_trans.sigma_trans_out V Ty Sym En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj),
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o1 d1 fuel1 o2 d2 fuel2 M h = Spec.sigma_trans.str_ok s ->
    sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M (tf_src h)
      = sp_ok (tf_src (Spec.sigma_trans.sto_trans s)) /\
    sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M (tf_dst h)
      = sp_ok (tf_dst (Spec.sigma_trans.sto_trans s)) /\
    (forall g, has_key (inst_gens (tf_src h)) g ->
       exists v u,
         tf_gen_img Gen1_eq_dec h g = Some v /\
         map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok u /\
         tf_gen_img Gen1_eq_dec (Spec.sigma_trans.sto_trans s) g = Some u) /\
    (forall k, has_key (inst_sks (tf_src h)) k ->
       exists v u,
         tf_sk_img Sk1_eq_dec h k = Some v /\
         map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok u /\
         tf_sk_img Sk1_eq_dec (Spec.sigma_trans.sto_trans s) k = Some u).

(* Step 1 is short enough to prove here. *)
Lemma sdnl_g3_step_shape_proof : sdnl_g3_step_shape.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h s Hst.
  destruct (proj1 (Proofs.sigma_trans.sigma_trans_ok_iff_proof
                     _ _ _ _ _ _ _ _ _ _ _ _ _ _
                     V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
                     Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                     Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                     o1 d1 fuel1 o2 d2 fuel2 M h s) Hst)
    as [Ht1 [Ht2 [Hs [Hd _]]]].
  pose proof (proj1 (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
                     _ _ _ _ _ _ _ _ _ _ _ _
                     V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
                     Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                     Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                     o1 d1 fuel1 M (tf_src h) _) Ht1)) as Hp1.
  pose proof (proj1 (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
                     _ _ _ _ _ _ _ _ _ _ _ _
                     V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
                     Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                     Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                     o2 d2 fuel2 M (tf_dst h) _) Ht2)) as Hp2.
  split; [rewrite Hs; exact Hp1|].
  split; [rewrite Hd; exact Hp2|].
  split.
  - intros g [en Hin].
    exact (Proofs.sigma_trans.sigma_trans_gen_img_proof
             _ _ _ _ _ _ _ _ _ _ _ _ _ _
             V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
             Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
             Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
             o1 d1 fuel1 o2 d2 fuel2 M h s g Hst
             (in_map fst _ (g, en) Hin)).
  - intros k [ty Hin].
    exact (Proofs.sigma_trans.sigma_trans_sk_img_proof
             _ _ _ _ _ _ _ _ _ _ _ _ _ _
             V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
             Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
             Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
             o1 d1 fuel1 o2 d2 fuel2 M h s k Hst
             (in_map fst _ (k, ty) Hin)).
Qed.

(* ------------------------------------------------------------------ *)
(* Step 2. What sigma_pres keeps.                                      *)
(* ------------------------------------------------------------------ *)

(* Mirror: Proofs.sigma_pres.sigma_pres_ok_iff_proof (the Forall2 forms
   of gens and eqs), then list facts: Forall2 with equal first
   components keeps keys both ways, and the first entry of a key sits at
   the same position on both sides (maps_to = l1 ++ (k,v):: l2 with
   no_key l1 k; split the Forall2 at l1, Forall2_app_inv_l).  The eqs
   part is Forall2 -> In on the right gives a partner on the left. *)
Definition sdnl_g3_step_pres_keys : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj),
    sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I = sp_ok J ->
    inst_sks J = inst_sks I /\
    (forall g, has_key (inst_gens J) g -> has_key (inst_gens I) g) /\
    (forall g, has_key (inst_gens I) g -> has_key (inst_gens J) g) /\
    (forall g en, maps_to (inst_gens J) g en ->
       exists e, maps_to (inst_gens I) g e /\
                 map_en_img En1_eq_dec M e = Some en) /\
    (forall q', In q' (inst_eqs J) ->
       exists q, In q (inst_eqs I) /\
         map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q)
           = tr_ok (ieq_lhs q') /\
         map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q)
           = tr_ok (ieq_rhs q')).

(* ------------------------------------------------------------------ *)
(* Step 3. Translation keeps the names of a term.                      *)
(* ------------------------------------------------------------------ *)

(* Induction on v (term_fold is tm_names_in; nested list for t_sym, as
   in Proofs/sd_nat_lits_gaps.v sdng4_main).  t_gen / t_sk translate to
   themselves; t_fk goes to apply_path path r (names of r); t_att goes
   to term_subst1 x r (sch_term_lift t), whose generators and nulls are
   those of r (sch_term_lift has none: an attribute image is a schema
   term).  Mirror for the apply_path / term_subst1 cases:
   Proofs/map_trans_respects_core.v (its sort lemmas walk the same
   cases). *)
Definition sdnl_g3_step_names : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (gs : list (Gen * En1)) (gs' : list (Gen * En2))
         (ss : list (Sk * Ty))
         (v : term V Ty Sym Fk1 Att1 Gen Sk Obj)
         (u : term V Ty Sym Fk2 Att2 Gen Sk Obj),
    (forall g, has_key gs g -> has_key gs' g) ->
    Spec.base_transform_id_comp.tm_names_in gs ss v ->
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok u ->
    Spec.base_transform_id_comp.tm_names_in gs' ss u.

(* ------------------------------------------------------------------ *)
(* Step 4. Translation keeps sorts, with declared literals.            *)
(* ------------------------------------------------------------------ *)

(* v has sort srt in I's collage with the literals L declared; its
   translation u has the image sort (entity e |-> M(e), type unchanged)
   in J = Sigma_M(I)'s collage with L' declared, when L' holds L and
   the accepted literals of u (those of M's attribute images that the
   translation brings in).
   Mirror: Proofs/sigma_pw_trans_sort.v (sigma_pw_trans_sort_pres, the
   plain I -> Sigma_M(I) sort transport) with the theory read at
   pi_dec_collage _ L (pi_declare is with_vals, Spec.sigma_types_iff;
   symbol lookups of the declared theory: Proofs/map_trans_respects_
   tables.v ks_wv_mono and the kb_sort intro/inversion lemmas there);
   the attribute case as Proofs/map_trans_respects_core.v (sorted
   attribute image, term_subst1 keeps sorts).  Proofs/sd_nat_lits_g6p.v
   g6p_transport does the same walk for a transform in a declared
   theory. *)
Definition sdnl_g3_step_sort_decl : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (L L' : list (Obj * Ty))
         (v : term V Ty Sym Fk1 Att1 Gen Sk Obj)
         (u : term V Ty Sym Fk2 Att2 Gen Sk Obj),
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (map_src M) I ->
    sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I = sp_ok J ->
    incl L L' ->
    incl (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
            (sig_sorts (col_sig (inst_collage J))) [u]) L' ->
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok u ->
    (forall e e',
       sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
         (col_theory (pi_dec_collage I L)) [] v = Some (inr e) ->
       map_en_img En1_eq_dec M e = Some e' ->
       sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
         Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
         (col_theory (pi_dec_collage J L')) [] u = Some (inr e')) /\
    (forall ty,
       sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
         (col_theory (pi_dec_collage I L)) [] v = Some (inl ty) ->
       sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
         Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
         (col_theory (pi_dec_collage J L')) [] u = Some (inl ty)).

(* ------------------------------------------------------------------ *)
(* Step 5. Translation keeps the accepted literals of a term.          *)
(* ------------------------------------------------------------------ *)

(* Every literal (o, ty) of v is a literal of u (term_objs; t_obj
   translates to itself, t_fk/t_att keep the argument's literals inside
   apply_path / term_subst1), and the declared type sorts of I's and
   J's collages are the same (both are the sorts of the one typeside:
   sch_ts (map_src M) = sch_ts (map_dst M) from sdn_mapping_ok,
   inst_sch I = map_src M from sdn_inst_on, inst_sch J = map_dst M from
   sigma_pres_ok_iff), so pu_obj_accepted agrees.  Mirror for the
   literal bookkeeping: Proofs/declare_monotone.v and
   Proofs/sd_univ_lits_fs_tail.v (pu_term_values lemmas).
   The step requires each v to have a sort
   (pu_sort_with I [] v <> None).  Without it the step is false: for
   v = t_att a (t_obj o ty) (ill-sorted) and a constant attribute image
   t_obj o' ty, the literal (o,ty) of v is lost.  In a sorted term an
   attribute's argument is entity-sorted and holds no literal. *)
Definition sdnl_g3_step_lits_incl : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (vs : list (term V Ty Sym Fk1 Att1 Gen Sk Obj))
         (us : list (term V Ty Sym Fk2 Att2 Gen Sk Obj)),
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    inst_sch I = map_src M ->
    sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I = sp_ok J ->
    Forall2 (fun v u =>
               map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok u)
      vs us ->
    Forall (fun v =>
              Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec En1_eq_dec I [] v <> None) vs ->
    incl (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
            (sig_sorts (col_sig (inst_collage I))) vs)
         (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
            (sig_sorts (col_sig (inst_collage J))) us).

(* ------------------------------------------------------------------ *)
(* Step 6. Equations of a well-formed instance use its own names.      *)
(* ------------------------------------------------------------------ *)

(* inst_wf's last conjunct: each side of each equation has a sort in
   I's declarations (ic_eq_wf / ic_has_sort), and has_sort of t_gen g
   (t_sk k) needs g (k) declared in inst_gens I (inst_sks I).  Induction
   on the has_sort derivation (or on the term with has_sort inversion).
   Mirror: Proofs/base_instance_check.v (ic_has_sort facts) and the
   has_sort inversions of Proofs/base_term_type.v. *)
Definition sdnl_g3_step_eq_names : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (q : inst_eq V Ty Sym Fk Att Gen Sk Obj),
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    In q (inst_eqs I) ->
    Spec.base_transform_id_comp.tm_names_in (inst_gens I) (inst_sks I)
      (ieq_lhs q) /\
    Spec.base_transform_id_comp.tm_names_in (inst_gens I) (inst_sks I)
      (ieq_rhs q).

(* ------------------------------------------------------------------ *)
(* Step 7. Applying T after translating = translating after h.         *)
(* ------------------------------------------------------------------ *)

(* T sends every declared generator / null g to M(h(g)).  For a term a
   naming only declared ones, with M(a) = a' and h(a) = l0:
   T(a') = l and M(l0) = l.  Induction on a; t_fk: tf_apply commutes
   with apply_path; t_att: tf_apply T (term_subst1 x r (lift t))
   = term_subst1 x (tf_apply T r) (lift t), since tf_apply fixes
   variables and a lifted schema term has no generator or null.
   Mirror: Proofs/sigma_pw_trans_prov.v (apply_path lemmas ap_fk etc.)
   and the tf_apply/substitution lemmas of
   Proofs/prov_eq_transform_cong.v. *)
Definition sdnl_g3_step_commute : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
         (T : transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
         (G : list (Gen1 * En1)) (Ss : list (Sk1 * Ty))
         (a : term V Ty Sym Fk1 Att1 Gen1 Sk1 Obj)
         (a' : term V Ty Sym Fk2 Att2 Gen1 Sk1 Obj)
         (l0 : term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj),
    (forall g, has_key G g ->
       exists v u,
         tf_gen_img Gen1_eq_dec h g = Some v /\
         map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok u /\
         tf_gen_img Gen1_eq_dec T g = Some u) ->
    (forall k, has_key Ss k ->
       exists v u,
         tf_sk_img Sk1_eq_dec h k = Some v /\
         map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok u /\
         tf_sk_img Sk1_eq_dec T k = Some u) ->
    Spec.base_transform_id_comp.tm_names_in G Ss a ->
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a = tr_ok a' ->
    tf_apply Gen1_eq_dec Sk1_eq_dec h a = inl l0 ->
    exists l,
      tf_apply Gen1_eq_dec Sk1_eq_dec T a' = inl l /\
      map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M l0 = tr_ok l.

(* ------------------------------------------------------------------ *)
(* Step 8. Translation keeps provable equality with declared literals. *)
(* ------------------------------------------------------------------ *)

(* THE EQUATIONS CONJUNCT, isolated.  a = b provable in I with the
   accepted literals of a, b declared; then M(a) = M(b) provable in
   J = Sigma_M(I) with the accepted literals of M(a), M(b) declared.
   Induction on the provable derivation: typeside equations stay,
   instance equations go to J's (sigma_pres), schema equations of S go
   through map_respects_lits, congruence / transitivity are rebuilt.
   The weak point: map_respects_lits proves a translated S-equation in T's collage
   with the literals of THAT equation declared, and a transitivity step
   in I may pass through a term whose literals occur in neither a nor b
   (declared there only because the derivation sits in I's theory with
   lits(a, b)); on J's side those literals need not be in
   lits(M(a), M(b)).  This is why the step is false as stated: G3L is
   false (Proofs/sd_nat_lits_g3k_iface.v) and steps 1-7 are proved.
   That file replaces this step by sdnl_g3_step_eq_K, which keeps the
   literals K of M's attribute images and of the translated S-equations
   declared on the target side.
   Mirror for the transport into pi_dec_collage J (lits(M a, M b) ++ K): Proofs/sigma_pointwise_types_pres.v (pa_pres_core:
   the same induction with lit_provable / with_lits and an existential
   L2), Proofs/map_trans_respects_core.v (main lemma: any context, any
   sort), Proofs/sigma_pw_trans_prov.v (plain I -> Sigma_M(I)
   provability), Proofs/prov_eq_cong_declared.v (declared lists through
   pcd_with_objs), Proofs/declare_monotone.v (adding literals);
   see also Proofs/sd_valid_uresp_*.v. *)
Definition sdnl_g3_step_eq : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (a b : term V Ty Sym Fk1 Att1 Gen Sk Obj)
         (a' b' : term V Ty Sym Fk2 Att2 Gen Sk Obj),
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (map_src M) I ->
    sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I = sp_ok J ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec I [] a b ->
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a = tr_ok a' ->
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M b = tr_ok b' ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En2_eq_dec J [] a' b'.

(* ------------------------------------------------------------------ *)
(* Assembly.                                                           *)
(* ------------------------------------------------------------------ *)

Lemma sdnl_g3_maps_to_in {K X : Type} (l : list (K * X)) k x :
  maps_to l k x -> In (k, x) l.
Proof.
  intros [l1 [l2 [E _]]]. rewrite E. apply in_or_app. right. left.
  reflexivity.
Qed.

(* Steps 4 and 5 give the sort transport at pu_sort_with. *)
Lemma sdnl_g3_sort_with :
  sdnl_g3_step_sort_decl -> sdnl_g3_step_lits_incl ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (v : term V Ty Sym Fk1 Att1 Gen Sk Obj)
         (u : term V Ty Sym Fk2 Att2 Gen Sk Obj),
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (map_src M) I ->
    sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I = sp_ok J ->
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok u ->
    (forall e e',
       Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         En1_eq_dec I [] v = Some (inr e) ->
       map_en_img En1_eq_dec M e = Some e' ->
       Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         En2_eq_dec J [] u = Some (inr e')) /\
    (forall ty,
       Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         En1_eq_dec I [] v = Some (inl ty) ->
       Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         En2_eq_dec J [] u = Some (inl ty)).
Proof.
  intros S4 S5 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var M I J v u Hm Hon Hsp Htr.
  assert (Hinc : Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En1_eq_dec I [] v <> None -> incl
    (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
       (sig_sorts (col_sig (inst_collage I))) [v])
    (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
       (sig_sorts (col_sig (inst_collage J))) [u])).
  { intros Hs. apply (S5 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
             Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
             java_tys obj_test fk_var M I J [v] [u] Hm (proj1 Hon) Hsp).
    - constructor; [exact Htr | constructor].
    - constructor; [exact Hs | constructor]. }
  split.
  - intros e e' Hse Hme.
    assert (Hs : Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En1_eq_dec I [] v <> None) by (rewrite Hse; discriminate).
    destruct (S4 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var M I J
                _ _ v u Hm Hon Hsp (Hinc Hs) (incl_refl _) Htr) as [He _].
    revert Hse. unfold Spec.pi_universal.pu_sort_with,
      Spec.pi_universal.pu_th_with. rewrite !app_nil_l. intros Hse.
    exact (He e e' Hse Hme).
  - intros ty Hst.
    assert (Hs : Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En1_eq_dec I [] v <> None) by (rewrite Hst; discriminate).
    destruct (S4 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var M I J
                _ _ v u Hm Hon Hsp (Hinc Hs) (incl_refl _) Htr) as [_ Ht].
    revert Hst. unfold Spec.pi_universal.pu_sort_with,
      Spec.pi_universal.pu_th_with. rewrite !app_nil_l. intros Hst.
    exact (Ht ty Hst).
Qed.

Lemma sdnl_g3_assembly :
  sdnl_g3_step_shape ->
  sdnl_g3_step_pres_keys ->
  sdnl_g3_step_names ->
  sdnl_g3_step_sort_decl ->
  sdnl_g3_step_lits_incl ->
  sdnl_g3_step_eq_names ->
  sdnl_g3_step_commute ->
  sdnl_g3_step_eq ->
  Proofs.sd_nat_lits_gaps.sdnl_gap_sigma_valid.
Proof.
  intros S1 S2 S3 S4 S5 S6 S7 S8.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec java_tys obj_test fk_var o1 d1 fuel1 o2 d2 fuel2
    M h s Hm Hresp Hon1 Hon2 Hh _ _ Hst.
  destruct (S1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
              Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
              o1 d1 fuel1 o2 d2 fuel2 M h s Hst)
    as [Hp1 [Hp2 [Hgi Hsi]]].
  set (T := Spec.sigma_trans.sto_trans s) in *.
  destruct (S2 _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen1_eq_dec M _ _ Hp1)
    as [Hsk1 [Hk1 [_ [Hmt1 Heq1]]]].
  destruct (S2 _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen2_eq_dec M _ _ Hp2)
    as [Hsk2 [_ [Hk2 _]]].
  destruct Hh as [[Htg Hts] [[Hng Hns] [Hsg [Hss Hre]]]].
  (* The image of a declared generator / null of P1 under T. *)
  assert (Gimg : forall g v, has_key (inst_gens (tf_src T)) g ->
            tf_gen_img Gen1_eq_dec T g = Some v ->
            exists v0, has_key (inst_gens (tf_src h)) g /\
              tf_gen_img Gen1_eq_dec h g = Some v0 /\
              map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v0 = tr_ok v).
  { intros g v Hg Hv. pose proof (Hk1 g Hg) as Hg0.
    destruct (Hgi g Hg0) as [v0 [u [H1 [H2 H3]]]].
    rewrite Hv in H3. injection H3 as <-. exists v0. auto. }
  assert (Simg : forall k v, has_key (inst_sks (tf_src T)) k ->
            tf_sk_img Sk1_eq_dec T k = Some v ->
            exists v0, has_key (inst_sks (tf_src h)) k /\
              tf_sk_img Sk1_eq_dec h k = Some v0 /\
              map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v0 = tr_ok v).
  { intros k v Hk Hv. rewrite Hsk1 in Hk.
    destruct (Hsi k Hk) as [v0 [u [H1 [H2 H3]]]].
    rewrite Hv in H3. injection H3 as <-. exists v0. auto. }
  (* names of an image of h translate to names of P2 *)
  assert (Nm : forall v0 v,
            Spec.base_transform_id_comp.tm_names_in
              (inst_gens (tf_dst h)) (inst_sks (tf_dst h)) v0 ->
            map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v0 = tr_ok v ->
            Spec.base_transform_id_comp.tm_names_in
              (inst_gens (tf_dst T)) (inst_sks (tf_dst T)) v).
  { intros v0 v Hn Htr. rewrite Hsk2.
    exact (S3 _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Fk1_eq_dec Att1_eq_dec M
             _ _ _ v0 v Hk2 Hn Htr). }
  unfold Spec.sd_natural_lits.sdn_tf_valid_lits.
  split; [|split; [|split; [|split]]].
  - (* total *)
    split.
    + intros g Hg. destruct (Hgi g (Hk1 g Hg)) as [v0 [u [_ [_ H]]]].
      exists u. exact H.
    + intros k Hk. rewrite Hsk1 in Hk.
      destruct (Hsi k Hk) as [v0 [u [_ [_ H]]]]. exists u. exact H.
  - (* names *)
    split.
    + intros g v Hg Hv. destruct (Gimg g v Hg Hv) as [v0 [Hg0 [H1 H2]]].
      exact (Nm v0 v (Hng g v0 Hg0 H1) H2).
    + intros k v Hk Hv. destruct (Simg k v Hk Hv) as [v0 [Hk0 [H1 H2]]].
      exact (Nm v0 v (Hns k v0 Hk0 H1) H2).
  - (* generator sorts *)
    intros g en v Hmt Hv.
    assert (Hg : has_key (inst_gens (tf_src T)) g)
      by (exists en; exact (sdnl_g3_maps_to_in _ _ _ Hmt)).
    destruct (Gimg g v Hg Hv) as [v0 [_ [H1 H2]]].
    destruct (Hmt1 g en Hmt) as [e [Hme Hen]].
    pose proof (Hsg g e v0 Hme H1) as Hsrt.
    destruct (sdnl_g3_sort_with S4 S5 _ _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec
                Sk2_eq_dec Obj_eq_dec java_tys obj_test fk_var M _ _ v0 v
                Hm Hon2 Hp2 H2) as [He _].
    exact (He e en Hsrt Hen).
  - (* null sorts *)
    intros k ty v Hmt Hv.
    assert (Hk : has_key (inst_sks (tf_src T)) k)
      by (exists ty; exact (sdnl_g3_maps_to_in _ _ _ Hmt)).
    destruct (Simg k v Hk Hv) as [v0 [_ [H1 H2]]].
    rewrite Hsk1 in Hmt.
    pose proof (Hss k ty v0 Hmt H1) as Hsrt.
    destruct (sdnl_g3_sort_with S4 S5 _ _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec
                Sk2_eq_dec Obj_eq_dec java_tys obj_test fk_var M _ _ v0 v
                Hm Hon2 Hp2 H2) as [_ Ht].
    exact (Ht ty Hsrt).
  - (* equations *)
    intros q Hq.
    destruct (Heq1 q Hq) as [q0 [Hq0 [Hl Hr]]].
    destruct (Hre q0 Hq0) as [l0 [r0 [[Hl0 Hr0] Hpe]]].
    destruct (S6 _ _ _ _ _ _ _ _ _ _ java_tys obj_test _ q0
                (proj2 Hon1) Hq0) as [Nl Nr].
    destruct (S7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Fk1_eq_dec
                Att1_eq_dec Gen1_eq_dec Sk1_eq_dec M h T _ _ _ _ l0
                Hgi Hsi Nl Hl Hl0) as [l [HTl Hl']].
    destruct (S7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Fk1_eq_dec
                Att1_eq_dec Gen1_eq_dec Sk1_eq_dec M h T _ _ _ _ r0
                Hgi Hsi Nr Hr Hr0) as [r [HTr Hr']].
    exists l, r. split; [split; [exact HTl | exact HTr]|].
    exact (S8 _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
             En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
             Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
             fk_var M _ _ l0 r0 l r Hm Hresp Hon2 Hp2 Hpe Hl' Hr').
Qed.

(* The same, with step 1 discharged. *)
Lemma sdnl_g3_assembly' :
  sdnl_g3_step_pres_keys ->
  sdnl_g3_step_names ->
  sdnl_g3_step_sort_decl ->
  sdnl_g3_step_lits_incl ->
  sdnl_g3_step_eq_names ->
  sdnl_g3_step_commute ->
  sdnl_g3_step_eq ->
  Proofs.sd_nat_lits_gaps.sdnl_gap_sigma_valid.
Proof. exact (sdnl_g3_assembly sdnl_g3_step_shape_proof). Qed.

Print Assumptions sdnl_g3_assembly.
Print Assumptions sdnl_g3_step_shape_proof.
Print Assumptions sdnl_g3_assembly'.
