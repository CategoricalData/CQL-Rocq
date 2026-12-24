(* Piece eval-coeval-chain-wf: the statement
   Spec.eval_coeval_chain_wf.coeval_chain_wf_equiv split into
   lemma-sized steps cwf_<name>, and the assembly cwf_assemble proved
   from them. The steps are NOT proved here.

   Route: the one of Proofs/eval_comp_law_coeval_iface.v (row
   eval-comp-law, steps ecl_cv_<name>), cut down to the part that gives
   ccc_equiv (the maps F, B, their equations and both round trips), and
   moved onto the hypotheses of coeval_chain_wf_equiv. The shared
   definitions ecl_cv_subst, ecl_cv_tr, ecl_cv_F, ecl_cv_B and the
   generic step ecl_cv_frozen_interp (proved:
   Proofs.eval_comp_law_coeval_s_frozen_interp.ecl_cv_frozen_interp_proof)
   are reused from that file.

   Differences from the ecl steps, and how each is bridged.
   (a) No run oc / o1: the statement gives Pc and P1 directly by their
       coeval_pres equations. Every ecl step proof uses oc / o1 only
       through an "ok_pres" lemma turning coeval_tables = cv_ok out into
       coeval_pres = ce_ok (cv_out_pres out); here that equation is a
       hypothesis. The deciders dc, d1 are never used by the ecl proofs
       and are gone. ecl_cv_sch, ecl_cv_sks, ecl_cv_map_valid,
       ecl_cv_tf_sort, ecl_cv_tf_round, ecl_cv_tables_iso are not needed
       (ccc_equiv is the presentation-level part only; inst_sks Pc = []
       and inst_sks P1 = [] are hypotheses).
   (b) ccc_query_ok's last clause says the FROM list of a block gives
       each variable one sort (sort-functional), where ecl_query_ok said
       NoDup (map fst (qb_from b)). query_comp dedups FROM lists
       (qc_dedup), so the composite side is the same; the bridge steps
       cwf_dedup_in, cwf_dedup_nodup, cwf_q1_vars_perm, cwf_struct and
       cwf_gen_uniq are the NoDup-free forms of the facts the ecl proofs
       took from NoDup (ecs_dedup_id, ecs_q1_vars_perm, ecs_struct,
       cv_F_sort_uniq / cv_kit_cv_gen_uniq).
   (c) Two query fuels q1fuel, q2fuel (ecl: one qfuel); no ecl step
       proof computes with the fuel.
   (d) ccc_decider_right and sd_natural.sdn_decider_right have the same
       body.
   (e) IJ's well-formedness is the one hypothesis inst_wf (ecl:
       inside ecl_inst_ok, with the decider and saturation facts).
   A step may take other steps as premises, written before its forall.
   Every concrete step has the binders of coeval_chain_wf_equiv copied
   verbatim, then the bundle cwf_ctx of its hypotheses. *)

From Stdlib Require Import List PeanoNat ZArith Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.rel_query.
From CqlCoq Require Spec.base_term_type Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_check
  Spec.base_schema_check Spec.eval_query_check
  Spec.eval_query_comp Spec.eval_coeval_pres Spec.eval_coeval
  Spec.base_instance_check Spec.eval_coeval_chain Spec.eval_coeval_chain_wf.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require Proofs.eval_comp_law_coeval_s_frozen_interp
  Proofs.eval_query_comp_decl.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The hypotheses of coeval_chain_wf_equiv, in its order.              *)
(* ------------------------------------------------------------------ *)

Definition cwf_ctx
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj) : Prop :=
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    ((q_src Q2 = q_dst Q1)
    /\ ((forall i j : nat, nm i = nm j -> i = j))
    /\ (Spec.eval_coeval_chain.ccc_query_ok java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
           Att2_eq_dec Obj_eq_dec d_of1 q1fuel fk_dv1 Q1)
    /\ (Spec.eval_coeval_chain.ccc_query_ok java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
           Att3_eq_dec Obj_eq_dec d_of2 q2fuel fk_dv2 Q2)
    /\ (Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
           entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
           Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q)
    /\ (Spec.eval_coeval_chain.ccc_entity_from Q1)
    /\ (Spec.eval_coeval_chain.ccc_entity_from Q2)
    /\ (Spec.eval_coeval_chain.ccc_empty_ts (q_src Q1))
    /\ (Spec.eval_coeval_chain.ccc_empty_ts (q_dst Q1))
    /\ (Spec.eval_coeval_chain.ccc_empty_ts (q_dst Q2))
    /\ (inst_sch IJ = q_dst Q2)
    /\ (Spec.base_instance_check.inst_wf java_tys obj_test IJ)
    /\ (inst_sks IJ = [])
    /\ (Spec.eval_coeval_chain.ccc_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En3_eq_dec dJ)
    /\ (saturate_inst En3_eq_dec Fk3_eq_dec Gen_eq_dec dJ jfuel IJ = run_ok JT)
    /\ (talg_of V_eq_dec Ty_eq_dec En3_eq_dec Sym_eq_dec Fk3_eq_dec Att3_eq_dec
           Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch IJ) (inst_collage IJ) JT
         = ta_ok JA)
    /\ (Spec.eval_coeval_chain.ccc_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec En2_eq_dec d2)
    /\ (Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
           NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
           Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec
           Obj_eq_dec o d2 fuel order2 reduction require fast XJ2 XQ2
           (inst_sch IJ) JT JA Q2
         = Spec.eval_coeval.cv_ok o2)
    /\ (Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen
           Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec
           Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch IJ) JT JA Q
         = Spec.eval_coeval_pres.ce_ok Pc)
    /\ (Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           (Spec.eval_coeval_pres.ce_gen V En3)
           (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
           Fk2_eq_dec Att2_eq_dec K3D Obj_eq_dec
           (inst_sch (Spec.eval_coeval.cv_out_pres o2))
           (Spec.eval_coeval.cv_out_tables o2) (Spec.eval_coeval.cv_out_talg o2) Q1
         = Spec.eval_coeval_pres.ce_ok P1)
    /\ (inst_sks Pc = [])
    /\ (inst_sks P1 = [])).

(* ------------------------------------------------------------------ *)
(* Generic bridge steps (NoDup-free forms of ecl helper facts).        *)
(* ------------------------------------------------------------------ *)

(* DEDUP_IN (mechanical, about 25 lines; induction on l). On a
   sort-functional list, qc_dedup keeps exactly the entries whose name is
   not in seen. *)
Definition cwf_dedup_in : Prop :=
  forall (V X : Type) (V_eq_dec : forall x z : V, {x = z} + {x <> z})
         (l : list (V * X)) (seen : list V) (v : V) (s : X),
    (forall (v0 : V) (s0 s0' : X), In (v0, s0) l -> In (v0, s0') l ->
       s0 = s0') ->
    (In (v, s) (Spec.eval_query_comp.qc_dedup V_eq_dec seen l)
     <-> (In (v, s) l /\ ~ In v seen)).

(* DEDUP_NODUP (mechanical, about 20 lines; induction on l, generalizing
   seen). qc_dedup's names are pairwise distinct and not in seen. *)
Definition cwf_dedup_nodup : Prop :=
  forall (V X : Type) (V_eq_dec : forall x z : V, {x = z} + {x <> z})
         (l : list (V * X)) (seen : list V),
    NoDup (map fst (Spec.eval_query_comp.qc_dedup V_eq_dec seen l))
    /\ (forall x, In x (map fst (Spec.eval_query_comp.qc_dedup V_eq_dec seen l))
          -> ~ In x seen).

(* Q1_VARS_PERM (mechanical, about 20 lines). ecs_q1_vars_perm of
   Proofs/eval_comp_law_s_split.v without NoDup: qc_q1_vars is a
   permutation of the deduplicated FROM list (copy its proof, without
   the ecs_dedup_id rewrite; qb_sks_of of the dedup is [] as the dedup
   is a sublist). *)
Definition cwf_q1_vars_perm : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 Obj : Type)
         (c1 : V * En1 -> V * En1 -> comparison)
         (cT : V * Ty -> V * Ty -> comparison)
         (dec : forall x y : V, {x = y} + {x <> y})
         (b : q_block V Ty En1 Sym Fk1 Att1 Obj),
    qb_sks_of (qb_from b) = [] ->
    Permutation (Spec.eval_query_comp.qc_q1_vars c1 cT dec b)
      (Spec.eval_query_comp.qc_dedup dec [] (qb_from b)).

(* STRUCT (medium, about 80 lines; premises DEDUP_IN, DEDUP_NODUP).
   ecs_struct of Proofs/eval_comp_law_s_split.v with NoDup of b2's FROM
   names replaced by sort-functional: the same conclusion. Copy its
   proof; where it rewrote qc_dedup away, use DEDUP_IN (membership) and
   DEDUP_NODUP (distinct names of gbs). *)
Definition cwf_struct : Prop :=
  cwf_dedup_in -> cwf_dedup_nodup ->
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
         (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (V_eq_dec   : forall x z : V,    {x = z} + {x <> z})
         (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
         (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
         (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z})
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (e : En3) (b2 : q_block V Ty En2 Sym Fk2 Att2 Obj)
         (ps : list ((V * V) * (En1 + Ty))),
    q_block_of En3_eq_dec Q2 e = Some b2 ->
    Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
      Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
      En2_eq_dec En3_eq_dec Q1 Q2 e = inl ps ->
    (forall (v : V) (s s' : En2 + Ty), In (v, s) (qb_from b2) ->
       In (v, s') (qb_from b2) -> s = s') ->
    qb_sks_of (qb_from b2) = [] ->
    exists gbs : list ((V * En2) * q_block V Ty En1 Sym Fk1 Att1 Obj),
      ps = Proofs.eval_query_comp_decl.qcd_psA V Ty En1 Sym Fk1 Att1 En2 Obj
             ent1_cmp entT_cmp V_eq_dec gbs
      /\ NoDup (map (fun pb => fst (fst pb)) gbs)
      /\ (forall pb, In pb gbs ->
            q_block_of En2_eq_dec Q1 (snd (fst pb)) = Some (snd pb)
            /\ In (fst (fst pb), inl (snd (fst pb))) (qb_from b2))
      /\ (forall v e', In (v, inl e') (qb_from b2) ->
            exists b1, In ((v, e'), b1) gbs).

(* GEN_UNIQ (mechanical, about 20 lines). cv_kit_cv_gen_uniq of
   Proofs/eval_comp_law_coeval_kit.v (via cv_F_sort_uniq of
   Proofs/eval_comp_law_coeval_s_F_sort.v) with sort-functional FROM
   lists for NoDup: a generator of a coeval_pres has one entity. With it
   the kit lemmas cv_kit_cv_gen_sort / _lk / _of_sort go through
   unchanged (they use Hnd only through cv_kit_cv_gen_uniq). *)
Definition cwf_gen_uniq : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (JS : schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (P : inst_pres V Ty En1 Sym Fk1 Att1
                (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj),
    Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2
      Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
    = Spec.eval_coeval_pres.ce_ok P ->
    (forall t b, q_block_of En2_eq_dec Q t = Some b ->
       forall (v : V) (s s' : En1 + Ty),
         In (v, s) (qb_from b) -> In (v, s') (qb_from b) -> s = s') ->
    forall (g : Spec.eval_coeval_pres.ce_gen V En2) (e1 e2 : En1),
      In (g, e1) (inst_gens P) -> In (g, e2) (inst_gens P) -> e1 = e2.

(* ------------------------------------------------------------------ *)
(* Concrete steps (the scope of coeval_chain_wf_equiv). Each is the    *)
(* ecl_cv step of the same name, with Pc, P1 the statement's own and   *)
(* cwf_ctx for ecl_cv_ctx; the size is that of the ecl proof, which is *)
(* copied with the changes (a)-(e) above.                              *)
(* ------------------------------------------------------------------ *)

(* JA (mechanical; copy Proofs/eval_comp_law_coeval_s_ja.v). J's type
   algebra has no generators and no equations: inst_wf IJ in the empty
   typeside of U with no attributes. Uses only the Q2 check, the empty
   typeside of q_dst Q2, inst_sks IJ = [], inst_sch IJ, inst_wf, the
   saturation and talg_of equations. *)
Definition cwf_ja : Prop :=
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    talg_sks JA = [] /\ talg_eqs JA = [].

(* SKS2 (mechanical; copy Proofs/eval_comp_law_coeval_s_sks2.v). P2 has
   no labelled nulls and o2's type algebra has no generators and no
   equations; o2 is the statement's own run, unchanged. *)
Definition cwf_sks2 : Prop :=
  cwf_ja -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    inst_sks P2 = []
    /\ talg_sks (Spec.eval_coeval.cv_out_talg o2) = []
    /\ talg_eqs (Spec.eval_coeval.cv_out_talg o2) = [].

(* F_SORT (medium; copy Proofs/eval_comp_law_coeval_s_F_sort.v). F sends
   a generator of Pc of entity en to a term of entity en of P1. NoDup
   uses: ecs_struct -> cwf_struct, ecs_q1_vars_perm -> cwf_q1_vars_perm
   (plus cwf_dedup_in to read membership), ecs_in_nodup_eq on a FROM
   list -> the sort-functional clause of ccc_query_ok, cv_F_sort_uniq ->
   cwf_gen_uniq. *)
Definition cwf_F_sort : Prop :=
  cwf_dedup_in -> cwf_q1_vars_perm -> cwf_struct -> cwf_gen_uniq -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    forall (g : Spec.eval_coeval_pres.ce_gen V En3) (en : En1),
      In (g, en) (inst_gens Pc) -> EN1 en (F g).

(* TR_SORT (medium; copy Proofs/eval_comp_law_coeval_s_tr_sort.v). TR r u
   is a term of entity en of Pc, for r of entity e2 in P2 and u: en in
   Q1's block of e2. Same NoDup replacements as F_SORT. *)
Definition cwf_tr_sort : Prop :=
  cwf_dedup_in -> cwf_q1_vars_perm -> cwf_struct -> cwf_gen_uniq -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    forall (e2 : En2)
           (r : term V Ty Sym Fk2 Att2 (Spec.eval_coeval_pres.ce_gen V En3)
                  (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
           (b1 : q_block V Ty En1 Sym Fk1 Att1 Obj) (u : V) (en : En1),
      EN2 e2 r ->
      q_block_of En2_eq_dec Q1 e2 = Some b1 ->
      In (u, inl en) (qb_from b1) ->
      ENc en (TR r u).

(* B_SORT (mechanical; copy Proofs/eval_comp_law_coeval_s_B_sort.v). B
   sends a generator of P1 of entity en to a term of entity en of Pc
   (TR_SORT at the row's representative; the generator's entity is
   unique by GEN_UNIQ). *)
Definition cwf_B_sort : Prop :=
  cwf_tr_sort -> cwf_gen_uniq -> cwf_dedup_in -> cwf_q1_vars_perm -> cwf_struct -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    forall (g : Spec.eval_coeval_pres.ce_gen V En2) (en : En1),
      In (g, en) (inst_gens P1) -> ENc en (B g).

(* TR_WHERE (medium; copy Proofs/eval_comp_law_coeval_s_tr_where.v). TR r
   satisfies the WHERE of Q1's block of e2 in Pc. *)
Definition cwf_tr_where : Prop :=
  cwf_tr_sort -> ecl_cv_frozen_interp -> cwf_gen_uniq -> cwf_dedup_in -> cwf_dedup_nodup -> cwf_q1_vars_perm -> cwf_struct -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    forall (e2 : En2)
           (r : term V Ty Sym Fk2 Att2 (Spec.eval_coeval_pres.ce_gen V En3)
                  (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
           (b1 : q_block V Ty En1 Sym Fk1 Att1 Obj)
           (w : inst_eq V Ty Sym Fk1 Att1 V V Obj),
      EN2 e2 r ->
      q_block_of En2_eq_dec Q1 e2 = Some b1 ->
      In w (qb_where b1) ->
      PROVc (ecl_cv_subst (TR r) (ieq_lhs w)) (ecl_cv_subst (TR r) (ieq_rhs w)).

(* TR_PROV (hard; copy the seven files
   Proofs/eval_comp_law_coeval_s_tr_prov{,_sec,_famA,_famB,_skel,_red,_fk,_cong}.v).
   TR carries provable equality of P2 to provable equality of Pc. famA
   uses NoDup of Q1's FROM for uniqueness of a sort (-> sort-functional
   clause); famB uses ecl_s_where_q_dedup_id (-> cwf_dedup_in /
   cwf_dedup_nodup) and the kit cv_gen lemmas (-> cwf_gen_uniq). *)
Definition cwf_tr_prov : Prop :=
  cwf_tr_sort -> cwf_tr_where -> ecl_cv_frozen_interp -> cwf_dedup_in -> cwf_dedup_nodup -> cwf_gen_uniq -> cwf_q1_vars_perm -> cwf_struct -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    forall (e2 : En2)
           (r r' : term V Ty Sym Fk2 Att2 (Spec.eval_coeval_pres.ce_gen V En3)
                     (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
           (b1 : q_block V Ty En1 Sym Fk1 Att1 Obj) (u : V) (en : En1),
      EN2 e2 r -> PROV2 r r' ->
      q_block_of En2_eq_dec Q1 e2 = Some b1 ->
      In (u, inl en) (qb_from b1) ->
      PROVc (TR r u) (TR r' u).

(* FB_GEN (medium; copy Proofs/eval_comp_law_coeval_s_FB_gen.v). F after
   TR at a generator: FH (TR r u) is provably the generator (u, j2, e2)
   of P1, j2 the row of r in T2. Same NoDup replacements as F_SORT. *)
Definition cwf_FB_gen : Prop :=
  cwf_dedup_in -> cwf_q1_vars_perm -> cwf_struct -> cwf_gen_uniq -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    forall (e2 : En2)
           (r : term V Ty Sym Fk2 Att2 (Spec.eval_coeval_pres.ce_gen V En3)
                  (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
           (j2 : nat) (b1 : q_block V Ty En1 Sym Fk1 Att1 Obj) (u : V)
           (en : En1),
      EN2 e2 r ->
      Spec.base_saturate_correct.sat_nf Fk2_eq_dec G3D T2 r = Some j2 ->
      q_block_of En2_eq_dec Q1 e2 = Some b1 ->
      In (u, inl en) (qb_from b1) ->
      exists t, FH (TR r u) = inl t /\ PROV1 t (t_gen (u, j2, e2)).

(* F_EQS_W1 (medium; copy Proofs/eval_comp_law_coeval_s_F_eqs_w1.v). F
   respects the renamed copies of Q1's WHERE in Pc. *)
Definition cwf_F_eqs_w1 : Prop :=
  cwf_gen_uniq -> cwf_dedup_in -> cwf_q1_vars_perm -> cwf_struct -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    forall (e3 : En3) (b2 : q_block V Ty En2 Sym Fk2 Att2 Obj)
           (ps : list ((V * V) * (En1 + Ty)))
           (w1 : list (inst_eq V Ty Sym Fk1 Att1 V V Obj))
           (eq : inst_eq V Ty Sym Fk1 Att1 V V Obj) (j3 : nat),
      q_block_of En3_eq_dec Q2 e3 = Some b2 ->
      Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
        En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
        En2_eq_dec En3_eq_dec Q1 Q2 e3 = inl ps ->
      Spec.eval_query_comp.qc_q1_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
        Fk3 Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec Q1 e3
        (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) b2 = inl w1 ->
      In eq w1 ->
      In j3 (sat_en En3_eq_dec JT e3) ->
      exists l r,
        FH (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En3 Att3 Sk Obj
              j3 e3 (ieq_lhs eq)) = inl l
        /\ FH (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En3 Att3 Sk Obj
                 j3 e3 (ieq_rhs eq)) = inl r
        /\ PROV1 l r.

(* F_EQS_W2 (medium; copy Proofs/eval_comp_law_coeval_s_F_eqs_w2.v). F
   respects the translated copies of Q2's WHERE in Pc;
   ecl_s_where_q_dedup_id -> cwf_dedup_in / cwf_dedup_nodup. *)
Definition cwf_F_eqs_w2 : Prop :=
  cwf_FB_gen -> cwf_gen_uniq -> cwf_dedup_in -> cwf_dedup_nodup -> cwf_q1_vars_perm -> cwf_struct -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    forall (e3 : En3) (b2 : q_block V Ty En2 Sym Fk2 Att2 Obj)
           (ps : list ((V * V) * (En1 + Ty)))
           (w2 : list (inst_eq V Ty Sym Fk1 Att1 V V Obj))
           (eq : inst_eq V Ty Sym Fk1 Att1 V V Obj) (j3 : nat),
      q_block_of En3_eq_dec Q2 e3 = Some b2 ->
      Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
        En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
        En2_eq_dec En3_eq_dec Q1 Q2 e3 = inl ps ->
      Spec.eval_query_comp.qc_q2_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
        Fk3 Att3 Obj Cls java_tys obj_test y hs_order V_eq_dec Ty_eq_dec
        En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Q1 Q2 e3
        (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) b2 = inl w2 ->
      In eq w2 ->
      In j3 (sat_en En3_eq_dec JT e3) ->
      exists l r,
        FH (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En3 Att3 Sk Obj
              j3 e3 (ieq_lhs eq)) = inl l
        /\ FH (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En3 Att3 Sk Obj
                 j3 e3 (ieq_rhs eq)) = inl r
        /\ PROV1 l r.

(* F_EQS_FK (medium; copy Proofs/eval_comp_law_coeval_s_F_eqs_fk.v). F
   respects the composite foreign key equations of Pc. *)
Definition cwf_F_eqs_fk : Prop :=
  cwf_FB_gen -> cwf_gen_uniq -> cwf_dedup_in -> cwf_dedup_nodup -> cwf_q1_vars_perm -> cwf_struct -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    forall (e3 e3' : En3) (k : Fk3) (j3 : nat)
           (es : list (inst_eq V Ty Sym Fk1 Att1
                         (Spec.eval_coeval_pres.ce_gen V En3)
                         (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
           (eq : inst_eq V Ty Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En3)
                   (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
      key_lookup Fk3_eq_dec k (sch_fks (q_dst Q2)) = Some (e3, e3') ->
      In j3 (sat_en En3_eq_dec JT e3) ->
      Spec.eval_coeval_pres.ce_fk_eqs V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen
        Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec JT Q e3 j3 k
        e3' = inl es ->
      In eq es ->
      exists l r, FH (ieq_lhs eq) = inl l /\ FH (ieq_rhs eq) = inl r
                  /\ PROV1 l r.

(* F_EQS (mechanical; copy Proofs/eval_comp_law_coeval_s_F_eqs.v). F
   respects every equation of Pc (the three kinds above). *)
Definition cwf_F_eqs : Prop :=
  cwf_F_eqs_w1 -> cwf_F_eqs_w2 -> cwf_F_eqs_fk -> cwf_ja -> cwf_FB_gen -> cwf_dedup_in -> cwf_dedup_nodup -> cwf_q1_vars_perm -> cwf_struct -> cwf_gen_uniq -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    forall eq, In eq (inst_eqs Pc) ->
      exists l r, FH (ieq_lhs eq) = inl l /\ FH (ieq_rhs eq) = inl r
                  /\ PROV1 l r.

(* B_EQS_WHERE (mechanical; copy
   Proofs/eval_comp_law_coeval_s_B_eqs_where.v). B respects Q1's WHERE
   copies in P1. *)
Definition cwf_B_eqs_where : Prop :=
  cwf_tr_where -> cwf_tr_sort -> ecl_cv_frozen_interp -> cwf_dedup_in -> cwf_dedup_nodup -> cwf_q1_vars_perm -> cwf_struct -> cwf_gen_uniq -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    forall (e2 : En2) (b1 : q_block V Ty En1 Sym Fk1 Att1 Obj) (j2 : nat)
           (w : inst_eq V Ty Sym Fk1 Att1 V V Obj),
      q_block_of En2_eq_dec Q1 e2 = Some b1 ->
      In j2 (sat_en En2_eq_dec T2 e2) ->
      In w (qb_where b1) ->
      exists l r,
        BH (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En2 Att2
              (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj j2 e2
              (ieq_lhs w)) = inl l
        /\ BH (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En2 Att2
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj j2 e2
                 (ieq_rhs w)) = inl r
        /\ PROVc l r.

(* B_EQS_FK (medium; copy Proofs/eval_comp_law_coeval_s_B_eqs_fk.v). B
   respects Q1's foreign key equations at a row of T2 in P1. *)
Definition cwf_B_eqs_fk : Prop :=
  cwf_tr_prov -> cwf_tr_sort -> cwf_tr_where -> ecl_cv_frozen_interp -> cwf_dedup_in -> cwf_dedup_nodup -> cwf_q1_vars_perm -> cwf_struct -> cwf_gen_uniq -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    forall (e2 e2' : En2) (k : Fk2) (j2 : nat)
           (es : list (inst_eq V Ty Sym Fk1 Att1
                         (Spec.eval_coeval_pres.ce_gen V En2)
                         (Spec.eval_coeval_pres.ce_sk V En2
                            (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2)
                         Obj))
           (eq : inst_eq V Ty Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2
                      (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
      key_lookup Fk2_eq_dec k (sch_fks (q_dst Q1)) = Some (e2, e2') ->
      In j2 (sat_en En2_eq_dec T2 e2) ->
      Spec.eval_coeval_pres.ce_fk_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        (Spec.eval_coeval_pres.ce_gen V En3)
        (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        K3D Obj_eq_dec T2 Q1 e2 j2 k e2' = inl es ->
      In eq es ->
      exists l r, BH (ieq_lhs eq) = inl l /\ BH (ieq_rhs eq) = inl r
                  /\ PROVc l r.

(* B_EQS (mechanical; copy Proofs/eval_comp_law_coeval_s_B_eqs.v). B
   respects every equation of P1. *)
Definition cwf_B_eqs : Prop :=
  cwf_B_eqs_where -> cwf_B_eqs_fk -> cwf_sks2 -> cwf_tr_sort -> cwf_tr_where -> ecl_cv_frozen_interp -> cwf_tr_prov -> cwf_ja -> cwf_dedup_in -> cwf_dedup_nodup -> cwf_q1_vars_perm -> cwf_struct -> cwf_gen_uniq -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    forall eq, In eq (inst_eqs P1) ->
      exists l r, BH (ieq_lhs eq) = inl l /\ BH (ieq_rhs eq) = inl r
                  /\ PROVc l r.

(* ROUND_C (medium; copy Proofs/eval_comp_law_coeval_s_round_c.v). B
   after F on a generator of Pc gives it back provably. Same NoDup
   replacements as F_SORT. *)
Definition cwf_round_c : Prop :=
  cwf_tr_prov -> cwf_tr_sort -> cwf_tr_where -> ecl_cv_frozen_interp -> cwf_dedup_in -> cwf_q1_vars_perm -> cwf_struct -> cwf_gen_uniq -> cwf_dedup_nodup -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    Spec.eval_coeval_chain.ccc_round_trip V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec G3D K3D G2D K2D Obj_eq_dec En1_eq_dec Pc P1 F B.

(* ROUND_1 (mechanical; copy Proofs/eval_comp_law_coeval_s_round_1.v). F
   after B on a generator of P1 gives it back provably (FB_GEN). *)
Definition cwf_round_1 : Prop :=
  cwf_FB_gen -> cwf_gen_uniq -> cwf_dedup_in -> cwf_q1_vars_perm -> cwf_struct -> 
  forall
         (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                    (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                    (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (order2 : list nat)
         (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
         (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj),
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let T2 := Spec.eval_coeval.cv_out_tables o2 in
    let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 in
    let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2 in
    let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F) in
    let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B) in
    let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc in
    let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1 in
    let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2 in
    let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc in
    let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1 in
    let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2 in
    Spec.eval_coeval_chain.ccc_round_trip V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec G2D K2D G3D K3D Obj_eq_dec En1_eq_dec P1 Pc B F.

(* ------------------------------------------------------------------ *)
(* The assembly.                                                       *)
(* ------------------------------------------------------------------ *)

(* ccc_equiv Pc P1 with F:= ecl_cv_F.. T2 and B:= ecl_cv_B.. T2:
   ccc_map_ok Pc P1 F is F_SORT /\ F_EQS, ccc_map_ok P1 Pc B is
   B_SORT /\ B_EQS, and the round trips are ROUND_C and ROUND_1. The
   generic ecl_cv_frozen_interp is supplied by its proof. *)
Theorem cwf_assemble :
  cwf_dedup_in -> cwf_dedup_nodup -> cwf_q1_vars_perm -> cwf_struct -> cwf_gen_uniq -> cwf_ja -> cwf_sks2 -> cwf_F_sort -> cwf_tr_sort -> cwf_B_sort -> cwf_tr_where -> cwf_tr_prov -> cwf_FB_gen -> cwf_F_eqs_w1 -> cwf_F_eqs_w2 -> cwf_F_eqs_fk -> cwf_F_eqs -> cwf_B_eqs_where -> cwf_B_eqs_fk -> cwf_B_eqs -> cwf_round_c -> cwf_round_1 ->
  Spec.eval_coeval_chain_wf.coeval_chain_wf_equiv.
Proof.
  intros S_dedup_in S_dedup_nodup S_q1_vars_perm S_struct S_gen_uniq S_ja S_sks2 S_F_sort S_tr_sort S_B_sort S_tr_where S_tr_prov S_FB_gen S_F_eqs_w1 S_F_eqs_w2 S_F_eqs_fk S_F_eqs S_B_eqs_where S_B_eqs_fk S_B_eqs S_round_c S_round_1.
  pose proof Proofs.eval_comp_law_coeval_s_frozen_interp.ecl_cv_frozen_interp_proof
    as Hfi.
  unfold Spec.eval_coeval_chain_wf.coeval_chain_wf_equiv.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1.
  pose (G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec).
  pose (K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec).
  pose (G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  pose (K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec).
  intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22.
  assert (C : cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1) by exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21 H22))))))))))))))))))))).
  pose proof (S_F_sort S_dedup_in S_q1_vars_perm S_struct S_gen_uniq TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 C) as XFs. cbv zeta in XFs.
  pose proof (S_F_eqs S_F_eqs_w1 S_F_eqs_w2 S_F_eqs_fk S_ja S_FB_gen S_dedup_in S_dedup_nodup S_q1_vars_perm S_struct S_gen_uniq TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 C) as XFe. cbv zeta in XFe.
  pose proof (S_B_sort S_tr_sort S_gen_uniq S_dedup_in S_q1_vars_perm S_struct TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 C) as XBs. cbv zeta in XBs.
  pose proof (S_B_eqs S_B_eqs_where S_B_eqs_fk S_sks2 S_tr_sort S_tr_where Hfi S_tr_prov S_ja S_dedup_in S_dedup_nodup S_q1_vars_perm S_struct S_gen_uniq TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 C) as XBe. cbv zeta in XBe.
  pose proof (S_round_c S_tr_prov S_tr_sort S_tr_where Hfi S_dedup_in S_q1_vars_perm S_struct S_gen_uniq S_dedup_nodup TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 C) as XRc. cbv zeta in XRc.
  pose proof (S_round_1 S_FB_gen S_gen_uniq S_dedup_in S_q1_vars_perm S_struct TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 C) as XR1. cbv zeta in XR1.
  exists (ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
            nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 (Spec.eval_coeval.cv_out_tables o2)),
         (ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
            nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 (Spec.eval_coeval.cv_out_tables o2)).
  exact (conj (conj XFs XFe) (conj (conj XBs XBe) (conj XRc XR1))).
Qed.

Print Assumptions cwf_assemble.
