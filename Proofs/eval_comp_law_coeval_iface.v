(* Piece eval-comp-law: the statement coeval_comp_iso
   (Spec/eval_comp_law.v) split into lemma-sized steps ecl_cv_<name>,
   and the assembly ecl_cv_assemble proved from them. The steps are NOT
   proved here.

   Route. It does NOT go through Spec.eval_coeval_chain.coeval_chain_equiv
   (false as stated: Examples/eval_coeval_chain_atk_lit.v, an ill-formed
   IJ with the equation "1"@Int = "1"@String). Every concrete step works
   under coeval_comp_iso's own hypotheses (ecl_inst_ok IJ, inst_sks IJ =
   [], the empty typeside, no attributes), bundled as ecl_cv_ctx.

   Names (by let in every concrete step):
     Pc  the presentation of co-eval of Q on J     (cv_out_pres oc)
     P2  the presentation of co-eval of Q2 on J    (cv_out_pres o2)
     P1  the presentation of co-eval of Q1 on o2   (cv_out_pres o1)
     T2  the tables of o2 (they present P2)
     F   a generator (w, j3, t3) of Pc, w the composite name of the pair
         (v2, v1) (qc_iso_of of qc_block_pairs of t3), goes to the
         generator (v1, j2, e2) of P1, j2 the row of T2 of the generator
         (v2, j3, t3) of P2 and e2 that row's entity           (ecl_cv_F)
     TR  a P2 term r of entity e2, read at a FROM variable u of Q1's
         block of e2, as a Pc term: a generator (v2, j3, t3) goes to
         (name of (v2, u), j3, t3); a foreign key k a goes to Q1's
         image of u under k with each variable v' replaced by TR a v'
                                                                (ecl_cv_tr)
     B   a generator (v1, j2, e2) of P1 goes to TR (representative of
         row j2 of T2) v1                                       (ecl_cv_B)
     FH, BH        the two transforms applied to terms (tf_apply)
     PROVc/1/2     provable equality in Pc / P1 / P2 (pres_provable)
     ENc/1/2       "is a term of entity en" in Pc / P1 / P2 (pres_en_term)

   The argument.
   (1) eval_coeval_sat_presents_proof (proved) gives sat_presents for
       (Pc, tables of oc) and (P1, tables of o1).
   (2) Generic: two presentations over one schema, without labelled
       nulls, each presented by its tables, and maps F, B of
       presentations both ways whose round trips give the generators back
       up to provable equality, have isomorphic tables (rows and foreign
       keys).                       ecl_cv_tables_iso, from ecl_cv_map_valid
       (the transform of F is ptc_valid), ecl_cv_tf_sort (F carries terms
       of entity en to terms of entity en) and ecl_cv_tf_round (B after F
       is provably the identity on entity terms); it uses the proved
       prov_eq_transform_cong_proof.
   (3) Concrete inputs of (2):
       ecl_cv_sch     the schemas of Pc, P1 (q_src Q1) and P2 (q_dst Q1);
       ecl_cv_ja      J's type algebra has no generators and no equations
                      (inst_wf of IJ in the empty typeside, no attributes:
                      this is where the ill-formed IJ is ruled out);
       ecl_cv_sks2    the same for P2 and o2's type algebra;
       ecl_cv_sks     Pc and P1 have no labelled nulls;
       ecl_cv_F_sort, ecl_cv_B_sort (via ecl_cv_tr_sort)  sorts;
       ecl_cv_F_eqs   F respects Pc's equations, from ecl_cv_F_eqs_w1 (the
                      renamed Q1 WHERE copies), ecl_cv_F_eqs_w2 (the
                      translated Q2 WHERE copies), ecl_cv_F_eqs_fk (the
                      composite foreign key equations); w2 and fk use
                      ecl_cv_FB_gen;
       ecl_cv_B_eqs   B respects P1's equations, from ecl_cv_B_eqs_where
                      (Q1's WHERE at a row of T2, via ecl_cv_tr_where) and
                      ecl_cv_B_eqs_fk (Q1's foreign key equations at a row
                      of T2, via ecl_cv_tr_prov);
       ecl_cv_round_c B after F on a generator of Pc (ecl_cv_tr_prov and
                      sat_presents clause 6 of P2, iso inverse by nm
                      injective);
       ecl_cv_round_1 F after B on a generator of P1 (ecl_cv_FB_gen).
       ecl_cv_tr_where and ecl_cv_tr_prov use the generic
       ecl_cv_frozen_interp (a proof in a frozen block carries over along
       an interpretation of its FROM variables that satisfies its WHERE).
   A step may take other steps as premises, written before its forall.
   Every concrete step has the binders of coeval_comp_iso copied
   verbatim, then the bundle ecl_cv_ctx of its 17 hypotheses. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_term_type Spec.base_transform
  Spec.base_transform_check Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_instance_check
  Spec.eval_query_check Spec.eval_query_comp Spec.sd_natural
  Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_chain
  Spec.eval_coeval_sat_presents Spec.prov_eq_transform_cong.
From CqlCoq Require Proofs.eval_coeval_sat_presents.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Shared definitions.                                                 *)
(* ------------------------------------------------------------------ *)

(* A query term (generators = FROM variables) with each generator v
   replaced by a v; everything else kept. *)
Definition ecl_cv_subst {V Ty Sym Fk Att G K Obj : Type}
    (a : V -> term V Ty Sym Fk Att G K Obj)
    (s : term V Ty Sym Fk Att V V Obj) : term V Ty Sym Fk Att G K Obj :=
  term_fold (X := term V Ty Sym Fk Att G K Obj)
    (fun x => t_var x) (fun o ty => t_obj o ty) (fun f l => t_sym f l)
    (fun k x => t_fk k x) (fun b x => t_att b x) a (fun x => t_var x) s.

(* TR: a P2 term read at a FROM variable u of a Q1 block, as a Pc term
   (see the header). Anything that is not a generator or a foreign key
   goes to the variable u (never used on entity terms). *)
Definition ecl_cv_tr (Cls : Type)
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (r : term V Ty Sym Fk2 Att2 (Spec.eval_coeval_pres.ce_gen V En3)
           (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
    : V -> term V Ty Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En3)
             (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj :=
  term_fold
    (X := V -> term V Ty Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En3)
                (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
    (fun _ u => t_var u) (fun _ _ u => t_var u) (fun _ _ u => t_var u)
    (fun k a u =>
       match q_fk_of Fk2_eq_dec Q1 k with
       | Some c =>
           match Spec.base_term_type.assoc_lookup V_eq_dec u (qk_gens c) with
           | Some s => ecl_cv_subst a s
           | None => t_var u
           end
       | None => t_var u
       end)
    (fun _ _ u => t_var u)
    (fun g u =>
       let '(v2, j3, t3) := g in
       match Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2
               Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp
               V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec Q1 Q2 t3 with
       | inl ps =>
           match Spec.eval_query_comp.qc_iso_fwd V V_eq_dec
                   (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v2 u with
           | Some w => t_gen (w, j3, t3)
           | None => t_var u
           end
       | inr _ => t_var u
       end)
    (fun _ u => t_var u) r.

(* F: a generator of Pc to a generator of P1 (see the header). *)
Definition ecl_cv_F (Cls : Type)
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (T2 : sat_tables V Ty En2 Sym Fk2 Att2
            (Spec.eval_coeval_pres.ce_gen V En3)
            (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
    (g : Spec.eval_coeval_pres.ce_gen V En3)
    : term V Ty Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
        (Spec.eval_coeval_pres.ce_sk V En2
           (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj :=
  let '(w, j3, t3) := g in
  match Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2
          Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp
          V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec Q1 Q2 t3 with
  | inl ps =>
      match Spec.eval_query_comp.qc_iso_bwd V V_eq_dec
              (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) w with
      | Some (v2, v1) =>
          match sat_gen Fk2_eq_dec
                  (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec)
                  T2 (v2, j3, t3) with
          | Some j2 =>
              match key_lookup Nat.eq_dec j2 (sat_rows T2) with
              | Some (e2, _) => t_gen (v1, j2, e2)
              | None => t_var w
              end
          | None => t_var w
          end
      | None => t_var w
      end
  | inr _ => t_var w
  end.

(* B: a generator (v1, j2, e2) of P1 to TR (representative of j2) v1. *)
Definition ecl_cv_B (Cls : Type)
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (T2 : sat_tables V Ty En2 Sym Fk2 Att2
            (Spec.eval_coeval_pres.ce_gen V En3)
            (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
    (g : Spec.eval_coeval_pres.ce_gen V En2)
    : term V Ty Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En3)
        (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj :=
  let '(v1, j2, _) := g in
  match sat_repr T2 j2 with
  | Some r => ecl_cv_tr Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec
                En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 r v1
  | None => t_var v1
  end.

(* The 17 hypotheses of coeval_comp_iso, as one conjunction (in order). *)
Definition ecl_cv_ctx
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj) : Prop :=
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    ((q_src Q2 = q_dst Q1)
    /\ ((forall i j, nm i = nm j -> i = j))
    /\ (ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1)
    /\ (ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2)
    /\ (Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q)
    /\ (ecl_empty_ts (q_src Q1))
    /\ (ecl_empty_ts (q_dst Q1))
    /\ (ecl_empty_ts (q_dst Q2))
    /\ (inst_sks IJ = [])
    /\ (inst_sch IJ = q_dst Q2)
    /\ (ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En3_eq_dec Sym_eq_dec
      Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dJ jfuel IJ JT JA)
    /\ (Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec En1_eq_dec dc)
    /\ (Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec En2_eq_dec d2)
    /\ (Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec En1_eq_dec d1)
    /\ (Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec
      Obj_eq_dec o dc fuel orderc reduction require fast XJc XQc
      (inst_sch IJ) JT JA Q
    = Spec.eval_coeval.cv_ok oc)
    /\ (Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec
      Obj_eq_dec o d2 fuel order2 reduction require fast XJ2 XQ2
      (inst_sch IJ) JT JA Q2
    = Spec.eval_coeval.cv_ok o2)
    /\ (Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec K3D
      Obj_eq_dec o d1 fuel order1 reduction require fast XJ1 XQ1
      (inst_sch (Spec.eval_coeval.cv_out_pres o2))
      (Spec.eval_coeval.cv_out_tables o2) (Spec.eval_coeval.cv_out_talg o2) Q1
    = Spec.eval_coeval.cv_ok o1)).

(* ------------------------------------------------------------------ *)
(* Generic steps (any presentations over one schema).                 *)
(* ------------------------------------------------------------------ *)

(* MAP_VALID (about 80 lines). The transform of a map of presentations F
   from P (without labelled nulls) to P' is ptc_valid: generator images
   by the first clause of ccc_map_ok (maps_to gives In; tf_gen_img of
   ccc_transform is F g), no labelled nulls, the equations by the second
   clause (tfc_images is the two tf_apply results). *)
Definition ecl_cv_map_valid : Prop :=
  forall (V Ty En Sym Fk Att G1 K1 G2 K2 Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (G1_eq_dec  : forall x y : G1,  {x = y} + {x <> y})
         (K1_eq_dec  : forall x y : K1,  {x = y} + {x <> y})
         (G2_eq_dec  : forall x y : G2,  {x = y} + {x <> y})
         (K2_eq_dec  : forall x y : K2,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (P : inst_pres V Ty En Sym Fk Att G1 K1 Obj)
         (P' : inst_pres V Ty En Sym Fk Att G2 K2 Obj)
         (F : G1 -> term V Ty Sym Fk Att G2 K2 Obj),
    inst_sks P = [] ->
    Spec.eval_coeval_chain.ccc_map_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec
      P P' F ->
    Spec.prov_eq_transform_cong.ptc_valid V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec
      En_eq_dec (Spec.eval_coeval_chain.ccc_transform P P' F).

(* TF_SORT (about 200 lines). Same schema, P without labelled nulls, F
   sending each generator of entity en to a term of entity en of P':
   tf_apply of F succeeds on every term of entity en of P and gives a
   term of entity en of P'. Induction on the term: an entity-sorted term
   in the empty context is a generator or a foreign key of an
   entity-sorted term (sort_of in base_decide_sound; the generator's
   first entry decides its sort). *)
Definition ecl_cv_tf_sort : Prop :=
  forall (V Ty En Sym Fk Att G1 K1 G2 K2 Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (G1_eq_dec  : forall x y : G1,  {x = y} + {x <> y})
         (K1_eq_dec  : forall x y : K1,  {x = y} + {x <> y})
         (G2_eq_dec  : forall x y : G2,  {x = y} + {x <> y})
         (K2_eq_dec  : forall x y : K2,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (P : inst_pres V Ty En Sym Fk Att G1 K1 Obj)
         (P' : inst_pres V Ty En Sym Fk Att G2 K2 Obj)
         (F : G1 -> term V Ty Sym Fk Att G2 K2 Obj),
    inst_sch P = inst_sch P' ->
    inst_sks P = [] ->
    (forall (g : G1) (en : En), In (g, en) (inst_gens P) ->
       Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec
         P' en (F g)) ->
    forall (en : En) (t : term V Ty Sym Fk Att G1 K1 Obj),
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P en t ->
      exists u : term V Ty Sym Fk Att G2 K2 Obj,
        Spec.base_transform.tf_apply G1_eq_dec K1_eq_dec
          (Spec.eval_coeval_chain.ccc_transform P P' F) t = inl u
        /\ Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
             Sym_eq_dec Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec
             En_eq_dec P' en u.

(* TF_ROUND (about 250 lines; premise TF_SORT). Maps both ways and the
   round trip of F then B on generators: on every term t of entity en
   of P, F then B succeeds and gives a term provably equal to t in P.
   Induction on t (generator: ccc_round_trip; foreign key: tf_apply
   commutes with t_fk, congruence pv_fk of provable). *)
Definition ecl_cv_tf_round : Prop :=
  ecl_cv_tf_sort ->
  forall (V Ty En Sym Fk Att G1 K1 G2 K2 Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (G1_eq_dec  : forall x y : G1,  {x = y} + {x <> y})
         (K1_eq_dec  : forall x y : K1,  {x = y} + {x <> y})
         (G2_eq_dec  : forall x y : G2,  {x = y} + {x <> y})
         (K2_eq_dec  : forall x y : K2,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (P : inst_pres V Ty En Sym Fk Att G1 K1 Obj)
         (P' : inst_pres V Ty En Sym Fk Att G2 K2 Obj)
         (F : G1 -> term V Ty Sym Fk Att G2 K2 Obj)
         (B : G2 -> term V Ty Sym Fk Att G1 K1 Obj),
    inst_sch P = inst_sch P' ->
    inst_sks P = [] -> inst_sks P' = [] ->
    Spec.eval_coeval_chain.ccc_map_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec
      P P' F ->
    Spec.eval_coeval_chain.ccc_map_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G2_eq_dec K2_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec
      P' P B ->
    Spec.eval_coeval_chain.ccc_round_trip V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec
      En_eq_dec P P' F B ->
    forall (en : En) (t : term V Ty Sym Fk Att G1 K1 Obj),
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P en t ->
      exists (u : term V Ty Sym Fk Att G2 K2 Obj)
             (v : term V Ty Sym Fk Att G1 K1 Obj),
        Spec.base_transform.tf_apply G1_eq_dec K1_eq_dec
          (Spec.eval_coeval_chain.ccc_transform P P' F) t = inl u
        /\ Spec.base_transform.tf_apply G2_eq_dec K2_eq_dec
             (Spec.eval_coeval_chain.ccc_transform P' P B) u = inl v
        /\ Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
             Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec
             En_eq_dec P t v.

(* TABLES_ISO (about 350 lines; premises MAP_VALID, TF_SORT, TF_ROUND).
   P and P' over the well-formed schema S, without labelled nulls,
   presented by T and T', with maps F and B of presentations both ways
   and both round trips: the tables are isomorphic over S. f e x is the
   row (sat_nf T') of F carried over x's representative. Rows to rows:
   TF_SORT and sat_presents clause 3. One to one: equal images give
   provably equal F-images (clause 3), so by prov_eq_transform_cong_proof
   along B (MAP_VALID) and TF_ROUND the representatives are provably
   equal, and clause 4 gives one row. Onto: the same from the other side.
   Foreign keys: clause 5 on both sides, tf_apply commutes with t_fk. *)
Definition ecl_cv_tables_iso : Prop :=
  ecl_cv_map_valid -> ecl_cv_tf_sort -> ecl_cv_tf_round ->
  forall (Cls : Type),
  forall (V Ty En Sym Fk Att G1 K1 G2 K2 Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (G1_eq_dec  : forall x y : G1,  {x = y} + {x <> y})
         (K1_eq_dec  : forall x y : K1,  {x = y} + {x <> y})
         (G2_eq_dec  : forall x y : G2,  {x = y} + {x <> y})
         (K2_eq_dec  : forall x y : K2,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (S : schema V Ty En Sym Fk Att Obj)
         (P : inst_pres V Ty En Sym Fk Att G1 K1 Obj)
         (P' : inst_pres V Ty En Sym Fk Att G2 K2 Obj)
         (T : sat_tables V Ty En Sym Fk Att G1 K1 Obj)
         (A : talg V Ty Sym K1 Att Obj)
         (T' : sat_tables V Ty En Sym Fk Att G2 K2 Obj)
         (A' : talg V Ty Sym K2 Att Obj)
         (F : G1 -> term V Ty Sym Fk Att G2 K2 Obj)
         (B : G2 -> term V Ty Sym Fk Att G1 K1 Obj),
    inst_sch P = S -> inst_sch P' = S ->
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    inst_sks P = [] -> inst_sks P' = [] ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P T ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec P' T' ->
    Spec.eval_coeval_chain.ccc_map_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec
      P P' F ->
    Spec.eval_coeval_chain.ccc_map_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G2_eq_dec K2_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec
      P' P B ->
    Spec.eval_coeval_chain.ccc_round_trip V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec
      En_eq_dec P P' F B ->
    Spec.eval_coeval_chain.ccc_round_trip V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec
      En_eq_dec P' P B F ->
    exists f : En -> nat -> nat,
      ecl_iso_rows Fk_eq_dec S
        (ecl_tables_view En_eq_dec Fk_eq_dec Att_eq_dec K1_eq_dec T A)
        (ecl_tables_view En_eq_dec Fk_eq_dec Att_eq_dec K2_eq_dec T' A')
        f.

(* FROZEN_INTERP (about 200 lines). A proof in the frozen block b
   (qb_frozen S b: generators the FROM variables, its WHERE as
   equations) carries over along a: FROM variables of entity en to terms
   of entity en of P, over the same schema, with b's WHERE holding under
   a. Instance of prov_eq_transform_cong_proof on the transform from
   qb_frozen S b to P with generator images a, plus ecl_cv_subst =
   tf_apply of that transform on terms without labelled nulls. *)
Definition ecl_cv_frozen_interp : Prop :=
  forall (V Ty En Sym Fk Att G2 K2 Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (G2_eq_dec  : forall x y : G2,  {x = y} + {x <> y})
         (K2_eq_dec  : forall x y : K2,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (S : schema V Ty En Sym Fk Att Obj)
         (b : q_block V Ty En Sym Fk Att Obj)
         (P : inst_pres V Ty En Sym Fk Att G2 K2 Obj)
         (a : V -> term V Ty Sym Fk Att G2 K2 Obj),
    inst_sch P = S ->
    qb_sks_of (qb_from b) = [] ->
    (forall (v : V) (en : En), In (v, inl en) (qb_from b) ->
       Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec
         P en (a v)) ->
    (forall w, In w (qb_where b) ->
       Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec P
         (ecl_cv_subst a (ieq_lhs w)) (ecl_cv_subst a (ieq_rhs w))) ->
    forall l r : term V Ty Sym Fk Att V V Obj,
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En_eq_dec
        (qb_frozen S b) l r ->
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec P
        (ecl_cv_subst a l) (ecl_cv_subst a r).

(* ------------------------------------------------------------------ *)
(* Concrete steps (the scope of coeval_comp_iso).                      *)
(* ------------------------------------------------------------------ *)

(* SCH (about 80 lines). The schemas: coeval_pres builds over q_src of
   its query (cep_sch of Proofs/eval_coeval_chain_pres.v, after the
   cv_ok -> coeval_pres = ce_ok step, cf. c4he_cv_ok_pres of
   Proofs/eval_id_law_c4_hyps_eqs.v); q_src Q = q_src Q1 by query_comp. *)
Definition ecl_cv_sch : Prop :=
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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
    inst_sch Pc = q_src Q1 /\ inst_sch P1 = q_src Q1
    /\ inst_sch P2 = q_dst Q1.

(* JA (about 250 lines). J's type algebra has no generators and no
   equations: talg_of over IJ's collage collects labelled nulls of IJ
   (none: inst_sks IJ = []) and attribute values (no attributes), and
   equations between type-sorted terms; inst_wf of IJ in the empty
   typeside leaves no type-sorted term, so none (this is the clause that
   fails for the ill-formed IJ of eval_coeval_chain_atk_lit.v). *)
Definition ecl_cv_ja : Prop :=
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    talg_sks JA = [] /\ talg_eqs JA = [].

(* SKS2 (about 250 lines; premise JA). P2 has no labelled nulls (JA's
   none, and Q2's FROM variables are entity-sorted), and o2's type
   algebra has no generators and no equations (as for JA: P2's
   equations are WHERE copies, accepted by eval_query_check, and foreign
   key equations, all entity-sorted in the empty typeside). *)
Definition ecl_cv_sks2 : Prop :=
  ecl_cv_ja ->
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* SKS (about 150 lines; premises JA, SKS2). Pc and P1 have no labelled
   nulls: ce_talg_sks of an empty list, and the composite's (and Q1's)
   blocks have no type-sorted FROM variable (ecl_query_ok; the
   composite's FROM sorts are those of Q1's blocks). *)
Definition ecl_cv_sks : Prop :=
  ecl_cv_ja -> ecl_cv_sks2 ->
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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
    inst_sks Pc = [] /\ inst_sks P1 = [].

(* F_SORT (about 250 lines). A generator (w, j3, t3) of Pc of entity en
   (w the name of (v2, v1) in the composite block of t3, sort en of v1
   in Q1's block of e2, j3 a row of J at t3) goes to (v1, j2, e2), j2 the
   row of the P2 generator (v2, j3, t3) (sat_presents clause 6 for P2,
   the entity of that row is e2), a generator of P1 (cep_gens_in for o1;
   P1's generators are one per row of T2) of entity en. Uses iso
   bwd(name) = (v2, v1): qc_iso_of, nm injective. *)
Definition ecl_cv_F_sort : Prop :=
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* TR_SORT (about 300 lines). For a term r of entity e2 of P2 and a FROM
   variable u: en of Q1's block of e2, TR r u is a term of entity en of
   Pc. Induction on r: a generator (v2, j3, t3) (v2: e2 in Q2's block of
   t3) goes to the generator (name of (v2, u), j3, t3) of Pc of sort en
   (qc_block_pairs lists the pair); a foreign key k: e2' -> e2 goes to
   Q1's image of u under k (well sorted by eval_query_check, ecl_query_ok)
   with the variables of e2' replaced, by induction. *)
Definition ecl_cv_tr_sort : Prop :=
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* B_SORT (about 120 lines; premise TR_SORT). A generator (v1, j2, e2)
   of P1 of entity en goes to TR rep v1, rep the representative of j2 in
   T2 (sat_presents clause 2 for P2: a term of entity e2). *)
Definition ecl_cv_B_sort : Prop :=
  ecl_cv_tr_sort ->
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* TR_WHERE (about 350 lines; premises TR_SORT, FROZEN_INTERP). For a
   term r of entity e2 of P2, Q1's WHERE of the block of e2 holds in Pc
   under TR r. Induction on r: a generator (v2, j3, t3): the equation is
   among the renamed Q1 WHERE copies of the composite block of t3 (qc_q1_
   eqs), so Pc has it at row j3 (pv_ax); a foreign key k a: eval_query_
   check (eqc_ok for Q1) proves the WHERE of the target block of k in
   the frozen source block from Q1's image of k, and FROZEN_INTERP with
   the induction hypothesis carries that proof to Pc. *)
Definition ecl_cv_tr_where : Prop :=
  ecl_cv_tr_sort -> ecl_cv_frozen_interp ->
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* TR_PROV (about 400 lines; premises TR_SORT, TR_WHERE, FROZEN_INTERP).
   TR is a map of provable equality on entity terms: if r of entity e2
   is provably equal to r' in P2, then TR r u and TR r' u are provably
   equal in Pc. Induction on the proof (base_decide_sound.provable),
   generalized to substitution instances; axioms of P2: Q2 WHERE copies
   (their TR images are the translated Q2 WHERE copies of Pc), Q2
   foreign key equations (TR images are Pc's composite foreign key
   equations), schema equations of q_dst Q1 (eqc_ok of Q1 checks they
   hold in the frozen source blocks; FROZEN_INTERP). May need splitting
   by axiom family when proved. *)
Definition ecl_cv_tr_prov : Prop :=
  ecl_cv_tr_sort -> ecl_cv_tr_where -> ecl_cv_frozen_interp ->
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* FB_GEN (about 350 lines). For a term r of entity e2 of P2 whose row in
   T2 is j2 and a FROM variable u: en of Q1's block of e2, F carried
   over TR r u is provably equal in P1 to the generator (u, j2, e2).
   Induction on r: a generator: F of the composite generator is that
   generator (iso fwd then bwd; sat_presents clause 6 for the entity); a
   foreign key k a: F commutes with ecl_cv_subst, the induction
   hypothesis on a, then P1's foreign key equation for k at the row of
   a (cep_eqs_in for o1, ce_fk_eqs). *)
Definition ecl_cv_FB_gen : Prop :=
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* F_EQS_W1 (about 250 lines). A renamed Q1 WHERE equation of the
   composite block of e3, copied to a row j3 of J at e3: F sends it to
   the Q1 WHERE equation copied to the row j2 of T2 of the P2 generator
   (v2, j3, e3), an equation of P1 (pv_ax; cep_eqs_in for o1). *)
Definition ecl_cv_F_eqs_w1 : Prop :=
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* F_EQS_W2 (about 350 lines; premise FB_GEN). A translated Q2 WHERE
   equation of the composite block of e3, copied to a row j3: each side
   is TR of the Q2 WHERE side copied at j3 (P2), so by FB_GEN F sends it
   to the generator at the side's row in T2; both sides have one row
   since the Q2 WHERE copy is an equation of P2 (sat_presents of P2,
   clauses 3 and 4). *)
Definition ecl_cv_F_eqs_w2 : Prop :=
  ecl_cv_FB_gen ->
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* F_EQS_FK (about 350 lines; premise FB_GEN). A foreign key equation of
   Pc for k: e3 -> e3' at a row j3 of J: generator (w, fk(j3), e3') =
   the composite image of w copied at j3. F sends the left side to the
   generator of (v1, row of (v2, fk(j3), e3')); the right side is TR of
   Q2's image of v2 copied at j3, so by FB_GEN it goes to the generator
   at that term's row; P2's foreign key equation for k at j3 makes the
   two rows one (sat_presents of P2). *)
Definition ecl_cv_F_eqs_fk : Prop :=
  ecl_cv_FB_gen ->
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* F_EQS (about 250 lines; premises F_EQS_W1, F_EQS_W2, F_EQS_FK, JA).
   Every equation of Pc: cep_eqs_in sorts it into J's type-algebra
   equations (none, JA), WHERE copies of the composite block of t3 at a
   row of J (query_comp builds that WHERE from the renamed Q1 WHERE
   lists and the translated Q2 WHERE list: W1, W2), foreign key
   equations (FK), attribute equations (none, no attributes). *)
Definition ecl_cv_F_eqs : Prop :=
  ecl_cv_F_eqs_w1 -> ecl_cv_F_eqs_w2 -> ecl_cv_F_eqs_fk -> ecl_cv_ja ->
  ecl_cv_FB_gen ->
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* B_EQS_WHERE (about 150 lines; premise TR_WHERE). A Q1 WHERE equation
   of the block of e2 copied at a row j2 of T2: B carried over the copy
   is ecl_cv_subst (TR rep) of the equation (rep the representative of
   j2, a term of entity e2 by sat_presents clause 2 of P2), so TR_WHERE. *)
Definition ecl_cv_B_eqs_where : Prop :=
  ecl_cv_tr_where ->
  ecl_cv_tr_sort -> ecl_cv_frozen_interp ->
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* B_EQS_FK (about 250 lines; premises TR_PROV, TR_SORT). A foreign key
   equation of P1 for k: e2 -> e2' at a row j2 of T2: generator
   (v0, fk(j2), e2') = Q1's image of v0 copied at j2. B sends the left
   side to TR rep' v0 (rep' of fk(j2)) and the right side to TR (t_fk k
   rep) v0 (by the definition of TR; the clause q_fk_of agrees with
   q_fk_transform); rep' and t_fk k rep are provably equal in P2
   (sat_presents clause 5), so TR_PROV. *)
Definition ecl_cv_B_eqs_fk : Prop :=
  ecl_cv_tr_prov -> ecl_cv_tr_sort ->
  ecl_cv_tr_where -> ecl_cv_frozen_interp ->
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* B_EQS (about 200 lines; premises B_EQS_WHERE, B_EQS_FK, SKS2). Every
   equation of P1: cep_eqs_in for o1 sorts it into o2's type-algebra
   equations (none, SKS2), Q1 WHERE copies at a row of T2 (WHERE), and
   foreign key equations (FK); no attribute equations. *)
Definition ecl_cv_B_eqs : Prop :=
  ecl_cv_B_eqs_where -> ecl_cv_B_eqs_fk -> ecl_cv_sks2 ->
  ecl_cv_tr_sort -> ecl_cv_tr_where -> ecl_cv_frozen_interp -> ecl_cv_tr_prov -> ecl_cv_ja ->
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* ROUND_C (about 250 lines; premises TR_PROV, TR_SORT). B after F on a
   generator (w, j3, t3) of Pc: F gives (v1, j2, e2), B gives TR rep v1;
   rep is provably equal in P2 to the generator (v2, j3, t3) (sat_
   presents clause 6), so by TR_PROV TR rep v1 is provably equal to TR
   (v2, j3, t3) v1 = (name of (v2, v1), j3, t3) = (w, j3, t3) (iso fwd
   after bwd; nm injective, NoDup of the FROM lists). *)
Definition ecl_cv_round_c : Prop :=
  ecl_cv_tr_prov -> ecl_cv_tr_sort ->
  ecl_cv_tr_where -> ecl_cv_frozen_interp ->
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

(* ROUND_1 (about 100 lines; premise FB_GEN). F after B on a generator
   (v1, j2, e2) of P1: B gives TR rep v1, rep of row j2 (whose row in T2
   is j2: sat_presents clauses 2, 3, 4 of P2), and FB_GEN. *)
Definition ecl_cv_round_1 : Prop :=
  ecl_cv_FB_gen ->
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
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 ->
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    let Pc := Spec.eval_coeval.cv_out_pres oc in
    let P2 := Spec.eval_coeval.cv_out_pres o2 in
    let P1 := Spec.eval_coeval.cv_out_pres o1 in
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

Theorem ecl_cv_assemble :
  ecl_cv_map_valid -> ecl_cv_tf_sort -> ecl_cv_tf_round ->
  ecl_cv_tables_iso -> ecl_cv_frozen_interp ->
  ecl_cv_sch -> ecl_cv_ja -> ecl_cv_sks2 -> ecl_cv_sks ->
  ecl_cv_F_sort -> ecl_cv_tr_sort -> ecl_cv_B_sort ->
  ecl_cv_tr_where -> ecl_cv_tr_prov -> ecl_cv_FB_gen ->
  ecl_cv_F_eqs_w1 -> ecl_cv_F_eqs_w2 -> ecl_cv_F_eqs_fk -> ecl_cv_F_eqs ->
  ecl_cv_B_eqs_where -> ecl_cv_B_eqs_fk -> ecl_cv_B_eqs ->
  ecl_cv_round_c -> ecl_cv_round_1 ->
  Spec.eval_comp_law.coeval_comp_iso.
Proof.
  intros Hmv Hts Htr Hti Hfi Hsch Hja Hsks2 Hsks HFs Htrs HBs Htw Htp HFB
    Hw1 Hw2 Hfk HFe HBw HBfk HBe Hrc Hr1.
  unfold Spec.eval_comp_law.coeval_comp_iso.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1.
  pose (G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec).
  pose (K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec).
  pose (G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  pose (K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec).
  intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17.
  assert (C : ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1) by exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 H17)))))))))))))))).
  pose proof (Hsch TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 C) as Esch. cbv zeta in Esch.
  destruct Esch as (Ec & E1 & _).
  pose proof (Hsks Hja Hsks2 TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 C) as Esks. cbv zeta in Esks.
  destruct Esks as (Skc & Sk1).
  pose proof (HFs TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 C) as XFs. cbv zeta in XFs.
  pose proof (HFe Hw1 Hw2 Hfk Hja HFB TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 C) as XFe. cbv zeta in XFe.
  pose proof (HBs Htrs TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 C) as XBs. cbv zeta in XBs.
  pose proof (HBe HBw HBfk Hsks2 Htrs Htw Hfi Htp Hja TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 C) as XBe. cbv zeta in XBe.
  pose proof (Hrc Htp Htrs Htw Hfi TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 C) as XRc. cbv zeta in XRc.
  pose proof (Hr1 HFB TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 C) as XR1. cbv zeta in XR1.
  pose proof (Proofs.eval_coeval_sat_presents.eval_coeval_sat_presents_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec
    o dc fuel orderc reduction require fast XJc XQc (inst_sch IJ) JT JA Q oc
    H12 H15) as SPc.
  pose proof (Proofs.eval_coeval_sat_presents.eval_coeval_sat_presents_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec K3D Obj_eq_dec
    o d1 fuel order1 reduction require fast XJ1 XQ1
    (inst_sch (Spec.eval_coeval.cv_out_pres o2))
    (Spec.eval_coeval.cv_out_tables o2) (Spec.eval_coeval.cv_out_talg o2)
    Q1 o1 H14 H17) as SP1.
  cbv zeta in SPc, SP1.
  exact (Hti Hmv Hts Htr Cls _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D G2D K2D
    Obj_eq_dec En1_eq_dec java_tys obj_test (q_src Q1)
    (Spec.eval_coeval.cv_out_pres oc) (Spec.eval_coeval.cv_out_pres o1)
    (Spec.eval_coeval.cv_out_tables oc) (Spec.eval_coeval.cv_out_talg oc)
    (Spec.eval_coeval.cv_out_tables o1) (Spec.eval_coeval.cv_out_talg o1)
    _ _ Ec E1 (proj1 (proj2 H3)) Skc Sk1 SPc SP1
    (conj XFs XFe) (conj XBs XBe) XRc XR1).
Qed.

Print Assumptions ecl_cv_assemble.
