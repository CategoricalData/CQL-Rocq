(* Interface 5 (piece sigma-by-chase).
   Splits two open leaves into pieces:
     - Proofs.sigma_by_chase_sub3_qgens.sq_qgens_AB (the A/B half of
       sbc3_qgens: generators of the pushout's A and B nodes read back);
     - Proofs.sigma_by_chase_sub3_check.sk3_rest (inst_wf clauses 3-5 of
       the pushout's presentation);
   and, as a third target, Proofs.sigma_by_chase_sub3_qeqs.sqe_split.
   Each piece is one Prop Definition below: shared round-structure and
   generic pieces first, then the qgens pieces, the sk3_rest pieces and
   the sqe_split pieces.  The tops sbc5_qgens_glue, sbc5_check_glue and
   sbc5_qeqs_glue take the other pieces as premises; the assembly
   (Proofs.sigma_by_chase_assembly5) applies them with the pieces and
   the already proved sbc3_* / rnt_* theorems.
   Checked on real first rounds: Examples/sigma_by_chase_r9_iface5_tests.v. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_saturate_correct Spec.base_instance_check
  Spec.base_schema_check Spec.base_decide_sound Spec.sigma_pointwise
  Spec.base_translate Proofs.sigma_by_chase_iface3
  Proofs.sigma_by_chase_sub3_qgens Proofs.sigma_by_chase_sub3_check
  Proofs.sigma_by_chase_sub3_qeqs.
Import Proofs.sigma_by_chase_iface3.

Local Abbreviation EqDec X := (forall x y : X, {x = y} + {x <> y}).
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Shared definitions.                                                  *)
(* ------------------------------------------------------------------ *)

(* What sbc3_parts_shape says of one part p: it is a trigger of the rule
   e0 of the S-entity s, at the row representative r of J. *)
Definition sbc5_part {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
    (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S) (Obj_eq_dec : EqDec Obj)
    (x : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (p : ch_parts V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Gen Sk Obj)
    (s : En1)
    (r : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    (e0 : ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj) : Prop :=
  In s (sch_ens (map_src M)) /\
  In e0 (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) /\ sbc_ed_en e0 = Some s /\
  Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
    (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
    G_eq_dec S_eq_dec Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J) (inl s) r /\
  chp_xxx p = [(chg_new (chp_pos p) x, t_gen (chg_new (chp_pos p) x))] /\
  chp_aaa p = [(chg_new (chp_pos p) x, ch_rename inj_g inj_s r)] /\
  chp_yyy p = [] /\ chp_bbb p = [] /\
  chp_front p = Build_inst_pres C [(x, inl s)] [] [] /\
  inst_sch (chp_back p) = C /\
  inst_gens (chp_back p) = [(x, inl s)] /\
  inst_sks (chp_back p) = [] /\
  (forall q, In q (inst_eqs (chp_back p)) <->
     exists l r', In (l, r') (ed_ewh e0) /\
       q = Build_inst_eq
             (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] l)
             (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] r')).

(* A frozen term of part k seen in the pushout's B node. *)
Definition sbc5_atB {V Ty Sym Fk Att Gen Sk Obj : Type} (k : nat)
    : term V Ty Sym Fk Att V V Obj
      -> term V Ty Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj :=
  ch_rename (fun v => (chn_B, @chg_new Gen V k v)) (fun v => (chn_B, @chk_new Sk V k v)).

(* ================================================================== *)
(* Shared pieces: the shape of the round's pushout J'.                 *)
(* ps: the round's parts (sbc3_parts_shape gives them); k x stands for  *)
(* chg_new (chp_pos p) x, the one generator of part p's front and back. *)
(* ================================================================== *)

(* S1 sbc5_sch.  J' is on C.  Route: sq_round_out, colimit_ok_iff_proof,
   colim_pres_sch_proof (the pushout's schema is cs_schema = C). *)
Definition sbc5_sch : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    inst_sch (chi_pres J') = C.

(* S2 sbc5_gens_cls.  Each generator of J' is (C, inj_g g) for a
   generator g of J with the same entity, or (A, k x) / (B, k x) for a
   part p of the rule of an S-entity s, of entity inl s.
   Route: colim_pres_gens_iff_proof on the pushout; node C as in
   sq_qgens_C; nodes A, B: A0 / E0 are renamed coproducts
   (colim_pres_gens_iff_proof again on oa / oe, nodes = map chp_pos ps),
   front / back gens [(x, inl s)] from sbc3_parts_shape. *)
Definition sbc5_gens_cls : Prop :=
  sbc3_parts_shape ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    forall ps,
    ch_all_parts V_eq_dec inj_g inj_s (chi_tables J) 0
      (dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
                   G_eq_dec S_eq_dec Obj_eq_dec) ts) = inl ps ->
    forall g' en, In (g', en) (inst_gens (chi_pres J')) ->
      (exists g, g' = (chn_C, inj_g g) /\ In (g, en) (inst_gens (chi_pres J))) \/
      (exists p s r e0, In p ps /\
        sbc5_part V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec Obj_eq_dec x M C eds0 J
        inj_g inj_s p s r e0 /\
        en = inl s /\
        (g' = (chn_A, (chg_new (chp_pos p) x)) \/ g' = (chn_B, (chg_new (chp_pos p) x)))).

(* S3 sbc5_sks_cls.  Every labelled null of J' is a renamed null of J
   (fronts and backs have none: sbc3_parts_shape).  Copy
   sqs_cop_sks_empty of sub3_qsks.v for the A0 / E0 half. *)
Definition sbc5_sks_cls : Prop :=
  sbc3_parts_shape ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    forall k ty, In (k, ty) (inst_sks (chi_pres J')) ->
      exists s0, k = (chn_C, inj_s s0) /\ In (s0, ty) (inst_sks (chi_pres J)).

(* S4 sbc5_eqs_cls.  Each equation of J' is one of
   - a J equation renamed by sbc3_up (node C);
   - a frozen conclusion of a part's rule, at (B, k x) (node B; node A
     has no equations: fronts have none);
   - the che_A edge equation (A, k x) = (B, k x);
   - the che_B edge equation (A, k x) = up r, r the part's row repr.
   No null-edge equations (A0 has no nulls).  Route:
   colim_pres_eqs_iff_proof; fusion lemmas tag_term n (ch_rename fg fs w)
   = ch_rename (fun g => (n, fg g)) (fun s => (n, fs s)) w; xxx / aaa
   lookups as in S6. *)
Definition sbc5_eqs_cls : Prop :=
  sbc3_parts_shape ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    forall ps,
    ch_all_parts V_eq_dec inj_g inj_s (chi_tables J) 0
      (dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
                   G_eq_dec S_eq_dec Obj_eq_dec) ts) = inl ps ->
    forall q, In q (inst_eqs (chi_pres J')) ->
      (exists q0, In q0 (inst_eqs (chi_pres J)) /\
         q = Build_inst_eq (sbc3_up inj_g inj_s (ieq_lhs q0)) (sbc3_up inj_g inj_s (ieq_rhs q0))) \/
      (exists p s r e0 l r', In p ps /\
        sbc5_part V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec Obj_eq_dec x M C eds0 J
        inj_g inj_s p s r e0 /\
        In (l, r') (ed_ewh e0) /\
        q = Build_inst_eq (sbc5_atB (chp_pos p) (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] l))
                          (sbc5_atB (chp_pos p) (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] r'))) \/
      (exists p s r e0, In p ps /\
        sbc5_part V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec Obj_eq_dec x M C eds0 J
        inj_g inj_s p s r e0 /\
        q = Build_inst_eq (t_gen (chn_A, (chg_new (chp_pos p) x))) (t_gen (chn_B, (chg_new (chp_pos p) x)))) \/
      (exists p s r e0, In p ps /\
        sbc5_part V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec Obj_eq_dec x M C eds0 J
        inj_g inj_s p s r e0 /\
        q = Build_inst_eq (t_gen (chn_A, (chg_new (chp_pos p) x))) (sbc3_up inj_g inj_s r)).

(* S5 sbc5_ab_in.  Conversely, each part puts its generators, its edge
   equations and its frozen conclusions into J'.  Route: the "<-"
   directions of colim_pres_gens_iff / eqs_iff; first_keys keeps the
   entries since positions are distinct (map chp_pos ps = seq). *)
Definition sbc5_ab_in : Prop :=
  sbc3_parts_shape ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    forall ps,
    ch_all_parts V_eq_dec inj_g inj_s (chi_tables J) 0
      (dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
                   G_eq_dec S_eq_dec Obj_eq_dec) ts) = inl ps ->
    forall p s r e0, In p ps ->
      sbc5_part V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec Obj_eq_dec x M C eds0 J
        inj_g inj_s p s r e0 ->
      In ((chn_A, (chg_new (chp_pos p) x)), inl s) (inst_gens (chi_pres J')) /\
      In ((chn_B, (chg_new (chp_pos p) x)), inl s) (inst_gens (chi_pres J')) /\
      In (Build_inst_eq (t_gen (chn_A, (chg_new (chp_pos p) x))) (t_gen (chn_B, (chg_new (chp_pos p) x)))) (inst_eqs (chi_pres J')) /\
      In (Build_inst_eq (t_gen (chn_A, (chg_new (chp_pos p) x))) (sbc3_up inj_g inj_s r)) (inst_eqs (chi_pres J')) /\
      (forall l r', In (l, r') (ed_ewh e0) ->
         In (Build_inst_eq (sbc5_atB (chp_pos p) (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] l))
                           (sbc5_atB (chp_pos p) (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] r'))) (inst_eqs (chi_pres J'))).

(* S6 sbc5_aaa_at.  The aaa entry of k x is the part's own (positions
   are seq 0.., hence NoDup; each part's aaa has the one key k x). *)
Definition sbc5_aaa_at : Prop :=
  sbc3_parts_shape ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    forall ps,
    ch_all_parts V_eq_dec inj_g inj_s (chi_tables J) 0
      (dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
                   G_eq_dec S_eq_dec Obj_eq_dec) ts) = inl ps ->
    forall p s r e0, In p ps ->
      sbc5_part V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec Obj_eq_dec x M C eds0 J
        inj_g inj_s p s r e0 ->
      assoc_lookup (ch_gen_eq_dec Gen_eq_dec V_eq_dec) (chg_new (chp_pos p) x) (sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec inj_g inj_s J ts)
        = Some (ch_rename inj_g inj_s r).

(* ================================================================== *)
(* Shared pieces: equational and typing tools (generic).               *)
(* ================================================================== *)

(* L1 sbc5_litp_kit.  sbc2_litp is an equivalence containing the
   presentation's equations and closed under foreign keys, for terms
   with sorts.  Route: pv_ax (instance equations are collage axioms in
   context []), pv_symm, pv_trans with the literal lists appended
   (provable is monotone in with_lits: the theory only grows), pv_fk;
   sort_of in th gives sort_of in with_lits th L. *)
Definition sbc5_litp_kit : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att) (Gen_eq_dec : EqDec Gen)
         (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj) (En_eq_dec : EqDec En)
         (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj),
    let th := Spec.base_saturate_correct.col_theory (inst_collage Q) in
    let so := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th [] in
    let lp := sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q in
    (forall a b srt, In (Build_inst_eq a b) (inst_eqs Q) ->
       so a = Some srt -> so b = Some srt -> lp a b) /\
    (forall a srt, so a = Some srt -> lp a a) /\
    (forall a b, lp a b -> lp b a) /\
    (forall a b c, lp a b -> lp b c -> lp a c) /\
    (forall k a b srt, lp a b -> so (t_fk k a) = Some srt -> so (t_fk k b) = Some srt ->
       lp (t_fk k a) (t_fk k b)).

(* Y1 sbc5_rename_sort.  Renaming into a presentation on the same schema
   that holds the renamed generators and nulls (and names one entity /
   type per name) keeps ic_has_sort.  Route: term_induction_proof;
   maps_to in Q1 gives In, In (fg g, e) in Q2, maps_to by keys_agree
   (maps_to_iff_in). *)
Definition sbc5_rename_sort : Prop :=
  forall (V Ty En Sym Fk Att G1 S1 G2 S2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (G2_eq_dec : EqDec G2) (S2_eq_dec : EqDec S2)
         (fg : G1 -> G2) (fs : S1 -> S2)
         (Q1 : inst_pres V Ty En Sym Fk Att G1 S1 Obj)
         (Q2 : inst_pres V Ty En Sym Fk Att G2 S2 Obj),
    inst_sch Q2 = inst_sch Q1 ->
    (forall g e, In (g, e) (inst_gens Q1) -> In (fg g, e) (inst_gens Q2)) ->
    (forall s ty, In (s, ty) (inst_sks Q1) -> In (fs s, ty) (inst_sks Q2)) ->
    keys_agree (inst_gens Q2) -> keys_agree (inst_sks Q2) ->
    forall w srt,
      Spec.base_instance_check.ic_has_sort java_tys obj_test Q1 w srt ->
      Spec.base_instance_check.ic_has_sort java_tys obj_test Q2 (ch_rename fg fs w) srt.

(* Y2 sbc5_en_sort.  An entity-sorted ground term (pres_en_term: built
   from generators and foreign keys) of a checked presentation has that
   entity as ic_has_sort.  Route: induction on t; kb_sort of t_gen /
   t_fk reads the collage's (first) gens / fks entries; sch_check gives
   fk targets declared, inst_check gives gen entities declared. *)
Definition sbc5_en_sort : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att) (Gen_eq_dec : EqDec Gen)
         (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj) (En_eq_dec : EqDec En)
         (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj) en w,
    Spec.base_schema_check.sch_check java_tys obj_test V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec (inst_sch Q)
      = Spec.base_schema_check.sch_ok ->
    Spec.base_instance_check.inst_check java_tys obj_test V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Q
      = Spec.base_instance_check.inst_ok ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q en w ->
    Spec.base_instance_check.ic_has_sort java_tys obj_test Q w (s_en en).

(* Y3 sbc5_concl_sort.  The rules' conclusions, frozen at x and renamed
   so that x lands on a generator of entity inl s of a presentation Q on
   C, are ic_has_sort-typed in Q, both sides one sort.  Route: eds0 =
   sbc_eds (fk rules ++ att rules); fk rule: link s' (src k x) and
   apply_path (dst path) (link s x), typed by rnt_map_fk_proof
   (path typed in dst_decls) and C's fks (sbc_schema); att rule:
   inl a x and (lift (ai_term i))[v:= link s x], typed by
   rnt_map_att_proof.  Needs a has_sort lift of dst_decls terms into
   ic_decls Q (the has_sort analogue of rnt_lift_sort). *)
Definition sbc5_concl_sort : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    forall (G2 S2 : Type) (G2_eq_dec : EqDec G2)
           (Q : inst_pres V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G2 S2 Obj)
           (fg : V -> G2) (fs : V -> S2) s e0 l r,
      inst_sch Q = C -> keys_agree (inst_gens Q) ->
      In (fg x, inl s) (inst_gens Q) ->
      In e0 (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) -> sbc_ed_en e0 = Some s -> In (l, r) (ed_ewh e0) ->
      exists srt,
        Spec.base_instance_check.ic_has_sort java_tys obj_test Q
          (ch_rename fg fs (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] l)) srt /\
        Spec.base_instance_check.ic_has_sort java_tys obj_test Q
          (ch_rename fg fs (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] r)) srt.

(* ================================================================== *)
(* Pieces for sq_qgens_AB (the A/B half of sbc3_qgens).                *)
(* ================================================================== *)

(* T1 sbc5_trig_cover (trigger completeness, the hard part).  For each
   term w of entity inl s of J and the rule e0 of s, either the rule is
   met at w in J, or some part p of the round is a trigger of e0 whose
   row representative r equals w in J.  Route: generalize
   sub_rules_of_no_triggers.v (the case ts = []): w equals its row's
   representative (sat_presents); the row is either a trigger (then it
   is in dedup ts, so some part has it: ch_all_parts / ch_gen_parts) or
   all its conclusions are decided equal by chi_q (decider right, using
   rnt_typed_goal, now closed by rnt_assembly). *)
Definition sbc5_trig_cover : Prop :=
  sbc3_parts_shape ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    forall ps,
    ch_all_parts V_eq_dec inj_g inj_s (chi_tables J) 0
      (dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
                   G_eq_dec S_eq_dec Obj_eq_dec) ts) = inl ps ->
    forall e0 s w,
      In e0 (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) -> sbc_ed_en e0 = Some s ->
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J) (inl s) w ->
      (forall l r, In (l, r) (ed_ewh e0) ->
         sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
        G_eq_dec S_eq_dec Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J)
        (Spec.base_translate.term_subst1 V_eq_dec x w (Spec.base_translate.sch_term_lift l))
        (Spec.base_translate.term_subst1 V_eq_dec x w (Spec.base_translate.sch_term_lift r))) \/
      (exists p r0, In p ps /\
         sbc5_part V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec Obj_eq_dec x M C eds0 J
        inj_g inj_s p s r0 e0 /\
         sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
        G_eq_dec S_eq_dec Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J)
        w
        r0).

(* T2 sbc5_fired.  A fired rule holds in J' at up r, r the part's row
   representative.  Route: S5 gives the frozen conclusion at (B, k x)
   and the edge equations; sbc5_atB k (frozen l) = l[x:= (B, k x)];
   (B, k x) = (A, k x) = up r; congruence through l (sorts: sbc3_rename_lit
   of rnt_typed_goal's sorts in J, and the sort of (B, k x)). *)
Definition sbc5_fired : Prop :=
  sbc3_parts_shape ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    forall ps,
    ch_all_parts V_eq_dec inj_g inj_s (chi_tables J) 0
      (dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
                   G_eq_dec S_eq_dec Obj_eq_dec) ts) = inl ps ->
    forall p s r e0 l r', In p ps ->
      sbc5_part V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec Obj_eq_dec x M C eds0 J
        inj_g inj_s p s r e0 ->
      In (l, r') (ed_ewh e0) ->
      sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
        (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J')
        (Spec.base_translate.term_subst1 V_eq_dec x (sbc3_up inj_g inj_s r) (Spec.base_translate.sch_term_lift l))
        (Spec.base_translate.term_subst1 V_eq_dec x (sbc3_up inj_g inj_s r) (Spec.base_translate.sch_term_lift r')).

(* T3 sbc5_round_rules.  Every rule holds in J' at up w, for every term
   w of entity inl s of J.  Route: T1; met case: sbc3_rename_lit and
   sbc3_c_node carry litp from J to J', with up (l[x:= w]) =
   l[x:= up w]; fired case: T2 at r and congruence w = r. *)
Definition sbc5_round_rules : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    forall e0 s l r w,
      In e0 (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) -> sbc_ed_en e0 = Some s -> In (l, r) (ed_ewh e0) ->
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J) (inl s) w ->
      sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
        (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J')
        (Spec.base_translate.term_subst1 V_eq_dec x (sbc3_up inj_g inj_s w) (Spec.base_translate.sch_term_lift l))
        (Spec.base_translate.term_subst1 V_eq_dec x (sbc3_up inj_g inj_s w) (Spec.base_translate.sch_term_lift r)).

(* R sbc5_round_glue.  T3 from T1 and T2: the met case moves to J' by
   sbc3_rename_lit_proof and sbc3_c_node_proof (up (l[x:= w]) =
   l[x:= up w], a ch_rename / term_subst1 fusion); the fired case is
   T2 at r0, then congruence through l along up w = up r0 (L1, and the
   pv_subst rule of provable for the term_subst1 context). *)
Definition sbc5_round_glue : Prop :=
  sbc5_trig_cover -> sbc5_fired -> sbc5_litp_kit -> sbc5_round_rules.

(* K sbc5_q_key.  A term r of entity inl s of J, seen in the C node of
   J' through inj, reads back to a term p of P of the entity M s, whose
   theta' image p' is linked to up r in J'.  Route: induction on r
   (pres_en_term: generators and src foreign keys only, since inl s is
   an S-entity); generator: clause 5 of sbc2_shape, renamed (as in
   sq_qgens_C); r = src k w0: back = apply_path path (back w0), the fk
   rule at up w0 (T3), theta' commutes with apply_path, congruence;
   the sort of apply_path path p0 in P from rnt_map_fk_proof. *)
Definition sbc5_q_key : Prop :=
  sbc5_round_rules ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    forall s r,
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J) (inl s) r ->
      exists p e2,
        sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M (sbc3_igbC Gen_eq_dec V_eq_dec inj_g J igb) (sbc3_isbC Sk_eq_dec V_eq_dec inj_s J isb) (ch_rename inj_g inj_s r) = Some p /\
        sbc2_en_back En1_eq_dec M (inl s) = Some e2 /\
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out) e2 p /\
        exists p', sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t' p = Some p' /\
          sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
        (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J')
        (t_fk (sbcf_link s) (sbc3_up inj_g inj_s r))
        p'.

(* Q sbc5_qgens_glue (top).  The A/B half from the pieces: g' = (A|B,
   k x) of entity inl s; igb' g' = back (aaa entry) by S6; K at r;
   link s (A|B, k x) = link s (up r) in J' by S5's edge equations and
   L1 (fk congruence, sorts of (A|B, k x) from the gens and of up r from
   sbc3_rename_lit). *)
Definition sbc5_qgens_glue : Prop :=
  sbc5_gens_cls -> sbc5_ab_in -> sbc5_aaa_at -> sbc5_litp_kit ->
  sbc5_q_key -> sbc5_round_rules ->
  Proofs.sigma_by_chase_sub3_qgens.sq_qgens_AB.

(* ================================================================== *)
(* Pieces for sk3_rest (inst_wf clauses 3-5 of J').                    *)
(* ================================================================== *)

(* C sbc5_check_glue (top).  Clause 3: S2 (C case: J's inst_wf; A/B
   case: inl s with s in S's entities, declared in C by sbc_schema).
   Clause 4: S3 and J's inst_wf.  Clause 5: S4; C case Y1 on J's
   ic_eq_wf (sbc3_c_node gives the renamed names and keys_agree);
   B case Y3 at fg v = (B, chg_new k v); edge (A, k x) = (B, k x): two
   generators of entity inl s (S5, keys_agree); edge (A, k x) = up r:
   Y2 on J then Y1. *)
Definition sbc5_check_glue : Prop :=
  sbc3_parts_shape -> sbc3_c_node ->
  sbc5_sch -> sbc5_gens_cls -> sbc5_sks_cls -> sbc5_eqs_cls -> sbc5_ab_in ->
  sbc5_rename_sort -> sbc5_en_sort -> sbc5_concl_sort ->
  Proofs.sigma_by_chase_sub3_check.sk3_rest.

(* ================================================================== *)
(* Pieces for sqe_split (the A/B half of sbc3_qeqs).                   *)
(* ================================================================== *)

(* B sbc5_rule_back.  A part's frozen conclusions at (B, k x) read back
   (through igb', isb') to terms equal in P.  Route: igb' (B, k x) =
   back (aaa entry) = back (inj r) (S6), so back (atB (frozen l)) =
   back (l[x:= inj r]) (link dropped); the rule read back along M is
   an equation of P (P presents Sigma: the fk / att image equations,
   as in sub4_back_hom); K gives back r with its sort in P. *)
Definition sbc5_rule_back : Prop :=
  sbc3_parts_shape -> sbc5_aaa_at -> sbc5_q_key -> sbc5_round_rules ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    forall ps,
    ch_all_parts V_eq_dec inj_g inj_s (chi_tables J) 0
      (dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
                   G_eq_dec S_eq_dec Obj_eq_dec) ts) = inl ps ->
    forall p s r e0 l r', In p ps ->
      sbc5_part V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec Obj_eq_dec x M C eds0 J
        inj_g inj_s p s r e0 ->
      In (l, r') (ed_ewh e0) ->
      exists a b,
        sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M (sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb isb inj_g inj_s J (sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec inj_g inj_s J ts)) (sbc3_isb' Sk_eq_dec V_eq_dec inj_s J isb) (sbc5_atB (chp_pos p) (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] l)) = Some a /\
        sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M (sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb isb inj_g inj_s J (sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec inj_g inj_s J ts)) (sbc3_isb' Sk_eq_dec V_eq_dec inj_s J isb) (sbc5_atB (chp_pos p) (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] r')) = Some b /\
        sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out) a b.

(* E sbc5_qeqs_glue (top).  sqe_split from S4: C case left; B case
   sbc5_rule_back; edge cases: both sides read back to back (inj r)
   (S6; igbC on the C side), and K gives its sort in P, so refl (L1 in
   P). *)
Definition sbc5_qeqs_glue : Prop :=
  sbc5_eqs_cls -> sbc5_aaa_at -> sbc5_q_key -> sbc5_round_rules ->
  sbc5_rule_back -> sbc5_litp_kit ->
  Proofs.sigma_by_chase_sub3_qeqs.sqe_split.

