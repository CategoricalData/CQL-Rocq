(* Interface round 3 of piece sigma-by-chase: the pieces of
   Proofs.sigma_by_chase_sub_round_stage.srs_round_rest.

   srs_round_rest asks, for one chase round J --(u)--> J' of the Sigma
   rules from a stage (J, t) of sbc2_stage_pre, with t' = t; u:
     inst_check of J''s presentation, sbc2_typed of its tables,
     sbc2_declared of J', and sbc2_shape of (J', t') for some read-back
     witnesses igb', isb'.
   Here the witnesses are given (sbc3_igb', sbc3_isb'): a C-node name
   (chn_C, c) reads back as the old igb / isb of the J name with
   inj c; an A- or B-node name (n, chg_new k x) reads back as the
   trigger row's representative r (the round's aaa entry) read back by
   the old witnesses; A- and B-node nulls do not exist.

   Pieces (closed Props; each states the hypotheses of srs_round_rest,
   bundled as sbc3_ctx):
     mid:  sbc3_parts_shape, sbc3_compose_img, sbc3_c_node (under the
           round), sbc3_rename_lit (generic, no round);
     top:  sbc3_check, sbc3_declared, sbc3_igens, sbc3_isks, sbc3_ieqs,
           sbc3_qgens, sbc3_qsks, sbc3_qeqs; a top piece may take mid
           pieces as hypotheses (never another top piece).
   Proved in Proofs.sigma_by_chase_assembly3 from them, without further
   hypotheses: sbc2_typed (by sbc2_sat_typed_proof), the schema clause,
   the source clause and the null-domain clause of the shape. *)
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
  Spec.base_schema_check Spec.base_decide_sound Spec.sigma_pointwise.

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

(* A term of J seen in the pushout's C node (u's action). *)
Definition sbc3_up {V Ty Sym Fk Att Gen Sk G S Obj : Type}
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    : term V Ty Sym Fk Att G S Obj
      -> term V Ty Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj :=
  ch_rename (fun g => (chn_C, inj_g g)) (fun s => (chn_C, inj_s s)).

(* f of the first name of gs whose inj is c. *)
Definition sbc3_lookup {G X E R : Type} (X_eq_dec : EqDec X)
    (inj : G -> X) (gs : list (G * E)) (f : G -> option R) (c : X)
    : option R :=
  match find (fun p => if X_eq_dec (inj (fst p)) c then true else false) gs with
  | Some p => f (fst p)
  | None => None
  end.

(* The aaa entries of the round's parts (empty if the parts fail). *)
Definition sbc3_aaa {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att) (G_eq_dec : EqDec G)
    (S_eq_dec : EqDec S) (Obj_eq_dec : EqDec Obj)
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (J : ch_inst V Ty En Sym Fk Att G S Obj)
    (ts : list (ch_trigger V Ty En Sym Fk Att G S Obj))
    : list (ch_gen Gen V * term V Ty Sym Fk Att (ch_gen Gen V) (ch_sk Sk V) Obj) :=
  match ch_all_parts V_eq_dec inj_g inj_s (chi_tables J) 0
          (dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                       Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec) ts) with
  | inl ps => flat_map chp_aaa ps
  | inr _ => []
  end.

(* The read-back of the round's names ch_gen Gen V / ch_sk Sk V: by the
   J name with that inj. *)
Definition sbc3_igbC {V Ty En Sym Fk Att Gen Obj G S R : Type}
    (Gen_eq_dec : EqDec Gen) (V_eq_dec : EqDec V)
    (inj_g : G -> ch_gen Gen V) (J : ch_inst V Ty En Sym Fk Att G S Obj)
    (igb : G -> option R) : ch_gen Gen V -> option R :=
  sbc3_lookup (ch_gen_eq_dec Gen_eq_dec V_eq_dec) inj_g
    (inst_gens (chi_pres J)) igb.

Definition sbc3_isbC {V Ty En Sym Fk Att Sk Obj G S R : Type}
    (Sk_eq_dec : EqDec Sk) (V_eq_dec : EqDec V)
    (inj_s : S -> ch_sk Sk V) (J : ch_inst V Ty En Sym Fk Att G S Obj)
    (isb : S -> option R) : ch_sk Sk V -> option R :=
  sbc3_lookup (ch_sk_eq_dec Sk_eq_dec V_eq_dec) inj_s
    (inst_sks (chi_pres J)) isb.

(* The witnesses igb', isb' for the pushout's names. *)
Definition sbc3_igb' {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    (aaa : list (ch_gen Gen V *
                 term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                   (ch_gen Gen V) (ch_sk Sk V) Obj))
    (p : ch_g Gen V) : option (term V Ty Sym Fk2 Att2 Gen Sk Obj) :=
  match fst p with
  | chn_C => sbc3_igbC Gen_eq_dec V_eq_dec inj_g J igb (snd p)
  | _ =>
      match assoc_lookup (ch_gen_eq_dec Gen_eq_dec V_eq_dec) (snd p) aaa with
      | Some r =>
          sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M
            (sbc3_igbC Gen_eq_dec V_eq_dec inj_g J igb)
            (sbc3_isbC Sk_eq_dec V_eq_dec inj_s J isb) r
      | None => None
      end
  end.

Definition sbc3_isb' {V Ty En Sym Fk Att Sk Obj G S R : Type}
    (Sk_eq_dec : EqDec Sk) (V_eq_dec : EqDec V)
    (inj_s : S -> ch_sk Sk V) (J : ch_inst V Ty En Sym Fk Att G S Obj)
    (isb : S -> option R) (p : ch_s Sk V) : option R :=
  match fst p with
  | chn_C => sbc3_isbC Sk_eq_dec V_eq_dec inj_s J isb (snd p)
  | _ => None
  end.

(* The hypotheses of srs_round_rest, as one Prop. *)
Definition sbc3_ctx {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type}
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
    (fuel rfuel fuel_s : nat)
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
    (ts : list (ch_trigger V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2)
                  (Att1 + Att2) G S Obj))
    (J' : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
            (ch_g Gen V) (ch_s Sk V) Obj)
    (u : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           G S (ch_g Gen V) (ch_s Sk V) Obj)
    (t' : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
            Gen Sk (ch_g Gen V) (ch_s Sk V) Obj) : Prop :=
  (forall a b, inj_g a = inj_g b -> a = b) /\
  (forall a b, inj_s a = inj_s b -> a = b) /\
  sbc2_stage_pre java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
    C eds0 igb isb J t /\
  ch_triggers V_eq_dec Ty_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
    (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
    (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
    G_eq_dec S_eq_dec Obj_eq_dec None rfuel
    (Build_constraints C (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0)) J
    = inl ts /\
  ch_round V_eq_dec Ty_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
    (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
    (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
    Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec inj_g inj_s o d_co d_po
    fuel (Build_constraints C (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0))
    J ts = inl (J', u) /\
  ch_compose Gen_eq_dec Sk_eq_dec G_eq_dec S_eq_dec t u = inl t'.

(* ------------------------------------------------------------------ *)
(* Mid pieces.                                                          *)
(* ------------------------------------------------------------------ *)

(* sbc3_rename_lit (mid, generic; used by sbc3_igens, sbc3_isks,
   sbc3_ieqs, sbc3_qgens, sbc3_qsks).  Renaming generators and labelled
   nulls into a presentation Q2 on the same schema that holds the
   renamed generators, nulls and equations of Q1 (and names one entity
   per generator, one type per null) keeps sorts and literal
   provability.  To prove: induction on sort_of (kb_sort; the symbols
   of Q2's collage hold the renamed ones of Q1's) and on provable
   (each axiom of Q1's collage is renamed into one of Q2's: a schema
   axiom has no generators, an instance one is renamed by hypothesis;
   with_lits adds the same literals). *)
Definition sbc3_rename_lit : Prop :=
  forall (V Ty En Sym Fk Att G1 S1 G2 S2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att)
         (G1_eq_dec : EqDec G1) (S1_eq_dec : EqDec S1)
         (G2_eq_dec : EqDec G2) (S2_eq_dec : EqDec S2)
         (Obj_eq_dec : EqDec Obj) (En_eq_dec : EqDec En)
         (fg : G1 -> G2) (fs : S1 -> S2)
         (Q1 : inst_pres V Ty En Sym Fk Att G1 S1 Obj)
         (Q2 : inst_pres V Ty En Sym Fk Att G2 S2 Obj),
    inst_sch Q2 = inst_sch Q1 ->
    (forall g e, In (g, e) (inst_gens Q1) -> In (fg g, e) (inst_gens Q2)) ->
    (forall s ty, In (s, ty) (inst_sks Q1) -> In (fs s, ty) (inst_sks Q2)) ->
    (forall q, In q (inst_eqs Q1) ->
       In (Build_inst_eq (ch_rename fg fs (ieq_lhs q)) (ch_rename fg fs (ieq_rhs q)))
          (inst_eqs Q2)) ->
    (forall g e e', In (g, e) (inst_gens Q2) -> In (g, e') (inst_gens Q2) -> e = e') ->
    (forall s ty ty', In (s, ty) (inst_sks Q2) -> In (s, ty') (inst_sks Q2) ->
       ty = ty') ->
    (forall w srt,
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G1_eq_dec S1_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory (inst_collage Q1)) [] w = Some srt ->
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G2_eq_dec S2_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory (inst_collage Q2)) []
         (ch_rename fg fs w) = Some srt) /\
    (forall w w',
       sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G1_eq_dec S1_eq_dec Obj_eq_dec En_eq_dec Q1 w w' ->
       sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G2_eq_dec S2_eq_dec Obj_eq_dec En_eq_dec Q2
         (ch_rename fg fs w) (ch_rename fg fs w')).

(* sbc3_parts_shape (mid; used by sbc3_check, sbc3_qgens, sbc3_qsks,
   sbc3_qeqs).  The parts of the round, for the Sigma rules: every
   trigger is of the rule of some S-entity s, with one forall variable
   x: inl s and no exists variables, so its part k has front
   C[x: inl s] with no equations, back C[x: inl s] with the rule's
   conclusions frozen (x |-> generator x), xxx = [(k x, k x)],
   aaa = [(k x, the trigger row's representative r, renamed)], and no
   labelled nulls.  Positions are 0, 1,... in order.  To prove: unfold
   ch_triggers / ch_ed_triggers / ch_get_q on sbc_rules; q_make_query's
   redundancy removal finds no WHERE equation with a bare variable side
   (the conclusions have none), so the blocks are the ones of
   ch_ed_query; ch_gen_parts on the single generator x. *)
Definition sbc3_parts_shape : Prop :=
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
    exists ps,
      ch_all_parts V_eq_dec inj_g inj_s (chi_tables J) 0
        (dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
                     G_eq_dec S_eq_dec Obj_eq_dec) ts) = inl ps /\
      map chp_pos ps = seq 0 (length ps) /\
      forall p, In p ps ->
        exists (s : En1) r e0,
          In s (sch_ens (map_src M)) /\
          In e0 (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) /\ sbc_ed_en e0 = Some s /\
          Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J) (inl s) r /\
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

(* sbc3_compose_img (mid; used by sbc3_igens, sbc3_isks, sbc3_ieqs,
   sbc3_qgens, sbc3_qsks; the assembly uses its first and last two
   clauses).  t' = t; u keeps t's source, and each image of t' is the
   image of t renamed into the C node (u sends g to (C, inj_g g)).
   To prove: unfold ch_compose; induction on tc_gens / tc_sks;
   tf_apply u w = inl w' gives w' = sbc3_up w (u's images are
   t_gen (chn_C, inj_g g) for every g of J; a generator of w outside
   J's would make tf_apply fail). *)
Definition sbc3_compose_img : Prop :=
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
    tf_src t' = tf_src t /\
      (forall g, In g (map fst (inst_gens (tf_src t))) ->
         tf_gen_img Gen_eq_dec t' g = option_map (sbc3_up inj_g inj_s) (tf_gen_img Gen_eq_dec t g)) /\
      (forall s, In s (map fst (inst_sks (tf_src t))) ->
         tf_sk_img Sk_eq_dec t' s = option_map (sbc3_up inj_g inj_s) (tf_sk_img Sk_eq_dec t s)) /\
      (forall g w, tf_gen_img Gen_eq_dec t' g = Some w ->
         In g (map fst (inst_gens (tf_src t)))) /\
      (forall s w, tf_sk_img Sk_eq_dec t' s = Some w ->
         In s (map fst (inst_sks (tf_src t)))).

(* sbc3_c_node (mid; used by sbc3_igens, sbc3_isks, sbc3_ieqs,
   sbc3_qgens, sbc3_qsks, sbc3_qeqs).  The pushout's presentation holds
   J renamed into the C node, and names one entity per generator and
   one type per labelled null.  To prove: srs_round_out, then
   Proofs.rel_colimit.colim_pres_gens_iff / sks_iff / eqs_iff for node
   chn_C (I' = ch_rename_pres inj_g inj_s (chi_pres J)); uniqueness
   from the tags (node, name), injectivity of chg_new k / inj_g, and
   J's own uniqueness (inst_check of chi_pres J, in sbc2_saturated). *)
Definition sbc3_c_node : Prop :=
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
    (forall g e, In (g, e) (inst_gens (chi_pres J)) ->
         In ((chn_C, inj_g g), e) (inst_gens (chi_pres J'))) /\
      (forall s ty, In (s, ty) (inst_sks (chi_pres J)) ->
         In ((chn_C, inj_s s), ty) (inst_sks (chi_pres J'))) /\
      (forall q, In q (inst_eqs (chi_pres J)) ->
         In (Build_inst_eq ((sbc3_up inj_g inj_s) (ieq_lhs q)) ((sbc3_up inj_g inj_s) (ieq_rhs q))) (inst_eqs (chi_pres J'))) /\
      (forall g e e', In (g, e) (inst_gens (chi_pres J')) -> In (g, e') (inst_gens (chi_pres J')) -> e = e') /\
      (forall s ty ty', In (s, ty) (inst_sks (chi_pres J')) -> In (s, ty') (inst_sks (chi_pres J')) ->
         ty = ty').

(* ------------------------------------------------------------------ *)
(* Top pieces.                                                          *)
(* ------------------------------------------------------------------ *)

(* sbc3_check (top).  The pushout's presentation passes inst_check.
   Idea: its schema is C (checked); generators are (C, inj_g g) of J's
   (checked) and (A|B, k x) of entity inl s in C; no new nulls; the
   equations are J's renamed (well sorted), the backs' frozen rule
   conclusions at (B, k x) (well sorted: the rule is), and the edge
   equations (A, k x) = (B, k x), (A, k x) = (C, up r) with r of
   entity inl s. *)
Definition sbc3_check : Prop :=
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
    Spec.base_instance_check.inst_check java_tys obj_test V_eq_dec Ty_eq_dec
      (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec) (chi_pres J')
      = Spec.base_instance_check.inst_ok.

(* sbc3_declared (top).  The rules' literal equations o = o of J (sbc2_declared,
   in sbc2_stage_pre) are C-node equations of the pushout (ch_rename
   and tag_term leave t_obj o ty alone). *)
Definition sbc3_declared : Prop :=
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
    sbc2_declared En1_eq_dec x M eds0 J'.

(* sbc3_igens (top; shape clause 2).  I's generators through t': the old
   image w becomes up w (sbc3_compose_img), still of entity inl e
   (sbc3_rename_lit with sbc3_c_node), and it reads back through
   sbc3_igb' to what w read back to (sbc3_igb' (chn_C, inj_g g) =
   igb g by injectivity of inj_g). *)
Definition sbc3_igens : Prop :=
  sbc3_parts_shape ->
  sbc3_compose_img ->
  sbc3_c_node ->
  sbc3_rename_lit ->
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
    forall g e, In (g, e) (inst_gens I) ->
      exists w, tf_gen_img Gen_eq_dec t' g = Some w /\
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J') (inl e) w /\
        exists p, sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M (sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb isb inj_g inj_s J (sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec inj_g inj_s J ts)) (sbc3_isb' Sk_eq_dec V_eq_dec inj_s J isb) w = Some p /\ sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out) p (t_gen g).

(* sbc3_isks (top; shape clause 3).  I's labelled nulls: the old null
   image s' becomes (chn_C, inj_s s'), declared in the pushout with the
   same type (sbc3_c_node), and sbc3_isb' reads it back to isb s'. *)
Definition sbc3_isks : Prop :=
  sbc3_parts_shape ->
  sbc3_compose_img ->
  sbc3_c_node ->
  sbc3_rename_lit ->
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
    forall s ty, In (s, ty) (inst_sks I) ->
      exists s', sbc_ch_sn Sk_eq_dec t' s = Some s' /\ In (s', ty) (inst_sks (chi_pres J')) /\
        exists p, (sbc3_isb' Sk_eq_dec V_eq_dec inj_s J isb) s' = Some p /\ sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out) p (t_sk s).

(* sbc3_ieqs (top; shape clause 4).  I's equations hold in the pushout
   read through t': theta_src t' = up o theta_src t (sbc3_compose_img),
   then sbc3_rename_lit carries the old LQ into the pushout. *)
Definition sbc3_ieqs : Prop :=
  sbc3_parts_shape ->
  sbc3_compose_img ->
  sbc3_c_node ->
  sbc3_rename_lit ->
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
    forall q, In q (inst_eqs I) ->
      exists l r, sbc2_theta_src (En2 := En2) Gen_eq_dec Sk_eq_dec t' (ieq_lhs q) = Some l /\
        sbc2_theta_src (En2 := En2) Gen_eq_dec Sk_eq_dec t' (ieq_rhs q) = Some r /\ sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
        (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J') l r.

(* sbc3_qgens (top; shape clause 5; the core).  Each generator of the
   pushout reads back through sbc3_igb' to a term of P of the right
   entity, and its link (or itself, on a T entity) equals theta' of it
   in the pushout.
   - (C, inj_g g): the old clause, transported (sbc3_rename_lit), with
     theta' = up o theta (sbc3_compose_img).
   - (A|B, k x) with part k of rule s, row representative r: igb' reads
     back r (the aaa entry), of entity en_back (inl s) in P by the old
     clause; the edge equations give (A, k x) = (B, k x) = (C, up r) in
     the pushout, so link (A|B, k x) = link (C, up r), and the old link
     clause at r (induction on r: a generator, or sbcf_src k' applied,
     using the rules at (C, up w): a met rule by J's decider being right
     plus transport, a trigger by the B-node back equations). *)
Definition sbc3_qgens : Prop :=
  sbc3_parts_shape ->
  sbc3_compose_img ->
  sbc3_c_node ->
  sbc3_rename_lit ->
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
    forall g' (ep : En1 + En2), In (g', ep) (inst_gens (chi_pres J')) ->
      exists p e2, (sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb isb inj_g inj_s J (sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec inj_g inj_s J ts)) g' = Some p /\ sbc2_en_back En1_eq_dec M ep = Some e2 /\
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out) e2 p /\
        exists p', sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t' p = Some p' /\
          sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
        (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J')
            (match ep with
             | inl e => t_fk (sbcf_link e) (t_gen g')
             | inr _ => t_gen g'
             end) p'.

(* sbc3_qsks (top; shape clause 6).  Every labelled null of the pushout
   is a C-node null (chn_C, inj_s s) of J (sbc3_parts_shape: the fronts
   and backs have none); isb' reads it back as the old isb s, and the
   old clause transports (theta' = up o theta). *)
Definition sbc3_qsks : Prop :=
  sbc3_parts_shape ->
  sbc3_compose_img ->
  sbc3_c_node ->
  sbc3_rename_lit ->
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
    forall s' ty, In (s', ty) (inst_sks (chi_pres J')) ->
      exists p, (sbc3_isb' Sk_eq_dec V_eq_dec inj_s J isb) s' = Some p /\
        Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
          Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
          (Spec.base_saturate_correct.col_theory (inst_collage (sgt_out_pres out))) [] p
          = Some (inl ty) /\
        exists p', sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t' p = Some p' /\ sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
        (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J') (t_sk s') p'.

(* sbc3_qeqs (top; shape clause 7).  Each equation of the pushout reads
   back to two terms equal in P:
   - a C-node equation up l = up r: back' (up w) = back w, old clause;
   - a B-node rule conclusion at (B, k x): back' of both sides are the
     two sides of M's translation of the conclusion at back r, which are
     the same term (back commutes with apply_path / term_subst1: the
     conclusion is the definition of the image), so lit_provable_refl;
   - an edge equation (A, k x) = (B, k x) or (A, k x) = (C, up r):
     both sides read back to back r. *)
Definition sbc3_qeqs : Prop :=
  sbc3_parts_shape ->
  sbc3_c_node ->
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
    forall q, In q (inst_eqs (chi_pres J')) ->
      exists l r, sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M (sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb isb inj_g inj_s J (sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec inj_g inj_s J ts)) (sbc3_isb' Sk_eq_dec V_eq_dec inj_s J isb) (ieq_lhs q) = Some l /\
        sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M (sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb isb inj_g inj_s J (sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec inj_g inj_s J ts)) (sbc3_isb' Sk_eq_dec V_eq_dec inj_s J isb) (ieq_rhs q) = Some r /\ sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out) l r.

