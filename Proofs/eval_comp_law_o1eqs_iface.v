(* Piece eval-comp-law: the open sub-step ecl_o12_o1_eqs of
   Proofs/eval_comp_law_o12_iface.v split into lemma-sized steps
   ecl_oe_<name>, and the assembly ecl_oe_assemble proved from them
   (with the proved o1eqs_sides of eval_comp_law_o12_s_o1_eqs_path.v).
   The steps are NOT proved here.

   Every step has the binders of ecl_o12_o1_eqs, copied verbatim, and
   the 16 hypotheses bundled as ecl_pth_ctx (eval_comp_law_path_iface.v);
   a step may take other steps as premises, written before its forall.
   Local names, by let:
     VIEW   the view of o1 (rows, foreign keys)
     CARRY  q_carry of Q1: a side of a target equation carried, from a
            FROM variable of the block of its sort, to a term of the
            source (eval_query_check.v)
     FTH be the theory of the frozen instance of the block be
     SORT, PROV   sort_of and provable (base_decide_sound.v) at Gen = Sk = V
     VAL r  a source term read on the o1 row r (ecl_oe_val)
     SEM r  a target term read in the view from the row r (ecl_o12_sem)

   The argument (route of the header of eval_comp_law_o12_s_o1_eqs.v):
   o1eqs_sides leaves, for an equation eq of entity sort b and a row r
   at sch_eq_en eq, two rows zl, zr at b reached along the two sides.
   For every FROM variable u of b's block br:
     (a) TEQ          eqc_ok Q1 gives the two carried images l, r' and
                      the block decider at sch_eq_en eq answers d_equal;
     (b) ASK_PROVABLE that answer is a proof in the frozen block;
     (c) FROZEN_SOUND a proof in the frozen block holds on r under VAL;
     (d) CELL_PATH    zl's (zr's) cell at u is VAL r l (VAL r r');
   so zl and zr agree at every FROM variable of br, and
     (e) ROWS_EQ      two rows of o1 at b agreeing there are equal.
   Shared layers: CARRY_TYPED (the carried images have the sort of u),
   WHERE_VAL and T_MODELS (the two kinds of axioms of the frozen theory
   hold under VAL; premises of FROZEN_SOUND), FK_CELL (one foreign key
   step of the view under VAL; premise of CELL_PATH). *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law
  Spec.base_schema_check.
From CqlCoq Require Spec.base_term_type Spec.base_transform
  Spec.base_decide_sound Spec.base_saturate_correct Spec.eval_query_check
  Spec.eval_query_comp.
From CqlCoq Require Import Proofs.eval_comp_law_iface
  Proofs.eval_comp_law_o12_iface Proofs.eval_comp_law_path_iface.
From CqlCoq Require Proofs.eval_comp_law_o12_s_o1_eqs_path.

Set Warnings "-register-all".

(* A source term (generators and labelled nulls named by FROM
   variables) read on an o1 row r over the saturated tables T: a
   generator g is r's cell at g when that cell is a row number, a foreign
   key follows T's table; anything else has no value. On entity terms it
   agrees with ev_trans2 T A r (the cell eval_fk writes). *)
Definition ecl_oe_val {V Ty Sym En Fk Att Gen Sk Obj En2 : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (r : eval_row V Ty En2 Sym Fk Att Gen Sk Obj)
    (t : term V Ty Sym Fk Att V V Obj) : option nat :=
  term_fold (fun _ => None) (fun _ _ => None) (fun _ _ => None)
    (fun k m => match m with Some n => sat_fk Fk_eq_dec T k n | None => None end)
    (fun _ _ => None)
    (fun g => match Spec.base_term_type.assoc_lookup V_eq_dec g (er_cells r) with
              | Some (inl n) => Some n
              | _ => None
              end)
    (fun _ => None) t.

(* A source schema term read in T from the row number n (its one
   variable names n). *)
Definition ecl_oe_tval {V Ty Sym En Fk Att Gen Sk Obj : Type}
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
    (t : sch_term V Ty Sym Fk Att Obj) : option nat :=
  term_fold (fun _ => Some n) (fun _ _ => None) (fun _ _ => None)
    (fun k m => match m with Some n' => sat_fk Fk_eq_dec T k n' | None => None end)
    (fun _ _ => None) (fun g : Empty_set => match g with end)
    (fun g : Empty_set => match g with end) t.

(* CARRY_TYPED (medium-hard, ~250 lines; shared layer). A side t of a
   target equation of entity sort b, carried from a FROM variable u: en1
   of b's block, is a term of sort en1 in the frozen block of the
   equation's entity. Route: q_path/q_compose/q_apply unfolded along t;
   q_fk_valid (eqc_ok_validated / eqc_accepted_built on conjunct 5 of
   ecl_query_ok Q1) types each transform image (q_tf_dst_type... =
   type_ok (s_en _)); tf_apply keeps the sort; then the term_type ->
   kb_sort bridge already used for ecl_s_where_q1. *)
Definition ecl_oe_carry_typed : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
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
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    let VIEW := ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 in
    let CARRY := @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
                   V_eq_dec En2_eq_dec Fk2_eq_dec Q1 in
    let FTH := fun be : q_block V Ty En1 Sym Fk1 Att1 Obj =>
                 Spec.base_saturate_correct.col_theory
                   (inst_collage (qb_frozen (q_src Q1) be)) in
    let SORT := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let PROV := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let VAL := @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T in
    let SEM := fun (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                   (t : sch_term V Ty Sym Fk2 Att2 Obj) =>
                 ecl_o12_sem VIEW (fun _ => Some r)
                   (fun g : Empty_set => match g with end) t in
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall eq t b br be u en1 l,
      In eq (sch_eqs (q_dst Q1)) ->
      sch_has_sort java_tys obj_test (q_dst Q1) eq t (Spec.base_term_type.s_en b) ->
      q_block_of En2_eq_dec Q1 b = Some br ->
      q_block_of En2_eq_dec Q1 (sch_eq_en eq) = Some be ->
      In (u, en1) (qb_gens_of (qb_from br)) ->
      CARRY t (@t_gen V Ty Sym Fk1 Att1 V V Obj u) b = inl l ->
      SORT (FTH be) [] l = Some (inr en1).

(* TEQ (medium, ~150 lines). (a): for an equation of entity sort b,
   eqc_ok Q1 gives b's block and, at each of its FROM variables, the
   two carried images, which the decider of the equation's block
   answers d_equal. Route: eqc_ok_validated_proof on conjunct 5 of
   ecl_query_ok Q1 gives q_teq_respected eq; its type branch is ruled
   out and its entity branch has rn = b, both by has_sort vs term_type
   (q_dst_type; sorts unique); q_block_proves unfolds to the rest. *)
Definition ecl_oe_teq : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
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
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    let VIEW := ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 in
    let CARRY := @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
                   V_eq_dec En2_eq_dec Fk2_eq_dec Q1 in
    let FTH := fun be : q_block V Ty En1 Sym Fk1 Att1 Obj =>
                 Spec.base_saturate_correct.col_theory
                   (inst_collage (qb_frozen (q_src Q1) be)) in
    let SORT := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let PROV := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let VAL := @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T in
    let SEM := fun (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                   (t : sch_term V Ty Sym Fk2 Att2 Obj) =>
                 ecl_o12_sem VIEW (fun _ => Some r)
                   (fun g : Empty_set => match g with end) t in
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall eq b,
      In eq (sch_eqs (q_dst Q1)) ->
      sch_has_sort java_tys obj_test (q_dst Q1) eq (sch_eq_lhs eq)
        (Spec.base_term_type.s_en b) ->
      exists br, q_block_of En2_eq_dec Q1 b = Some br /\
        forall u en1, In (u, en1) (qb_gens_of (qb_from br)) ->
          exists be l r',
            q_block_of En2_eq_dec Q1 (sch_eq_en eq) = Some be
            /\ CARRY (sch_eq_lhs eq) (@t_gen V Ty Sym Fk1 Att1 V V Obj u) b = inl l
            /\ CARRY (sch_eq_rhs eq) (@t_gen V Ty Sym Fk1 Att1 V V Obj u) b = inl r'
            /\ Spec.base_decide.ask
                 (d_of1 (sch_eq_en eq) qfuel (inst_collage (qb_frozen (q_src Q1) be)))
                 [] l r' = Spec.base_decide.d_equal.

(* ASK_PROVABLE (mechanical, ~60 lines). (b): a d_equal answer of the
   block decider on two terms of one entity sort is a proof in the
   frozen theory. Route: ask on a refused build is not d_equal, so the
   build is built_ok qf; conjunct 4 of ecl_query_ok Q1
   (sdn_decider_right (d_of1 en)) gives answers_right (FTH be) qf;
   question_ok holds (ctx_declared of [] is trivial, both sorts inr en1). *)
Definition ecl_oe_ask_provable : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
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
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    let VIEW := ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 in
    let CARRY := @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
                   V_eq_dec En2_eq_dec Fk2_eq_dec Q1 in
    let FTH := fun be : q_block V Ty En1 Sym Fk1 Att1 Obj =>
                 Spec.base_saturate_correct.col_theory
                   (inst_collage (qb_frozen (q_src Q1) be)) in
    let SORT := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let PROV := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let VAL := @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T in
    let SEM := fun (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                   (t : sch_term V Ty Sym Fk2 Att2 Obj) =>
                 ecl_o12_sem VIEW (fun _ => Some r)
                   (fun g : Empty_set => match g with end) t in
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall en be l r' en1,
      q_block_of En2_eq_dec Q1 en = Some be ->
      SORT (FTH be) [] l = Some (inr en1) ->
      SORT (FTH be) [] r' = Some (inr en1) ->
      Spec.base_decide.ask
        (d_of1 en qfuel (inst_collage (qb_frozen (q_src Q1) be))) [] l r'
        = Spec.base_decide.d_equal ->
      PROV (FTH be) [] l r'.

(* WHERE_VAL (medium-hard, ~250 lines; shared layer). The WHERE
   equations of a row's block hold on the row under VAL. Route:
   ecl_l_rows_o1 (proved: ecl_s_rows_o1_proof with ecl_s_block_proof,
   ecl_s_where_q1_proof) makes the two ev_trans1 images provable equal
   in I; sat_presents (saturate_correct, conjunct 3 of ecl_inst_ok)
   gives each a sat_nf equal to VAL of the WHERE side (induction: a
   generator's cell is the row of its image, a foreign key follows
   sat_fk); provably equal terms have one row (sat_presents). *)
Definition ecl_oe_where_val : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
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
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    let VIEW := ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 in
    let CARRY := @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
                   V_eq_dec En2_eq_dec Fk2_eq_dec Q1 in
    let FTH := fun be : q_block V Ty En1 Sym Fk1 Att1 Obj =>
                 Spec.base_saturate_correct.col_theory
                   (inst_collage (qb_frozen (q_src Q1) be)) in
    let SORT := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let PROV := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let VAL := @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T in
    let SEM := fun (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                   (t : sch_term V Ty Sym Fk2 Att2 Obj) =>
                 ecl_o12_sem VIEW (fun _ => Some r)
                   (fun g : Empty_set => match g with end) t in
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall e be r weq,
      q_block_of En2_eq_dec Q1 e = Some be ->
      In r (vw_rows VIEW e) ->
      In weq (qb_where be) ->
      VAL r (ieq_lhs weq) = VAL r (ieq_rhs weq).

(* T_MODELS (medium, ~200 lines; shared layer). T satisfies the path
   equations of the source schema q_src Q1: from any row number n of
   the equation's entity, both sides reach one row. Route: n's
   representative p (sat_presents) is an en-term of I; the equation
   instantiated at p (pv_ax + pv_subst in col_theory (inst_collage I),
   inst_sch I = q_src Q1) makes the two sides provably equal; their
   sat_nf are ecl_oe_tval n of the sides (fk tables follow the
   representatives); provably equal en-terms have one row. *)
Definition ecl_oe_t_models : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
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
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    let VIEW := ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 in
    let CARRY := @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
                   V_eq_dec En2_eq_dec Fk2_eq_dec Q1 in
    let FTH := fun be : q_block V Ty En1 Sym Fk1 Att1 Obj =>
                 Spec.base_saturate_correct.col_theory
                   (inst_collage (qb_frozen (q_src Q1) be)) in
    let SORT := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let PROV := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let VAL := @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T in
    let SEM := fun (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                   (t : sch_term V Ty Sym Fk2 Att2 Obj) =>
                 ecl_o12_sem VIEW (fun _ => Some r)
                   (fun g : Empty_set => match g with end) t in
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall seq n,
      In seq (sch_eqs (q_src Q1)) ->
      In n (sat_en En1_eq_dec T (sch_eq_en seq)) ->
      ecl_oe_tval Fk1_eq_dec T n (sch_eq_lhs seq)
      = ecl_oe_tval Fk1_eq_dec T n (sch_eq_rhs seq).

(* FROZEN_SOUND (hard, ~280 lines). (c): a proof in the frozen theory
   of a row's block, of two terms of an entity sort, holds on the row
   under VAL, with a value. Route: ecl_o12c_sound
   (eval_comp_law_s_o12_closed_sound.v) with carrier option nat,
   W (inr en) m:= exists n, m = Some n /\ In n (sat_en T en),
   W (inl _):= True (empty typeside, sch_atts = []), generators by
   VAL r (cells are rows of their entity: ecl_l_rows_o1 fits), foreign
   keys by sat_fk (T's tables map sat_en a into sat_en b); the axioms
   of col_theory (inst_collage (qb_frozen...)) are the schema
   equations of q_src Q1 (T_MODELS, read through the variable) and the
   WHERE equations of be (WHERE_VAL); qb_sks_of = [] (conjunct 6). *)
Definition ecl_oe_frozen_sound : Prop :=
  ecl_oe_where_val -> ecl_oe_t_models ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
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
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    let VIEW := ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 in
    let CARRY := @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
                   V_eq_dec En2_eq_dec Fk2_eq_dec Q1 in
    let FTH := fun be : q_block V Ty En1 Sym Fk1 Att1 Obj =>
                 Spec.base_saturate_correct.col_theory
                   (inst_collage (qb_frozen (q_src Q1) be)) in
    let SORT := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let PROV := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let VAL := @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T in
    let SEM := fun (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                   (t : sch_term V Ty Sym Fk2 Att2 Obj) =>
                 ecl_o12_sem VIEW (fun _ => Some r)
                   (fun g : Empty_set => match g with end) t in
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall e be r l r' en1,
      q_block_of En2_eq_dec Q1 e = Some be ->
      In r (vw_rows VIEW e) ->
      SORT (FTH be) [] l = Some (inr en1) ->
      PROV (FTH be) [] l r' ->
      exists n, VAL r l = Some n /\ VAL r r' = Some n.

(* FK_CELL (medium, ~150 lines; shared layer). One foreign key step of
   the view: for k: a -> b' of the target schema and a row r0 at a with
   k-image z0, z0's cell at a FROM variable v of b''s block is VAL r0 of
   v carried along k. Route: vw_fk VIEW r0 k = Some z0 gives
   eval_fk Q1 T A k r0 = ev_ok z0 (ecl_o12_o1_fks_proof, whose last
   conjunct pins z0); eval_fk writes the cells ev_trans2 T A r0 img over
   map fst (qb_from b'') in rev order (NoDup, conjunct 7); the carry of
   a one-step path is q_fk_transform's image at v; ev_trans2 on an entity
   term of the frozen block agrees with VAL (evf_trans2_sound pattern). *)
Definition ecl_oe_fk_cell : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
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
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    let VIEW := ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 in
    let CARRY := @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
                   V_eq_dec En2_eq_dec Fk2_eq_dec Q1 in
    let FTH := fun be : q_block V Ty En1 Sym Fk1 Att1 Obj =>
                 Spec.base_saturate_correct.col_theory
                   (inst_collage (qb_frozen (q_src Q1) be)) in
    let SORT := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let PROV := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let VAL := @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T in
    let SEM := fun (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                   (t : sch_term V Ty Sym Fk2 Att2 Obj) =>
                 ecl_o12_sem VIEW (fun _ => Some r)
                   (fun g : Empty_set => match g with end) t in
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall k a b' x r0 z0 bb v en' img,
      key_lookup Fk2_eq_dec k (sch_fks (q_dst Q1)) = Some (a, b') ->
      In a (sch_ens (q_dst Q1)) ->
      In r0 (vw_rows VIEW a) ->
      vw_fk VIEW r0 k = Some z0 ->
      q_block_of En2_eq_dec Q1 b' = Some bb ->
      In (v, en') (qb_gens_of (qb_from bb)) ->
      CARRY (@t_fk V Ty Sym Fk2 Att2 Empty_set Empty_set Obj k
               (@t_var V Ty Sym Fk2 Att2 Empty_set Empty_set Obj x))
            (@t_gen V Ty Sym Fk1 Att1 V V Obj v) b' = inl img ->
      exists n, VAL r0 img = Some n
        /\ Spec.base_term_type.assoc_lookup V_eq_dec v (er_cells z0) = Some (inl n).

(* CELL_PATH (hard, ~250 lines). (d): along a side t of entity sort b
   read from r to z, z's cell at a FROM variable u of b's block is VAL r
   of u carried along t. Route: induction on t (has_sort: a variable or
   t_fk k t'). Variable: CARRY is t_gen u itself, z = r, and r's cell at
   u is a row number (ecl_l_rows_o1 fits). t_fk k t': the carry of
   k:: path is the carry along t' applied to the one-step image img
   (q_compose / q_apply unfolded); FK_CELL gives z's cell as VAL z' img;
   VAL r of tf_apply sigma img equals VAL of img with each generator g
   read as VAL r (sigma g) (term_fold over tf_apply), and the IH at each
   g gives z''s cell at g. *)
Definition ecl_oe_cell_path : Prop :=
  ecl_oe_fk_cell ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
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
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    let VIEW := ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 in
    let CARRY := @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
                   V_eq_dec En2_eq_dec Fk2_eq_dec Q1 in
    let FTH := fun be : q_block V Ty En1 Sym Fk1 Att1 Obj =>
                 Spec.base_saturate_correct.col_theory
                   (inst_collage (qb_frozen (q_src Q1) be)) in
    let SORT := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let PROV := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let VAL := @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T in
    let SEM := fun (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                   (t : sch_term V Ty Sym Fk2 Att2 Obj) =>
                 ecl_o12_sem VIEW (fun _ => Some r)
                   (fun g : Empty_set => match g with end) t in
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall eq t b br r z u en1 w,
      In eq (sch_eqs (q_dst Q1)) ->
      sch_has_sort java_tys obj_test (q_dst Q1) eq t (Spec.base_term_type.s_en b) ->
      In r (vw_rows VIEW (sch_eq_en eq)) ->
      SEM r t = Some z ->
      q_block_of En2_eq_dec Q1 b = Some br ->
      In (u, en1) (qb_gens_of (qb_from br)) ->
      CARRY t (@t_gen V Ty Sym Fk1 Att1 V V Obj u) b = inl w ->
      exists n, VAL r w = Some n
        /\ Spec.base_term_type.assoc_lookup V_eq_dec u (er_cells z) = Some (inl n).

(* ROWS_EQ (mechanical, ~150 lines). (e): two rows of o1 at b that agree
   at every FROM variable of b's block are equal. Route: ecl_l_rows_o1
   (proved) gives each row as mk_eval_row b (rev cells) over
   map fst (qb_from br) (the shape ecl_pth_row_canon states);
   qb_sks_of (qb_from br) = [] (conjunct 6 of ecl_query_ok Q1) makes
   every FROM variable a generator; b is an entity of q_dst Q1 because
   o1 has rows there (o1fks_ens_en pattern). *)
Definition ecl_oe_rows_eq : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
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
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    let VIEW := ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 in
    let CARRY := @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
                   V_eq_dec En2_eq_dec Fk2_eq_dec Q1 in
    let FTH := fun be : q_block V Ty En1 Sym Fk1 Att1 Obj =>
                 Spec.base_saturate_correct.col_theory
                   (inst_collage (qb_frozen (q_src Q1) be)) in
    let SORT := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let PROV := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec in
    let VAL := @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T in
    let SEM := fun (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                   (t : sch_term V Ty Sym Fk2 Att2 Obj) =>
                 ecl_o12_sem VIEW (fun _ => Some r)
                   (fun g : Empty_set => match g with end) t in
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall b br z1 z2,
      q_block_of En2_eq_dec Q1 b = Some br ->
      In z1 (vw_rows VIEW b) ->
      In z2 (vw_rows VIEW b) ->
      (forall u en1, In (u, en1) (qb_gens_of (qb_from br)) ->
         Spec.base_term_type.assoc_lookup V_eq_dec u (er_cells z1)
         = Spec.base_term_type.assoc_lookup V_eq_dec u (er_cells z2)) ->
      z1 = z2.

(* ------------------------------------------------------------------ *)
(* The assembly.                                                        *)
(* ------------------------------------------------------------------ *)

Theorem ecl_oe_assemble :
  ecl_oe_carry_typed -> ecl_oe_teq -> ecl_oe_ask_provable ->
  ecl_oe_where_val -> ecl_oe_t_models -> ecl_oe_frozen_sound ->
  ecl_oe_fk_cell -> ecl_oe_cell_path -> ecl_oe_rows_eq ->
  ecl_o12_o1_eqs.
Proof.
  intros Hct Hteq Hask Hwv Htm Hfs Hfc Hcp Hre Hfks.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y
    ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2
    d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 RD YD
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 eq Heq r Hr.
  assert (Hctx : ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12).
  { exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7
      (conj H8 (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14
      (conj H15 H16))))))))))))))). }
  pose proof (Hfks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as Hfk.
  pose proof (proj1 (proj2 (proj2 H3))) as Hwf.
  destruct (Proofs.eval_comp_law_o12_s_o1_eqs_path.o1eqs_sides Fk2_eq_dec
              java_tys obj_test (q_dst Q1)
              (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                 En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)
              eq r Hwf Heq) as [[El Er]|(b & zl & zr & El & Er & Hzl & Hzr & Hsl & Hsr)].
  { intros k a b r0 Hk Ha Hr0.
    destruct (Hfk k a b r0 Hk Ha Hr0) as (z & Ez & Hz & _).
    exists z. split; assumption. }
  { exact Hr. }
  - rewrite El, Er. reflexivity.
  - pose proof (Hteq V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 Hctx eq b Heq Hsl) as Ht.
    destruct Ht as (br & Hbr & Hgen).
    assert (E : zl = zr).
    { apply (Hre V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 Hctx b br zl zr Hbr Hzl Hzr).
      intros u en1 Hu.
      destruct (Hgen u en1 Hu) as (be & l & r' & Hbe & Cl & Cr & Ask).
      pose proof (Hct V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 Hctx eq _ b br be u en1 l Heq Hsl Hbr Hbe Hu Cl)
        as Sl.
      pose proof (Hct V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 Hctx eq _ b br be u en1 r' Heq Hsr Hbr Hbe Hu Cr)
        as Sr.
      pose proof (Hask V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 Hctx _ be l r' en1 Hbe Sl Sr Ask) as Pv.
      destruct (Hfs Hwv Htm V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 Hctx _ be r l r' en1 Hbe Hr Sl Pv)
        as (n & Vl & Vr).
      destruct (Hcp Hfc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 Hctx eq _ b br r zl u en1 l
                  Heq Hsl Hr El Hbr Hu Cl) as (n1 & V1 & C1).
      destruct (Hcp Hfc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 Hctx eq _ b br r zr u en1 r'
                  Heq Hsr Hr Er Hbr Hu Cr) as (n2 & V2 & C2).
      rewrite C1, C2. cbv beta zeta in *. congruence. }
    rewrite El, Er, E. reflexivity.
Qed.

Print Assumptions ecl_oe_assemble.
