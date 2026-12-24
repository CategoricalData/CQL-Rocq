(* Interface for eval_comp_law: eval_comp_iso split into steps.

   Status. Nothing here proves a step. The file gives the steps as
   Props (Definition ecl_s_<name>: Prop) and proves, with Qed, that
   they give the statement:
     ecl_assemble_eval: (all eval steps) -> eval_comp_iso.
   coeval_comp_iso is not split here; it is split and proved in
   Proofs/eval_comp_law_coeval_iface.v.

   The row bijection (shared definition ecl_f). A row r of o at e is a
   tuple over the composite FROM names nm i, each naming a pair (v, u):
   v a FROM variable v:e' of the Q2 block of e, u a FROM variable of the
   Q1 block of e'. ecl_sub_row reads off, for one v:e', the tuple of the
   Q1 block of e' (cell of u:= cell of r at the fresh name of (v, u)).
   ecl_f e r is the row of the Q2 block of e whose cell at v is the
   number (ecl_row_id in o1) of the sub-row of v.

   Steps, in the order the assembly uses them (each concrete step is
   "forall <the binders of eval_comp_iso>, <its hypotheses> -> claim",
   copied character for character; some take earlier steps as
   premises, written before the forall, so all can be proved in
   parallel):

   Generic layer
     ecl_s_block       rows of ev_block = full tuples whose WHERE holds
                       (any relation P the question decides rightly)
   Typing layer
     ecl_s_where_q1    WHERE sides of Q1 read to well-sorted questions
     ecl_s_where_q     the same for the composite Q (from query_comp)
     ecl_s_where_q2    WHERE sides of Q2 read to terms over T2
   Rows layer (from ecl_s_block + the typing step; decider = provability
   via answers_right)
     ecl_s_rows_o, ecl_s_rows_o1, ecl_s_rows_o12
   Read-back, composite shape, renaming
     ecl_s_read        T2's rows = numbers of o1's rows; numbering 1-1
     ecl_s_decl        block of Q = (qc_from_of ps, w1 ++ w1 ++ w2)
     ecl_s_split       composite tuple <-> family of Q1 sub-tuples
     ecl_s_w1          w1 holds <-> each sub-row satisfies its Q1 WHERE
     ecl_s_w2          w2 provable <-> Q2 WHERE "equal" on ecl_f (hard)
   Top
     ecl_s_maps, ecl_s_inj, ecl_s_onto     conjuncts 1-3 of ecl_iso_rows
     ecl_s_fk_commute, ecl_s_o12_closed, ecl_s_reflect
                       give conjunct 4 in the assembly
   The attribute part of the conclusion is vacuous (U has no
   attributes): ecl_atts_vacuous, proved here. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_term_type Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_instance_check
  Spec.eval_query_check Spec.eval_query_comp Spec.sd_natural.
From CqlCoq Require Proofs.eval_comp_law_loop.
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Shared definitions.                                                 *)
(* ------------------------------------------------------------------ *)

(* The row of I held at w by a list of cells (0 if none). *)
Definition ecl_cell_at {V C : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (cells : list (V * (nat + C))) (w : V) : nat :=
  match Spec.base_term_type.assoc_lookup V_eq_dec w cells with
  | Some (inl x) => x
  | _ => 0
  end.

(* The sub-row of the composite row r for the Q2 FROM variable v:e':
   the tuple of the Q1 block of e', u's cell being r's cell at the
   fresh name of (v, u). Cells newest first, as ev_loop builds them. *)
Definition ecl_sub_row {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Gen Sk Obj : Type}
    (V_eq_dec  : forall x y : V,   {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (iso : list ((V * V) * V)) (v : V) (e' : En2)
    (r : eval_row V Ty En3 Sym Fk1 Att1 Gen Sk Obj)
    : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj :=
  match q_block_of En2_eq_dec Q1 e' with
  | Some b1 =>
      mk_eval_row e' (rev (map (fun u : V =>
        (u, (inl (ecl_cell_at V_eq_dec (er_cells r)
                    (match Spec.eval_query_comp.qc_iso_fwd V V_eq_dec iso v u with
                     | Some w => w
                     | None => u
                     end))
             : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)))
        (map fst (qb_from b1))))
  | None => mk_eval_row e' []
  end.

(* The row bijection: o's row r at e to the row of o12 whose cell at
   each FROM variable v:e' of the Q2 block of e is the number in o1 of
   the sub-row of v. *)
Definition ecl_f (Cls : Type)
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (e : En3) (r : eval_row V Ty En3 Sym Fk1 Att1 Gen Sk Obj)
    : eval_row V Ty En3 Sym Fk2 Att2 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
        (talg_gen Sk Att1) Obj :=
  match q_block_of En3_eq_dec Q2 e,
        Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
          En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
          En2_eq_dec En3_eq_dec Q1 Q2 e with
  | Some b2, inl ps =>
      let iso := Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps in
      mk_eval_row e (rev (map (fun p : V * (En2 + Ty) =>
        (fst p,
         (inl (match snd p with
               | inl e' =>
                   match ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                           Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                           o1 (ecl_sub_row V_eq_dec En2_eq_dec Q1 iso (fst p) e' r)
                   with
                   | Some j => j
                   | None => 0
                   end
               | inr _ => 0
               end)
          : eval_cell V Ty Sym Fk2 Att2 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
              (talg_gen Sk Att1) Obj)))
        (qb_from b2)))
  | _, _ => mk_eval_row e []
  end.

(* r is a full tuple of the FROM list `from` at e: one row of I of the
   right entity for each FROM variable, in the cell order of ev_loop. *)
Definition ecl_fits {V Ty Sym En1 Fk1 Att1 En2 Gen Sk Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (from : list (V * (En1 + Ty))) (e : En2)
    (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) : Prop :=
  exists xs : list nat,
    Forall2 (fun (p : V * (En1 + Ty)) (x : nat) =>
               exists en, snd p = inl en /\ In x (sat_en En1_eq_dec T en))
            from xs
    /\ r = mk_eval_row e (rev (combine (map fst from)
             (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj))
                  xs))).

(* Every equation of eqs reads (ev_trans1, all FROM variables done) to
   two terms on r, and they are related by P. *)
Definition ecl_eqs_hold (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (P : term V Ty Sym Fk1 Att1 Gen Sk Obj -> term V Ty Sym Fk1 Att1 Gen Sk Obj
         -> Prop)
    (from : list (V * (En1 + Ty))) (eqs : list (q_eq V Ty Sym Fk1 Att1 Obj))
    (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) : Prop :=
  forall eq, In eq eqs ->
    exists l r',
      ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r
        (rev (map fst from)) (ieq_lhs eq) = ev_ok (Some l)
      /\ ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r
        (rev (map fst from)) (ieq_rhs eq) = ev_ok (Some r')
      /\ P l r'.

(* The rows `rows e` of every entity e of ens are the full tuples of the
   block of e in Q whose WHERE holds under P (no check for an empty
   FROM, as in ev_block). *)
Definition ecl_rows_char (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (P : term V Ty Sym Fk1 Att1 Gen Sk Obj -> term V Ty Sym Fk1 Att1 Gen Sk Obj
         -> Prop)
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) (ens : list En2)
    (rows : En2 -> list (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)) : Prop :=
  forall e, In e ens ->
    exists b, q_block_of En2_eq_dec Q e = Some b /\
      forall r, In r (rows e) <->
        ecl_fits En1_eq_dec T (qb_from b) e r
        /\ (qb_from b = []
            \/ ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                 V_eq_dec T P (qb_from b) (qb_where b) r).

(* ------------------------------------------------------------------ *)
(* Generic step.                                                       *)
(* ------------------------------------------------------------------ *)

(* BLOCK LAYER (generic; about 250 lines on top of loop_char in
   Proofs/eval_comp_law_loop.v). A finished ev_block keeps exactly the
   full tuples whose WHERE holds under P, when the question decides P
   rightly on full tuples: "equal" only under P, never "not equal" under
   P. Questions on partial rows are questions of full tuples (or skipped:
   an unbound side accepts), and the run finished, so none was
   undecided. *)
Definition ecl_s_block : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (e : En2) (b : q_block V Ty En1 Sym Fk1 Att1 Obj)
    (vs : list V) (rs : list (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj))
    (P : term V Ty Sym Fk1 Att1 Gen Sk Obj -> term V Ty Sym Fk1 Att1 Gen Sk Obj
         -> Prop),
    ev_block V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
      T q e b = ev_ok (vs, rs) ->
    NoDup (map fst (qb_from b)) ->
    (qb_from b <> [] ->
     forall r, ecl_fits En1_eq_dec T (qb_from b) e r ->
       ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T
         (fun l r' => (q [] l r' = d_equal -> P l r')
                      /\ (P l r' -> q [] l r' <> d_not_equal))
         (qb_from b) (qb_where b) r) ->
    forall r, In r rs <->
      ecl_fits En1_eq_dec T (qb_from b) e r
      /\ (qb_from b = []
          \/ ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
               V_eq_dec T P (qb_from b) (qb_where b) r).

(* ------------------------------------------------------------------ *)
(* Concrete steps (hypotheses of eval_comp_iso copied by script).      *)
(* ------------------------------------------------------------------ *)

(* TYPING LAYER, Q1. On a full tuple of a block of Q1, both sides of every
   WHERE equation read (ev_trans1) to terms over S, and the pair is a
   well-sorted question of I's theory. *)
Definition ecl_s_where_q1 : Prop :=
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall e' b1, q_block_of En2_eq_dec Q1 e' = Some b1 -> qb_from b1 <> [] ->
    forall r, ecl_fits En1_eq_dec T (qb_from b1) e' r ->
    (ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T) (Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_saturate_correct.col_theory (inst_collage I)) []) (qb_from b1) (qb_where b1) r.

(* TYPING LAYER, composite. The same for the blocks of Q. Q has no
   ecl_query_ok of its own: typing comes from query_comp (w1 is renamed
   Q1 WHERE, w2 is made by qc_trans / transT). *)
Definition ecl_s_where_q : Prop :=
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall e b, q_block_of En3_eq_dec Q e = Some b -> qb_from b <> [] ->
    forall r, ecl_fits En1_eq_dec T (qb_from b) e r ->
    (ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec T) (Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_saturate_correct.col_theory (inst_collage I)) []) (qb_from b) (qb_where b) r.

(* TYPING LAYER, Q2 over the read-back T2. Both sides of every WHERE
   equation of a Q2 block read to terms on a full tuple of T2 rows. *)
Definition ecl_s_where_q2 : Prop :=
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall e b2, q_block_of En3_eq_dec Q2 e = Some b2 -> qb_from b2 <> [] ->
    forall s, ecl_fits En2_eq_dec T2 (qb_from b2) e s ->
    (ecl_eqs_hold V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj V_eq_dec T2) (fun _ _ => True) (qb_from b2) (qb_where b2) s.

(* ROWS LAYER, o. The rows of o at an entity of U are the full tuples of
   its block of Q whose WHERE equations are provable in I's theory. *)
Definition ecl_l_rows_o : Prop :=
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    ecl_rows_char V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec
      En1_eq_dec En3_eq_dec T (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_saturate_correct.col_theory (inst_collage I)) []) Q (sch_ens (q_dst Q2)) (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o)).

(* ROWS LAYER, o1. The same for Q1 and o1. *)
Definition ecl_l_rows_o1 : Prop :=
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    ecl_rows_char V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
      En1_eq_dec En2_eq_dec T (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_saturate_correct.col_theory (inst_collage I)) []) Q1 (sch_ens (q_dst Q1)) (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)).

(* ROWS LAYER, o12. The rows of o12 at an entity of U are the full tuples
   of T2 rows of its Q2 block whose WHERE equations o1's question
   (eval_question) answers "equal". *)
Definition ecl_l_rows_o12 : Prop :=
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    ecl_rows_char V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj V_eq_dec
      En2_eq_dec En3_eq_dec T2 (fun l r' => (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q) [] l r' = d_equal) Q2 (sch_ens (q_dst Q2)) (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec RD YD Obj_eq_dec o12)).

(* The rows steps proper: each rows layer from the block step and its
   typing step (mechanical, about 80 lines each). *)
Definition ecl_s_rows_o : Prop := ecl_s_block -> ecl_s_where_q -> ecl_l_rows_o.
Definition ecl_s_rows_o1 : Prop := ecl_s_block -> ecl_s_where_q1 -> ecl_l_rows_o1.
Definition ecl_s_rows_o12 : Prop :=
  ecl_s_block -> ecl_s_where_q2 -> ecl_l_rows_o12.

(* READ-BACK LAYER. The rows of T2 at e' are the numbers of the rows of o1
   at e'; numbering is total and one to one on o1's rows. *)
Definition ecl_s_read : Prop :=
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    (forall e' j, In j (sat_en En2_eq_dec T2 e') <->
       exists r, In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e') /\ (ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) r = Some j)
    /\ (forall e' r, In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e') -> In r (ecl_rows o1))
    /\ (forall r, In r (ecl_rows o1) -> exists j, (ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) r = Some j)
    /\ (forall r s, In r (ecl_rows o1) -> In s (ecl_rows o1) ->
          (ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) r = (ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) s -> r = s).

(* COMPOSITE SHAPE (mechanical, from query_comp_blocks_proof and
   query_comp_src_dst). Each entity of U has a block of Q and of Q2; the
   block of Q has FROM qc_from_of ps and WHERE w1 ++ w1 ++ w2. *)
Definition ecl_s_decl : Prop :=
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall e, In e (sch_ens (q_dst Q2)) ->
    exists b b2 ps w1 w2,
      q_block_of En3_eq_dec Q e = Some b
      /\ q_block_of En3_eq_dec Q2 e = Some b2
      /\ (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec) Q1 Q2 e = inl ps
      /\ (Spec.eval_query_comp.qc_q1_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec) Q1 e ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) b2 = inl w1
      /\ (Spec.eval_query_comp.qc_q2_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec) Q1 Q2 e ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) b2 = inl w2
      /\ qb_from b = (Spec.eval_query_comp.qc_from_of V Ty En1 nm) ps
      /\ qb_where b = w1 ++ w1 ++ w2.

(* TUPLE SPLIT (renaming of composite FROM names). A full tuple of the
   composite block is the same thing as one full tuple of Q1(e') for each
   v:e' of the Q2 block: the sub-rows of a tuple fit, the sub-rows
   determine the tuple, and any family of fitting sub-rows comes from a
   tuple. *)
Definition ecl_s_split : Prop :=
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall e b b2 ps,
      q_block_of En3_eq_dec Q e = Some b ->
      q_block_of En3_eq_dec Q2 e = Some b2 ->
      (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec) Q1 Q2 e = inl ps ->
      qb_from b = (Spec.eval_query_comp.qc_from_of V Ty En1 nm) ps ->
    (forall r, ecl_fits En1_eq_dec T (qb_from b) e r ->
       forall v e', In (v, inl e') (qb_from b2) ->
       exists b1, q_block_of En2_eq_dec Q1 e' = Some b1
                  /\ ecl_fits En1_eq_dec T (qb_from b1) e' ((ecl_sub_row V_eq_dec En2_eq_dec Q1) ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) v e' r))
    /\ (forall r s, ecl_fits En1_eq_dec T (qb_from b) e r ->
          ecl_fits En1_eq_dec T (qb_from b) e s ->
          (forall v e', In (v, inl e') (qb_from b2) ->
             (ecl_sub_row V_eq_dec En2_eq_dec Q1) ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) v e' r = (ecl_sub_row V_eq_dec En2_eq_dec Q1) ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) v e' s) -> r = s)
    /\ (forall g : V -> En2 -> (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj),
          (forall v e', In (v, inl e') (qb_from b2) ->
             exists b1, q_block_of En2_eq_dec Q1 e' = Some b1
                        /\ ecl_fits En1_eq_dec T (qb_from b1) e' (g v e')) ->
          exists r, ecl_fits En1_eq_dec T (qb_from b) e r
                    /\ forall v e', In (v, inl e') (qb_from b2) ->
                         (ecl_sub_row V_eq_dec En2_eq_dec Q1) ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) v e' r = g v e').

(* W1 (renamed Q1 WHERE). The w1 part of the composite WHERE holds on a
   tuple exactly when each sub-row satisfies the WHERE of its Q1 block
   (ev_trans1 of a renamed equation on r is ev_trans1 of the equation
   on the sub-row). *)
Definition ecl_s_w1 : Prop :=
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall e b b2 ps w1 w2,
      q_block_of En3_eq_dec Q e = Some b ->
      q_block_of En3_eq_dec Q2 e = Some b2 ->
      (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec) Q1 Q2 e = inl ps ->
      (Spec.eval_query_comp.qc_q1_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec) Q1 e ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) b2 = inl w1 ->
      (Spec.eval_query_comp.qc_q2_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec) Q1 Q2 e ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) b2 = inl w2 ->
      qb_from b = (Spec.eval_query_comp.qc_from_of V Ty En1 nm) ps ->
      qb_where b = w1 ++ w1 ++ w2 ->
    forall r, ecl_fits En1_eq_dec T (qb_from b) e r ->
    ((ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec T) (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_saturate_correct.col_theory (inst_collage I)) []) (qb_from b) w1 r <->
     forall v e' b1, In (v, inl e') (qb_from b2) ->
       q_block_of En2_eq_dec Q1 e' = Some b1 ->
       (ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T) (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_saturate_correct.col_theory (inst_collage I)) []) (qb_from b1) (qb_where b1) ((ecl_sub_row V_eq_dec En2_eq_dec Q1) ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) v e' r)).

(* W2 (WHERE TRANSLATION THROUGH qc_trans; the hard layer). On a tuple
   whose sub-rows are rows of o1, the w2 part of the composite WHERE is
   provable exactly when every WHERE equation of the Q2 block is
   answered "equal" by o1's question on F e r. *)
Definition ecl_s_w2 : Prop :=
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall e b b2 ps w1 w2,
      q_block_of En3_eq_dec Q e = Some b ->
      q_block_of En3_eq_dec Q2 e = Some b2 ->
      (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec) Q1 Q2 e = inl ps ->
      (Spec.eval_query_comp.qc_q1_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec) Q1 e ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) b2 = inl w1 ->
      (Spec.eval_query_comp.qc_q2_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec) Q1 Q2 e ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) b2 = inl w2 ->
      qb_from b = (Spec.eval_query_comp.qc_from_of V Ty En1 nm) ps ->
      qb_where b = w1 ++ w1 ++ w2 ->
    forall r, ecl_fits En1_eq_dec T (qb_from b) e r ->
    (forall v e', In (v, inl e') (qb_from b2) ->
         In ((ecl_sub_row V_eq_dec En2_eq_dec Q1) ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) v e' r) (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e')) ->
    ((ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec T) (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_saturate_correct.col_theory (inst_collage I)) []) (qb_from b) w2 r <->
     (ecl_eqs_hold V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj V_eq_dec T2) (fun l r' => (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q) [] l r' = d_equal) (qb_from b2) (qb_where b2) ((ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r)).

(* TOP, conjunct 1 of ecl_iso_rows. *)
Definition ecl_s_maps : Prop :=
  ecl_l_rows_o ->
  ecl_l_rows_o1 ->
  ecl_l_rows_o12 ->
  ecl_s_read ->
  ecl_s_decl ->
  ecl_s_split ->
  ecl_s_w1 ->
  ecl_s_w2 ->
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall e r, In e (sch_ens (q_dst Q2)) -> In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o) e) ->
      In ((ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r) (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec RD YD Obj_eq_dec o12) e).

(* TOP, conjunct 2 of ecl_iso_rows. *)
Definition ecl_s_inj : Prop :=
  ecl_l_rows_o ->
  ecl_l_rows_o1 ->
  ecl_s_read ->
  ecl_s_decl ->
  ecl_s_split ->
  ecl_s_w1 ->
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall e r s, In e (sch_ens (q_dst Q2)) ->
      In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o) e) -> In s (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o) e) -> (ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r = (ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e s -> r = s.

(* TOP, conjunct 3 of ecl_iso_rows. *)
Definition ecl_s_onto : Prop :=
  ecl_l_rows_o ->
  ecl_l_rows_o1 ->
  ecl_l_rows_o12 ->
  ecl_s_read ->
  ecl_s_decl ->
  ecl_s_split ->
  ecl_s_w1 ->
  ecl_s_w2 ->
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall e s, In e (sch_ens (q_dst Q2)) -> In s (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec RD YD Obj_eq_dec o12) e) ->
      exists r, In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o) e) /\ (ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r = s.

(* TOP, used for conjunct 4. A full tuple of the composite block whose
   sub-rows are rows of o1 is a row of o when F sends it to a row of o12. *)
Definition ecl_s_reflect : Prop :=
  ecl_l_rows_o ->
  ecl_l_rows_o1 ->
  ecl_l_rows_o12 ->
  ecl_s_read ->
  ecl_s_decl ->
  ecl_s_split ->
  ecl_s_w1 ->
  ecl_s_w2 ->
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall e r b b2 ps,
      q_block_of En3_eq_dec Q e = Some b ->
      q_block_of En3_eq_dec Q2 e = Some b2 ->
      (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec) Q1 Q2 e = inl ps ->
      ecl_fits En1_eq_dec T (qb_from b) e r ->
      (forall v e', In (v, inl e') (qb_from b2) ->
         In ((ecl_sub_row V_eq_dec En2_eq_dec Q1) ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) v e' r) (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e')) ->
      In ((ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r) (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec RD YD Obj_eq_dec o12) e) -> In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o) e).

(* TOP, used for conjunct 4 (hard: qc_fk clauses, again through qc_trans).
   The composite foreign key sends a row r of o to a full tuple z whose
   sub-rows are rows of o1 (the images of r's sub-rows along Q1's
   clauses), and F carries it to o12's foreign key of F e r. *)
Definition ecl_s_fk_commute : Prop :=
  ecl_l_rows_o ->
  ecl_l_rows_o1 ->
  ecl_s_read ->
  ecl_s_decl ->
  ecl_s_split ->
  ecl_s_w1 ->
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall k e e' r,
      key_lookup Fk3_eq_dec k (sch_fks (q_dst Q2)) = Some (e, e') ->
      In e (sch_ens (q_dst Q2)) -> In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o) e) ->
      exists z b b2 ps,
        vw_fk (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o) r k = Some z
        /\ vw_fk (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec RD YD Obj_eq_dec o12) ((ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r) k = Some ((ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e' z)
        /\ q_block_of En3_eq_dec Q e' = Some b
        /\ q_block_of En3_eq_dec Q2 e' = Some b2
        /\ (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec) Q1 Q2 e' = inl ps
        /\ ecl_fits En1_eq_dec T (qb_from b) e' z
        /\ (forall v e'', In (v, inl e'') (qb_from b2) ->
              In ((ecl_sub_row V_eq_dec En2_eq_dec Q1) ((Spec.eval_query_comp.qc_iso_of V Ty En1 nm) ps) v e'' z) (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e'')).

(* TOP, used for conjunct 4 (hard: validity of eval). Every foreign key of
   U sends a row of o12 to a row of o12: T2 is a model of T and Q2
   passed eval_query_check. *)
Definition ecl_s_o12_closed : Prop :=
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall k e e' s,
      key_lookup Fk3_eq_dec k (sch_fks (q_dst Q2)) = Some (e, e') ->
      In e (sch_ens (q_dst Q2)) -> In s (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec RD YD Obj_eq_dec o12) e) ->
      exists z, vw_fk (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec RD YD Obj_eq_dec o12) s k = Some z /\ In z (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec RD YD Obj_eq_dec o12) e').


(* ------------------------------------------------------------------ *)
(* Assembly.                                                           *)
(* ------------------------------------------------------------------ *)

(* The attribute part: U has no attributes, so there is nothing to
   check. *)
Lemma ecl_atts_vacuous {V Ty En Sym Fk Att Obj Ra Rb Val1 Val2 : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (S : schema V Ty En Sym Fk Att Obj)
    (v1 : ecl_view En Fk Att Ra Val1) (v2 : ecl_view En Fk Att Rb Val2)
    (f : En -> Ra -> Rb) (g : Val2 -> option Val1) :
  sch_atts S = [] -> ecl_iso_atts Att_eq_dec S v1 v2 f g.
Proof.
  intros HS a e ty r Hk. rewrite HS in Hk. simpl in Hk. discriminate Hk.
Qed.

Theorem ecl_assemble_eval :
  ecl_s_block -> ecl_s_where_q1 -> ecl_s_where_q -> ecl_s_where_q2 ->
  ecl_s_rows_o -> ecl_s_rows_o1 -> ecl_s_rows_o12 ->
  ecl_s_read -> ecl_s_decl -> ecl_s_split -> ecl_s_w1 -> ecl_s_w2 ->
  ecl_s_maps -> ecl_s_inj -> ecl_s_onto -> ecl_s_reflect ->
  ecl_s_fk_commute -> ecl_s_o12_closed ->
  eval_comp_iso.
Proof.
  intros Sblock Swq1 Swq Swq2 Sro Sro1 Sro12 Sread Sdecl Ssplit Sw1 Sw2
         Smaps Sinj Sonto Srefl Sfk Sclosed.
  pose proof (Sro Sblock Swq) as Lo.
  pose proof (Sro1 Sblock Swq1) as Lo1.
  pose proof (Sro12 Sblock Swq2) as Lo12.
  specialize (Smaps Lo Lo1 Lo12 Sread Sdecl Ssplit Sw1 Sw2).
  specialize (Sinj Lo Lo1 Sread Sdecl Ssplit Sw1).
  specialize (Sonto Lo Lo1 Lo12 Sread Sdecl Ssplit Sw1 Sw2).
  specialize (Srefl Lo Lo1 Lo12 Sread Sdecl Ssplit Sw1 Sw2).
  specialize (Sfk Lo Lo1 Sread Sdecl Ssplit Sw1).
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 RD YD H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16.
  specialize (Smaps V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16).
  specialize (Sinj V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16).
  specialize (Sonto V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16).
  specialize (Srefl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16).
  specialize (Sfk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16).
  specialize (Sclosed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16).
  exists (ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1).
  split.
  - split; [exact Smaps|].
    split; [exact Sinj|].
    split; [exact Sonto|].
    intros k e e' r Hk He Hr.
    destruct (Sfk k e e' r Hk He Hr)
      as (z & b & b2 & ps & Hz & Hfz & Hb & Hb2 & Hps & Hfit & Hsub).
    exists z. split; [exact Hz|]. split; [|exact Hfz].
    destruct (Sclosed k e e' ((ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r) Hk He (Smaps e r He Hr)) as (z' & Hz' & Hin).
    rewrite Hfz in Hz'. injection Hz' as Hz'. subst z'.
    exact (Srefl e' z b b2 ps Hb Hb2 Hps Hfit Hsub Hin).
  - apply ecl_atts_vacuous. destruct H8 as [_ H8]. exact H8.
Qed.

(* ------------------------------------------------------------------ *)
(* coeval_comp_iso: split in Proofs/eval_comp_law_coeval_iface.v.      *)
(* ------------------------------------------------------------------ *)

Print Assumptions ecl_atts_vacuous.
Print Assumptions ecl_assemble_eval.

