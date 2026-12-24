(* Status: FALSE AS STATED. Not proved; kept because other files use its
   definitions. `coeval_chain_equiv` fails for an instance that is not
   well formed (Examples/eval_coeval_chain_atk_lit.v, theorem
   coeval_chain_equiv_false). The proved replacement, which adds that
   the instance passes the instance check, is
   Spec/eval_coeval_chain_wf.v. *)

(* Piece eval-coeval-chain: co-eval of Q1 on the co-eval of Q2 matches
   co-eval of the composite [Q1; Q2], at the level of presentations (a
   finite, CQL-side counterpart of the paper's Lemma 8.7 item 3,
   Lambda_{Lambda_N o M} ~= Lambda_N o Lambda_M).
   Q1: S -> T and Q2: T -> U; the composite Q: S -> U is query_comp
   (eval_query_comp.v), before any redundancy removal. J is an instance
   on U, the presentation IJ saturated to the tables JT with type
   algebra JA.
     - The composite side: coeval_pres of Q on J (eval_coeval_pres.v),
       the presentation Pc over S.
     - The chained side, in CQL's order: co-eval of Q2 on J runs to its
       end with coeval_tables (eval_coeval.v), answer o2; then
       coeval_pres of Q1 on o2's schema, tables and type algebra
       (cv_out_tables o2, cv_out_talg o2) is the presentation P1 over S.
   "Matches": Pc and P1 are equivalent presentations up to renaming:
   a map F from Pc's generators to terms of P1 and a map B from P1's
   generators to terms of Pc, each sending a generator of entity en to
   a term of entity en, each sending every equation of its presentation
   to an equation provable in the other (pres_provable,
   base_saturate_correct.v), and each round trip giving back, provably,
   the generator it started from. Terms are carried by base_transform's
   tf_apply.
   Q1 and Q2 are queries CQL accepts: each passes the query
   check (eval_query_check.v, validation on) with deciders that answer
   rightly, over well-formed schemas, and no block binds one FROM name
   to two different sorts (CQL's Util.putSafely).
   Scope: the empty typeside and no attributes on S, T and U; every FROM
   variable of Q1 and Q2 entity-sorted; IJ, Pc and P1 have no labelled
   nulls; the runs finish; the deciders answer rightly on every collage
   they are built for.
   Not here: saturated tables of the two sides (the eval-comp-law
   piece); the general typeside; type-sorted FROM variables; redundancy
   removal; runs that stop.*)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.rel_query.
From CqlCoq Require Spec.base_term_type Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_check
  Spec.base_schema_check Spec.eval_query_check
  Spec.eval_query_comp Spec.eval_coeval_pres Spec.eval_coeval.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Carrying terms of one presentation into another.                   *)
(* ------------------------------------------------------------------ *)

(* The transform from P to P' that sends each generator g of P to F g,
   a term of P'. It lists one image per entry of P's generator list
   and no images of labelled nulls (in this piece's scope neither side
   has labelled nulls). *)
Definition ccc_transform {V Ty En Sym Fk Att G1 K1 G2 K2 Obj : Type}
    (P : inst_pres V Ty En Sym Fk Att G1 K1 Obj)
    (P' : inst_pres V Ty En Sym Fk Att G2 K2 Obj)
    (F : G1 -> term V Ty Sym Fk Att G2 K2 Obj)
    : transform V Ty En Sym Fk Att G1 K1 G2 K2 Obj :=
  Build_transform P P' (map (fun p => (fst p, F (fst p))) (inst_gens P)) [].

(* F is a map of presentations from P to P':
     - each generator g of P, of entity en, goes to a term of entity en
       of P';
     - each equation of P, carried by F (tf_apply), becomes two terms
       that are provably equal in P'. *)
Definition ccc_map_ok {V Ty En Sym Fk Att G1 K1 G2 K2 Obj : Type}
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
    (F : G1 -> term V Ty Sym Fk Att G2 K2 Obj) : Prop :=
  (forall (g : G1) (en : En),
      In (g, en) (inst_gens P) ->
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec
        P' en (F g)) /\
  (forall e : inst_eq V Ty Sym Fk Att G1 K1 Obj,
      In e (inst_eqs P) ->
      exists l r : term V Ty Sym Fk Att G2 K2 Obj,
        tf_apply G1_eq_dec K1_eq_dec (ccc_transform P P' F) (ieq_lhs e)
          = inl l /\
        tf_apply G1_eq_dec K1_eq_dec (ccc_transform P P' F) (ieq_rhs e)
          = inl r /\
        Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk_eq_dec Att_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec
          En_eq_dec P' l r).

(* Going from P to P' by F and back by B gives each generator of P back:
   B carried over F g is a term provably equal, in P, to g. *)
Definition ccc_round_trip {V Ty En Sym Fk Att G1 K1 G2 K2 Obj : Type}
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
    (B : G2 -> term V Ty Sym Fk Att G1 K1 Obj) : Prop :=
  forall (g : G1) (en : En),
    In (g, en) (inst_gens P) ->
    exists t : term V Ty Sym Fk Att G1 K1 Obj,
      tf_apply G2_eq_dec K2_eq_dec (ccc_transform P' P B) (F g) = inl t /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec
        P (t_gen V Ty Sym Fk Att G1 K1 Obj g) t.

(* P and P' are equivalent up to renaming: maps both ways, each a map
   of presentations, and both round trips give the generators back. *)
Definition ccc_equiv {V Ty En Sym Fk Att G1 K1 G2 K2 Obj : Type}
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
    (P' : inst_pres V Ty En Sym Fk Att G2 K2 Obj) : Prop :=
  exists (F : G1 -> term V Ty Sym Fk Att G2 K2 Obj)
         (B : G2 -> term V Ty Sym Fk Att G1 K1 Obj),
    ccc_map_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec P P' F /\
    ccc_map_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      G2_eq_dec K2_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P' P B /\
    ccc_round_trip V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      G1_eq_dec K1_eq_dec G2_eq_dec K2_eq_dec Obj_eq_dec En_eq_dec P P' F B /\
    ccc_round_trip V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      G2_eq_dec K2_eq_dec G1_eq_dec K1_eq_dec Obj_eq_dec En_eq_dec P' P B F.

(* ------------------------------------------------------------------ *)
(* The scope.                                                          *)
(* ------------------------------------------------------------------ *)

(* The schema is over the empty typeside and has no attributes. *)
Definition ccc_empty_ts {V Ty En Sym Fk Att Obj : Type}
    (S : schema V Ty En Sym Fk Att Obj) : Prop :=
  sch_ts S = ts_empty /\ sch_atts S = [].

(* Every FROM variable of every block of the query is entity-sorted. *)
Definition ccc_entity_from {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) : Prop :=
  forall (e : En2) (b : q_block V Ty En1 Sym Fk1 Att1 Obj),
    In (e, b) (q_ens Q) ->
    forall (v : V) (ty : Ty), ~ In (v, inr ty) (qb_from b).

(* The decider answers rightly on every collage it is built for, for
   that collage's theory (base_decide_sound's answers_right). *)
Definition ccc_decider_right {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (d : decider V Ty En Sym Fk Att Gen Sk Obj
           (collage V Ty En Sym Fk Att Gen Sk Obj)) : Prop :=
  forall (n : nat) (Z : collage V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj),
    d n Z = built_ok q ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory Z) q.

(* Q is a query from q_src Q to q_dst Q that CQL accepts:
     - one typeside for source and target;
     - source and target schemas are well formed (base_schema_check's
       sch_wf);
     - the query check eval_query_check accepts Q (eqc_ok, with
       the query-level dont_validate_unsafe off, CQL's default; fk_dv k
       is the switch on the clause of k), with deciders d_of that answer
       rightly on every collage they are built for;
     - every FROM variable is entity-sorted (no labelled nulls in any
       block);
     - no FROM name of a block is bound to two different sorts. A name
       listed twice with the same sort is allowed, as CQL allows it:
       CQL reads a block's FROM list with Util.toMapSafely, whose
       putSafely refuses a key only when its two values differ. *)
Definition ccc_query_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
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
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d_of : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (collage V Ty En1 Sym Fk1 Att1 V V Obj))
    (qfuel : nat) (fk_dv : Fk2 -> bool)
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) : Prop :=
  sch_ts (q_src Q) = sch_ts (q_dst Q)
  /\ Spec.base_schema_check.sch_wf java_tys obj_test (q_src Q)
  /\ Spec.base_schema_check.sch_wf java_tys obj_test (q_dst Q)
  /\ (forall e, ccc_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                  Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec
                  (d_of e))
  /\ Spec.eval_query_check.eval_query_check java_tys java_tys obj_test
       V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel fk_dv false Q
     = Spec.eval_query_check.eqc_ok
  /\ (forall e b, Spec.rel_query.q_block_of En2_eq_dec Q e = Some b ->
        Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b) = [])
  /\ (forall e b, Spec.rel_query.q_block_of En2_eq_dec Q e = Some b ->
        forall (v : V) (s s' : En1 + Ty),
          In (v, s) (Spec.rel_query.qb_from b) ->
          In (v, s') (Spec.rel_query.qb_from b) -> s = s').

(* ------------------------------------------------------------------ *)
(* Proposition (to be proved in Proofs/eval_coeval_chain.v).           *)
(* ------------------------------------------------------------------ *)

(* Q1: S -> T and Q2: T -> U (q_src Q2 is q_dst Q1) compose to Q
   (query_comp, fresh FROM names nm 0, nm 1,... pairwise distinct).
   Q1 and Q2 each pass the query check (ccc_query_ok).
   S, T, U: empty typeside, no attributes. Q1, Q2: entity-sorted FROM
   only. J on U: IJ, with no labelled nulls, saturated by dJ with step
   limit jfuel to JT, type algebra JA. Co-eval of Q2 on J finishes with
   o2 (options o, fuel, reduction, require, fast; decider d2; equation
   order order2; schema expressions XJ2, XQ2). The composite side is
   coeval_pres of Q on J, Pc; the chained side is coeval_pres of Q1 on
   o2's schema, tables and type algebra, P1. Neither Pc nor P1 has
   labelled nulls. Then Pc and P1 are equivalent up to renaming. *)
Definition coeval_chain_equiv : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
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
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j : nat, nm i = nm j -> i = j) ->
    ccc_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 q1fuel fk_dv1 Q1 ->
    ccc_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 q2fuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    ccc_entity_from Q1 -> ccc_entity_from Q2 ->
    (* the empty typeside *)
    ccc_empty_ts (q_src Q1) -> ccc_empty_ts (q_dst Q1) ->
    ccc_empty_ts (q_dst Q2) ->
    (* the instance J on U *)
    inst_sch IJ = q_dst Q2 ->
    inst_sks IJ = [] ->
    ccc_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk3_eq_dec Att3_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En3_eq_dec dJ ->
    saturate_inst En3_eq_dec Fk3_eq_dec Gen_eq_dec dJ jfuel IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En3_eq_dec Sym_eq_dec Fk3_eq_dec Att3_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch IJ) (inst_collage IJ) JT
    = ta_ok JA ->
    (* co-eval of Q2 on J, to the end *)
    ccc_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      G3D K3D Obj_eq_dec En2_eq_dec d2 ->
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec
      Obj_eq_dec o d2 fuel order2 reduction require fast XJ2 XQ2
      (inst_sch IJ) JT JA Q2
    = Spec.eval_coeval.cv_ok o2 ->
    (* the composite side *)
    Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen
      Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec
      Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch IJ) JT JA Q
    = Spec.eval_coeval_pres.ce_ok Pc ->
    (* the chained side *)
    Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      (Spec.eval_coeval_pres.ce_gen V En3)
      (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec K3D Obj_eq_dec
      (inst_sch (Spec.eval_coeval.cv_out_pres o2))
      (Spec.eval_coeval.cv_out_tables o2) (Spec.eval_coeval.cv_out_talg o2) Q1
    = Spec.eval_coeval_pres.ce_ok P1 ->
    (* no labelled nulls on either side *)
    inst_sks Pc = [] -> inst_sks P1 = [] ->
    ccc_equiv V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      G3D K3D G2D K2D Obj_eq_dec En1_eq_dec Pc P1.
