(* Status: PARTLY FALSE AS STATED. `rel_delta_eval_iso` and
   `rel_delta_eval_finish` are proved (Proofs/rel_delta_eq_eval.v).
   `rel_delta_coeval_iso` is false as written
   (Examples/rel_delta_eq_eval_q3_cx_top.v, theorem
   rel_delta_coeval_iso_false): its two sides read literals in
   different ways. A restatement is not written yet. *)

(* Piece rel-delta-eq-eval: Delta along a mapping F: S -> T equals eval
   of toQuery F, and equals co-eval of toCoQuery F, in CQL's sense of
   equal: the same tables up to a one-to-one renaming of row ids, with
   the nulls matched.
     - rel_delta_eval_iso     for J on T (its tables JT and type algebra
                              JA), when delta_inst F J (delta_inst.v)
                              and eval_inst (eval_inst.v) of
                              to_query v F (rel_toquery.v) on J both
                              finish, both keep J's type algebra, and
                              per entity of S a bijection of rows
                              commutes with every foreign key of S and
                              sends each attribute value to the same
                              term of J's type algebra;
     - rel_delta_eval_finish  under the same assumptions, delta_inst F J
                              finishes exactly when eval_inst of
                              to_query v F on J does;
     - rel_delta_coeval_iso   for J on T, when S lists each entity
                              name once, to_coquery F
                              (pi_coquery.v) finishes with Q and
                              coeval_tables (eval_coeval.v) of Q on J
                              finishes, delta_inst F J finishes, keeps
                              J's type algebra, and per entity of S a
                              bijection from its rows to the co-eval
                              answer's rows commutes with every foreign
                              key of S; under it each attribute value of
                              the answer is provably equal (in the
                              answer's presentation) to delta's value
                              with each type-algebra generator y renamed
                              inr y; and on the type side that renaming
                              is an isomorphism from J's type algebra to
                              the answer at every type.
   Nothing is claimed about runs that stop, beyond rel_delta_eval_finish.*)

From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
(* Loaded without Import: their names are used qualified only. *)
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.base_term_type
  Spec.base_schema_check Spec.base_instance_check Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.delta_inst Spec.rel_toquery Spec.pi_coquery
  Spec.eval_inst Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check
  Spec.pi_universal Spec.eval_id_law.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The three results, read as instances on S.                          *)
(* The isomorphism itself (rows one to one, foreign keys commuting,    *)
(* attribute values related) is Spec.eval_id_law.eil_iso, read through *)
(* views (Spec.eval_id_law.eil_view).                                  *)
(* ------------------------------------------------------------------ *)

(* Delta's result delta_out (delta_inst.v), read as an instance on S.
   The rows of an entity e: the rows of dlo_rows tagged with e, each row
   once (dlo_rows holds a row once per occurrence of e in S's entity
   list). The foreign keys and attributes of a row: those of its first
   entry in dlo_fks and dlo_atts (rows compared by equality of
   delta_row, CQL's Pair.equals), each key's first entry. *)
Definition rde_delta_view {V Ty Sym En1 Fk1 Att1 Sk Att2 Obj : Type}
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (d : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
    : Spec.eval_id_law.eil_view En1 Fk1 Att1 (Spec.delta_inst.delta_row En1)
        (talg_term V Ty Sym Sk Att2 Obj) :=
  let eqb := fun r s : Spec.delta_inst.delta_row En1 =>
               if Spec.delta_inst.delta_row_eq_dec En1_eq_dec r s
               then true else false in
  Spec.eval_id_law.mk_eil_view
    (fun e =>
       Some (nodup (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
               (map fst
                  (filter (fun p => if En1_eq_dec (snd p) e then true else false)
                     (Spec.delta_inst.dlo_rows d)))))
    (fun r k =>
       match Spec.eval_id_law.eil_row_lookup eqb r (Spec.delta_inst.dlo_fks d) with
       | Some l => key_lookup Fk1_eq_dec k l
       | None => None
       end)
    (fun r a =>
       match Spec.eval_id_law.eil_row_lookup eqb r (Spec.delta_inst.dlo_atts d) with
       | Some l => key_lookup Att1_eq_dec a l
       | None => None
       end).

(* The result of eval of a query from T to S (eval_inst.v eval_out with
   source En2, Fk2, Att2 and target En1, Fk1, Att1), read as an instance
   on S: the rows of e are those of the first entry of e in evo_ens; the
   foreign keys and attributes of a row are those of its first entry in
   evo_fks and evo_atts (rows compared by eval_row_eqb, CQL's
   Row.equals), each key's first entry. *)
Definition rde_eval_view {V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (o : Spec.eval_inst.eval_out V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj)
    : Spec.eval_id_law.eil_view En1 Fk1 Att1
        (Spec.eval_inst.eval_row V Ty En1 Sym Fk2 Att2 Gen Sk Obj)
        (talg_term V Ty Sym Sk Att2 Obj) :=
  let eqb := Spec.eval_inst.eval_row_eqb V Ty Sym Fk2 Att2 En1 Gen Sk Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En1_eq_dec
               Gen_eq_dec Sk_eq_dec Obj_eq_dec in
  Spec.eval_id_law.mk_eil_view
    (fun e =>
       match key_lookup En1_eq_dec e (Spec.eval_inst.evo_ens o) with
       | Some p => Some (snd p)
       | None => None
       end)
    (fun r k =>
       match Spec.eval_id_law.eil_row_lookup eqb r (Spec.eval_inst.evo_fks o) with
       | Some l => key_lookup Fk1_eq_dec k l
       | None => None
       end)
    (fun r a =>
       match Spec.eval_id_law.eil_row_lookup eqb r (Spec.eval_inst.evo_atts o) with
       | Some l => key_lookup Att1_eq_dec a l
       | None => None
       end).

(* A term of J's type algebra (J on T, attributes Att2) as a term of the
   co-eval answer over S (foreign keys Fk1, attributes Att1): each
   generator y of J's type algebra becomes the labelled null inr y (the
   tag co-eval gives it, eval_coeval_pres.v ce_sk). The type algebra's
   terms have no foreign keys, attributes or generators. *)
Definition rde_up {V Ty Sym Fk1 Att1 En2 Sk Att2 Obj : Type}
    (u : talg_term V Ty Sym Sk Att2 Obj)
    : term V Ty Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
        (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj :=
  Spec.eval_coeval_pres.ce_term_map
    (fun e : Empty_set => match e return Fk1 with end)
    (fun e : Empty_set => match e return Att1 with end)
    (fun e : Empty_set =>
       match e return Spec.eval_coeval_pres.ce_gen V En2 with end)
    (fun y => inr y : Spec.eval_coeval_pres.ce_sk V En2 Sk Att2)
    u.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/rel_delta_eq_eval.v). Statements only.     *)
(* ------------------------------------------------------------------ *)

(* Delta equals eval of toQuery. F is a mapping from S to T; S, T and F
   are well formed (sch_wf of base_schema_check.v, map_wf of
   base_mapping_check.v, for one choice of external types java_tys, test
   obj_test, and any foreign-key variable name fk_var); IJ is a
   well-formed instance presentation on T (inst_wf), JT its saturation
   (any decider dJ and step limit fuelJ), JA its type algebra: J.
   toQuery F, with FROM variable name v, is built as Q; q is any decider
   for eval's WHERE questions. When delta_inst F J finishes with d and
   eval_inst Q J finishes with o, both keep J's type algebra JA, and some
   f is an isomorphism over S from delta's result (rde_delta_view) to
   eval's (rde_eval_view) under which each attribute value is the same
   term of JA. *)
Definition rel_delta_eval_iso : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var v : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En1 Fk1 Att1 Obj)
         (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (d : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (o : Spec.eval_inst.eval_out V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1
                Gen Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    (* S and T are well-formed schemas, F a well-formed mapping *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    (* J: a well-formed presentation on T, saturated, its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toQuery F *)
    Spec.rel_toquery.to_query V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec v F
    = inl Q ->
    (* both runs finish *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok d ->
    Spec.eval_inst.eval_inst V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec Q JT JA q
    = Spec.eval_inst.ev_ok o ->
    Spec.delta_inst.dlo_talg d = JA
    /\ Spec.eval_inst.evo_talg o = JA
    /\ exists f,
         Spec.eval_id_law.eil_iso Fk1_eq_dec Att1_eq_dec S
           (rde_delta_view En1_eq_dec Fk1_eq_dec Att1_eq_dec d)
           (rde_eval_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec o)
           (fun w1 w2 => w1 = w2) f.

(* Delta and eval of toQuery finish together. Same inputs and
   assumptions as rel_delta_eval_iso, without the two runs: delta_inst
   F J finishes exactly when eval_inst of to_query v F on J does (with
   any decider q for WHERE questions). *)
Definition rel_delta_eval_finish : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var v : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En1 Fk1 Att1 Obj)
         (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    Spec.rel_toquery.to_query V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec v F
    = inl Q ->
    (exists d,
       Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         F JT JA
       = Spec.delta_inst.dl_ok d)
    <->
    (exists o,
       Spec.eval_inst.eval_inst V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj
         V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En1_eq_dec Fk1_eq_dec
         Att1_eq_dec Gen_eq_dec Sk_eq_dec Q JT JA q
       = Spec.eval_inst.ev_ok o).

(* Delta equals co-eval of toCoQuery. F is a mapping from S to T; S, T
   and F are well formed (sch_wf, map_wf), S and T have the same
   typeside, S lists each entity name once (List.NoDup on its sch_ens),
   and F respects S's equations: each translates along F to
   two terms provably equal from T's equations
   (base_mapping_eqs.map_respects_eqs with base_decide_sound.provable on
   the theory of T's schema collage). IJ is a well-formed presentation
   on T, JT its saturation with a decider dJ that answers rightly on the
   entity-side collage saturation builds for IJ, JA its type algebra: J.
   toCoQuery F (pi_coquery.v to_coquery, search size
   cq_max_term_size) is built as Q, with FROM-variable naming functions
   gen_name, sk_name that are one to one with disjoint ranges, and a
   decider dY (step limit fuelY) for T's collages whose built answers
   are right for the collage's theory. When coeval_tables of Q on J
   finishes with out (any options o, decider d, step limit fuel,
   equation order, reduction rounds, consistency switches, schema
   expression forms XJ XQ) and d answers rightly on the entity-side
   collage saturation builds from out's collage, then, with P the
   answer's presentation and CT its tables, delta_inst F J finishes with
   some dl, which keeps JA, and:
     - some f is an isomorphism over S from delta's result
       (rde_delta_view) to the answer (eil_coeval_view of CT) under
       which the answer's value a(r) at f e x is provably equal in P to
       delta's value at x with each generator y renamed inr y (rde_up),
       read with the shared external values (eil_shared_values T JA P)
       declared (pu_eq_with);
     - the type side: rde_up is an isomorphism from JA (over T's
       typeside) to P at every type (eil_talg_iso). *)
Definition rel_delta_coeval_iso : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    exists dl,
      Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        F JT JA
      = Spec.delta_inst.dl_ok dl
      /\ Spec.delta_inst.dlo_talg dl = JA
      /\ (exists f,
            Spec.eval_id_law.eil_iso Fk1_eq_dec Att1_eq_dec S
              (rde_delta_view En1_eq_dec Fk1_eq_dec Att1_eq_dec dl)
              (Spec.eval_id_law.eil_coeval_view En1_eq_dec Fk1_eq_dec CT)
              (fun w1 w2 =>
                 Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                   En1_eq_dec P
                   (Spec.eval_id_law.eil_shared_values java_tys obj_test
                      Ty_eq_dec T JA P)
                   w2 (rde_up w1))
              f)
      /\ Spec.eval_id_law.eil_talg_iso java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec Fk1_eq_dec Att1_eq_dec
           GD KD En1_eq_dec T JA P (fun u => rde_up u).
