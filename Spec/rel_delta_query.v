(* Piece rel-delta-query: the query `delta F Q`.
   Given a mapping F: S -> S' and a query Q: S' -> T, compute the
   query from S to T the way CQL's QueryExpDeltaMigrate.eval0 does:
     - for each entity e of T, in the order of T's entities: take Q's
       block for e, freeze it into an instance over S' (qb_frozen),
       saturate it and build its type algebra, take Delta_F of it
       (delta_inst.v), then number the generators of the result 0..n-1
       in the order of its presentation and its labelled nulls n.. in
       theirs, and give each number i the variable `vname i`
       (CQL: DeltaInstance.unfreeze(ops), "v" + i). The new block for e
       has FROM = these variables, each with its entity of S (a
       generator) or type (a labelled null), and WHERE = the equations
       of Delta_F's presentation with every generator and labelled null
       renamed;
     - for each attribute a of Q, first entry of each name first:
       a: e -> ty in T. Build the transform from the type block of ty
       (one labelled null `y`, no equations) to the frozen block of e
       sending y to Q's term for a (CQL: Query.att), take Delta_F of it
       (delta_trans.v), require exactly one labelled null in its source
       (CQL: Util.get0 on sksExtensional), and rename its image with
       e's numbering (CQL: DeltaInstance.unfreeze(term));
     - if T has a foreign key, refuse (CQL: throw "todo"); otherwise
       the query (F's source, T, the blocks, the attribute terms, no
       foreign key clauses).
   Every step that CQL throws on gives an error value. Saturation takes
   a decider and a step limit and reports running out.
   Not here: the type check of `delta F Q` and the runtime schema
   checks of DeltaInstance / DeltaTransform (delta-inst-check, typing);
   the checks run by the Query constructor (eval-query-check); removal
   of redundant variables in makeQuery; options; aggregates; the
   validation of the per-attribute transforms; `extracted`; printing.
   The type algebra of each block is base_talg.v's, with no
   simplification (CQL with talg_reduction = 0); simplifying it is
   base-talg-simplify.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_transform Spec.delta_inst
  Spec.delta_trans Spec.rel_query.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Names of the types.                                                 *)
(*   V, Ty, Sym, Obj   shared (CQL: String, Ty, Sym, external values)  *)
(*   En1, Fk1, Att1    S, the source of F (and of the result)          *)
(*   En2, Fk2, Att2    S', the target of F and the source of Q         *)
(*   En3, Fk3, Att3    T, the target of Q (and of the result)          *)
(* The FROM variables of Q's blocks, and so the generators and         *)
(* labelled nulls of each frozen block, are of type V (CQL: String).    *)
(* ------------------------------------------------------------------ *)

(* Why there is no result. Each constructor is a place where CQL throws.
   rw_no_block e          Q has no block for the entity e of T
                          (CQL: Q0.ens.get(en) is null; NPE)
   rw_sat e w             saturating the block of e stopped, including
                          running out of steps (CQL: Frozen's algebra)
   rw_talg e w            building the type algebra of the block of e
                          stopped
   rw_delta e w           Delta_F of the block of e stopped
                          (CQL: DeltaInstance)
   rw_unnumbered_gen e g  a generator g of Delta_F of the block of e
                          occurs in a term but has no number
                          (CQL: m1.get(g) is null; NPE)
   rw_unnumbered_sk e s   the same for a labelled null s (CQL: m2.get)
   rw_no_att a            a is an attribute of Q but not of T
                          (CQL: dst.atts.get(att2) is null; NPE)
   rw_no_delta_block a e  T says a starts at e but no block of e was
                          computed (CQL: ens0.get(en) is null; NPE)
   rw_ty_sat a w          saturating the type block of a's type stopped
   rw_ty_talg a w         building its type algebra stopped
   rw_delta_att a w       Delta_F of a's transform stopped
                          (CQL: DeltaTransform)
   rw_not_one_sk a n      the source of Delta_F of a's transform has n
                          labelled nulls, n <> 1
                          (CQL: Util.get0, "Size != 1 on...")
   rw_todo                T has a foreign key (CQL: "todo") *)
Inductive rdq_why
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type) : Type :=
| rw_no_block (e : En3)
| rw_sat (e : En3)
    (w : Spec.base_saturate.sat_stop V Ty En2 Sym Fk2 Att2 V V Obj)
| rw_talg (e : En3)
    (w : Spec.base_talg.talg_stop V Ty En2 Sym Fk2 Att2 V V Obj)
| rw_delta (e : En3)
    (w : Spec.delta_inst.delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 V V Obj)
| rw_unnumbered_gen (e : En3) (g : Spec.delta_inst.delta_row En1)
| rw_unnumbered_sk (e : En3) (s : Spec.base_talg.talg_gen V Att2)
| rw_no_att (a : Att3)
| rw_no_delta_block (a : Att3) (e : En3)
| rw_ty_sat (a : Att3)
    (w : Spec.base_saturate.sat_stop V Ty En2 Sym Fk2 Att2 V V Obj)
| rw_ty_talg (a : Att3)
    (w : Spec.base_talg.talg_stop V Ty En2 Sym Fk2 Att2 V V Obj)
| rw_delta_att (a : Att3)
    (w : Spec.delta_trans.delta_trans_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           V V V V Obj)
| rw_not_one_sk (a : Att3) (n : nat)
| rw_todo.

(* A computation that gives an A or stops with a reason. *)
Inductive rdq_run
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj A : Type) : Type :=
| rdq_ok (a : A)
| rdq_stop (why : rdq_why V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj).

Arguments rw_no_block {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} e.
Arguments rw_sat {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} e w.
Arguments rw_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} e w.
Arguments rw_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} e w.
Arguments rw_unnumbered_gen {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} e g.
Arguments rw_unnumbered_sk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} e s.
Arguments rw_no_att {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} a.
Arguments rw_no_delta_block {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} a e.
Arguments rw_ty_sat {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} a w.
Arguments rw_ty_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} a w.
Arguments rw_delta_att {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} a w.
Arguments rw_not_one_sk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj} a n.
Arguments rw_todo {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj}.
Arguments rdq_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj A} a.
Arguments rdq_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj A} why.

(* Numbering a list of keys from k on: the i-th entry gets k + i.
   CQL: IntRef i; entrySet((g, e) -> m1.put(g, new Pair<>(i.i++, e))). *)
Fixpoint rdq_number_from {K X : Type} (k : nat) (l : list (K * X))
    : list (K * (nat * X)) :=
  match l with
  | [] => []
  | (g, x) :: l' => (g, (k, x)) :: rdq_number_from (S k) l'
  end.

(* What is kept of each block of T's entities: the saturated tables and
   type algebra of the frozen block (CQL: the Frozen's algebra, computed
   once), Delta_F of it, and the numbering of Delta_F's generators and
   labelled nulls (CQL: m1, m2). *)
Record rdq_block (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type) : Type :=
  mk_rdq_block {
  rb_tables : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 V V Obj;
  rb_talg   : Spec.base_talg.talg V Ty Sym V Att2 Obj;
  rb_delta  : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 V Att2 Obj;
  rb_gen_no : list (Spec.delta_inst.delta_row En1 * (nat * En1));
  rb_sk_no  : list (Spec.base_talg.talg_gen V Att2 * (nat * Ty))
}.

Arguments mk_rdq_block {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _ _ _.
Arguments rb_tables {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments rb_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments rb_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments rb_gen_no {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments rb_sk_no {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _.

Section RelDeltaQuery.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type.

  (* CQL compares all of these with equals (map keys, Term.equals). *)
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y}.
  Variable Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation run A :=
    (rdq_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj A).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation qry :=
    (Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj).
  Local Abbreviation res :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj).
  Local Abbreviation blk1 :=
    (Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation blk2 :=
    (Spec.rel_query.q_block V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation qtm1 := (Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation qeq1 := (Spec.rel_query.q_eq V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen V Att2).
  (* A term of Delta_F of a frozen block. *)
  Local Abbreviation dtm :=
    (Spec.base_term.term V Ty Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation rblk := (rdq_block V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation frz :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 V V Obj).
  Local Abbreviation dcd :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 V V Obj
       (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 V V Obj)).

  (* The decider and step limit used for every frozen block (each
     entity's block and each type block). CQL: each Frozen has CQL's prover built for it. *)
  Variable d : dcd.
  Variable fuel : nat.
  (* The name of the variable numbered i. CQL: "v" + i. *)
  Variable vname : nat -> V.
  (* The name of the one labelled null of a type block. CQL: "_y_". *)
  Variable y : V.

  (* ---------------------------------------------------------------- *)
  (* Plumbing.                                                         *)
  (* ---------------------------------------------------------------- *)

  Definition rdq_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | rdq_ok a => f a
    | rdq_stop w => rdq_stop w
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint rdq_map {A B : Type} (f : A -> run B) (l : list A)
      : run (list B) :=
    match l with
    | [] => rdq_ok []
    | a :: l' =>
        rdq_bind (f a) (fun b =>
        rdq_bind (rdq_map f l') (fun bs => rdq_ok (b :: bs)))
    end.

  (* ---------------------------------------------------------------- *)
  (* Renaming. CQL: DeltaInstance.unfreeze(term) =                     *)
  (* term.mapGenSk(g -> "v" + m1.get(g).first,                         *)
  (*               s -> "v" + m2.get(s).first).                        *)
  (* A key put twice into m1 / m2 keeps its last number, so the number *)
  (* of a key is read from the last entry of the numbering.            *)
  (* ---------------------------------------------------------------- *)

  Definition rdq_gen_no (b : rblk) (g : row) : option nat :=
    option_map fst
      (Spec.base_saturate.key_lookup
         (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) g (rev (rb_gen_no b))).

  Definition rdq_sk_no (b : rblk) (s : ygen) : option nat :=
    option_map fst
      (Spec.base_saturate.key_lookup
         (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec V_eq_dec) s
         (rev (rb_sk_no b))).

  Fixpoint rdq_rename (e : En3) (b : rblk) (t : dtm) {struct t} : run qtm1 :=
    match t with
    | Spec.base_term.t_var x => rdq_ok (Spec.base_term.t_var x)
    | Spec.base_term.t_sym f args =>
        let fix go (ts : list dtm) : run (list qtm1) :=
          match ts with
          | [] => rdq_ok []
          | u :: us =>
              rdq_bind (rdq_rename e b u) (fun u' =>
              rdq_bind (go us) (fun us' => rdq_ok (u' :: us')))
          end in
        rdq_bind (go args) (fun args' =>
          rdq_ok (Spec.base_term.t_sym f args'))
    | Spec.base_term.t_att a u =>
        rdq_bind (rdq_rename e b u) (fun u' =>
          rdq_ok (Spec.base_term.t_att a u'))
    | Spec.base_term.t_fk k u =>
        rdq_bind (rdq_rename e b u) (fun u' =>
          rdq_ok (Spec.base_term.t_fk k u'))
    | Spec.base_term.t_gen g =>
        match rdq_gen_no b g with
        | Some i => rdq_ok (Spec.base_term.t_gen (vname i))
        | None => rdq_stop (rw_unnumbered_gen e g)
        end
    | Spec.base_term.t_sk s =>
        match rdq_sk_no b s with
        | Some i => rdq_ok (Spec.base_term.t_sk (vname i))
        | None => rdq_stop (rw_unnumbered_sk e s)
        end
    | Spec.base_term.t_obj o ty => rdq_ok (Spec.base_term.t_obj o ty)
    end.

  (* ---------------------------------------------------------------- *)
  (* Saturating a frozen block and building its type algebra.          *)
  (* ---------------------------------------------------------------- *)

  Definition rdq_saturate (I : frz)
      : (Spec.base_saturate.sat_stop V Ty En2 Sym Fk2 Att2 V V Obj
         + Spec.base_talg.talg_stop V Ty En2 Sym Fk2 Att2 V V Obj
         + (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 V V Obj
            * Spec.base_talg.talg V Ty Sym V Att2 Obj))%type :=
    match Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec V_eq_dec
            d fuel I with
    | Spec.base_saturate.run_stop w => inl (inl w)
    | Spec.base_saturate.run_ok J =>
        match Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                Fk2_eq_dec Att2_eq_dec V_eq_dec V_eq_dec Obj_eq_dec
                (Spec.base_instance.inst_sch I)
                (Spec.base_collage.inst_collage I) J with
        | Spec.base_talg.ta_stop w => inl (inr w)
        | Spec.base_talg.ta_ok A => inr (J, A)
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The entity loop. CQL lines 140-146.                               *)
  (* ---------------------------------------------------------------- *)

  (* One entity e of T: Q's block, frozen over S', saturated; Delta_F of
     it; its numbering; the new block (FROM, WHERE).
     CQL: fr = Q0.ens.get(en); d = new DeltaInstance(F0, fr);
          u = d.unfreeze(ops). *)
  Definition rdq_entity (F : mp) (Q : qry) (e : En3)
      : run (rblk * blk1) :=
    match Spec.rel_query.q_block_of En3_eq_dec Q e with
    | None => rdq_stop (rw_no_block e)
    | Some b =>
    match rdq_saturate (Spec.rel_query.qb_frozen (Spec.rel_query.q_src Q) b) with
    | inl (inl w) => rdq_stop (rw_sat e w)
    | inl (inr w) => rdq_stop (rw_talg e w)
    | inr (J, A) =>
    match Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 V V Obj
            V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
            En2_eq_dec Fk2_eq_dec Att2_eq_dec V_eq_dec V_eq_dec Obj_eq_dec
            F J A with
    | Spec.delta_inst.dl_stop w => rdq_stop (rw_delta e w)
    | Spec.delta_inst.dl_ok o =>
        let P := Spec.delta_inst.dlo_pres o in
        let gs := Spec.base_instance.inst_gens P in
        let ss := Spec.base_instance.inst_sks P in
        let gno := rdq_number_from 0 gs in
        let sno := rdq_number_from (length gs) ss in
        let rb := mk_rdq_block J A o gno sno in
        (* FROM: one variable per distinct generator, then one per
           distinct labelled null, each with its last number. *)
        let from_g :=
          map (fun p => (fst p, inl (snd p) : (En1 + Ty)%type))
            (Spec.base_saturate.first_keys
               (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) gs) in
        let from_s :=
          map (fun p => (fst p, inr (snd p) : (En1 + Ty)%type))
            (Spec.base_saturate.first_keys
               (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec V_eq_dec) ss) in
        rdq_bind (rdq_map (fun p =>
                    match fst p with
                    | inl g => match rdq_gen_no rb g with
                               | Some i => rdq_ok (vname i, snd p)
                               | None => rdq_stop (rw_unnumbered_gen e g)
                               end
                    | inr s => match rdq_sk_no rb s with
                               | Some i => rdq_ok (vname i, snd p)
                               | None => rdq_stop (rw_unnumbered_sk e s)
                               end
                    end)
                    (map (fun p => (inl (fst p) : (row + ygen)%type, snd p)) from_g
                     ++ map (fun p => (inr (fst p) : (row + ygen)%type, snd p)) from_s))
          (fun from =>
        (* WHERE: CQL eqs((lhs, rhs) -> unfEq.add(new Eq<>(null,
           unfreeze(lhs), unfreeze(rhs)))). *)
        rdq_bind (rdq_map (fun q =>
                    rdq_bind (rdq_rename e rb (Spec.base_instance.ieq_lhs q))
                      (fun l =>
                    rdq_bind (rdq_rename e rb (Spec.base_instance.ieq_rhs q))
                      (fun r => rdq_ok (Spec.base_instance.Build_inst_eq l r
                                        : qeq1))))
                    (Spec.base_instance.inst_eqs P))
          (fun where_ =>
        rdq_ok (rb, Spec.rel_query.Build_q_block from where_)))
    end end end.

  (* All entities of T, in the order of T's entities. *)
  Definition rdq_entities (F : mp) (Q : qry)
      : run (list (En3 * (rblk * blk1))) :=
    rdq_map (fun e => rdq_bind (rdq_entity F Q e) (fun p => rdq_ok (e, p)))
      (Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q)).

  (* ---------------------------------------------------------------- *)
  (* The attribute loop. CQL lines 147-155.                            *)
  (* ---------------------------------------------------------------- *)

  (* One attribute a of Q with its term t.
     CQL: t = new DeltaTransform<>(F0, Q0.att(att)), where Q0.att(att)
     is the transform from tys.get(ty) to ens.get(en2) sending its one
     labelled null to Q's term (Query.att, LiteralTransform);
     t0 = Util.get0(t.sksExtensional().values());
     atts.put(att, ens0.get(en).unfreeze(t0)). *)
  Definition rdq_attribute (F : mp) (Q : qry)
      (bs : list (En3 * (rblk * blk1))) (a : Att3)
      (t : Spec.rel_query.q_term V Ty Sym Fk2 Att2 Obj) : run qtm1 :=
    match Spec.base_term_type.assoc_lookup Att3_eq_dec a
            (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q)) with
    | None => rdq_stop (rw_no_att a)
    | Some (e, ty) =>
    match Spec.rel_query.q_block_of En3_eq_dec Q e with
    | None => rdq_stop (rw_no_delta_block a e)
    | Some b2 =>
    match Spec.base_term_type.assoc_lookup En3_eq_dec e bs with
    | None => rdq_stop (rw_no_delta_block a e)
    | Some (rb, _) =>
    let S2 := Spec.rel_query.q_src Q in
    let I1 := Spec.rel_query.qb_frozen S2 (Spec.rel_query.q_ty_block y ty) in
    let I2 := Spec.rel_query.qb_frozen S2 b2 in
    let h := Spec.base_transform.Build_transform I1 I2 [] [(y, t)] in
    match rdq_saturate I1 with
    | inl (inl w) => rdq_stop (rw_ty_sat a w)
    | inl (inr w) => rdq_stop (rw_ty_talg a w)
    | inr (J1, A1) =>
    match Spec.delta_trans.delta_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
            V V V V Obj
            V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
            En2_eq_dec Fk2_eq_dec Att2_eq_dec V_eq_dec V_eq_dec V_eq_dec
            V_eq_dec Obj_eq_dec
            F h J1 A1 (rb_tables rb) (rb_talg rb) with
    | Spec.delta_trans.dtr_stop w => rdq_stop (rw_delta_att a w)
    | Spec.delta_trans.dtr_ok o =>
        match Spec.base_transform.tf_sks (Spec.delta_trans.dto_trans o) with
        | [(_, t0)] => rdq_rename e rb t0
        | l => rdq_stop (rw_not_one_sk a (length l))
        end
    end end end end end.

  (* ---------------------------------------------------------------- *)
  (* delta F Q. CQL: QueryExpDeltaMigrate.eval0.                       *)
  (* ---------------------------------------------------------------- *)

  Definition rel_delta_query (F : mp) (Q : qry) : run res :=
    rdq_bind (rdq_entities F Q) (fun bs =>
    rdq_bind (rdq_map (fun p => rdq_bind (rdq_attribute F Q bs (fst p) (snd p))
                                  (fun t => rdq_ok (fst p, t)))
                (Spec.base_saturate.first_keys Att3_eq_dec
                   (Spec.rel_query.q_atts Q)))
      (fun atts =>
    match Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q) with
    | _ :: _ => rdq_stop rw_todo
    | [] =>
        rdq_ok (Spec.rel_query.Build_query
                  (Spec.base_mapping.map_src F)
                  (Spec.rel_query.q_dst Q)
                  (map (fun p => (fst p, snd (snd p))) bs)
                  atts
                  [])
    end)).

End RelDeltaQuery.

(* ------------------------------------------------------------------ *)
(* Statements (to be proved in Proofs/rel_delta_query.v).          *)
(* ------------------------------------------------------------------ *)

(* When T has a foreign key there is no result (CQL: "todo"), whatever
   else happens first. *)
Definition rel_delta_query_refuses_target_fks : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type)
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
    (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 V V Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 V V Obj))
    (fuel : nat) (vname : nat -> V) (y : V)
    (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (R : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj),
    Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q) <> [] ->
    rel_delta_query V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
      d fuel vname y F Q <> rdq_ok R.

(* A result has F's source as source, Q's target as target, one block
   per entity of T in T's order, and no foreign key clauses. *)
Definition rel_delta_query_shape : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj : Type)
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
    (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 V V Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 V V Obj))
    (fuel : nat) (vname : nat -> V) (y : V)
    (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (R : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj),
    rel_delta_query V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec Obj_eq_dec
      d fuel vname y F Q = rdq_ok R ->
    Spec.rel_query.q_src R = Spec.base_mapping.map_src F /\
    Spec.rel_query.q_dst R = Spec.rel_query.q_dst Q /\
    map fst (Spec.rel_query.q_ens R)
      = Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q) /\
    Spec.rel_query.q_fks R = [].
