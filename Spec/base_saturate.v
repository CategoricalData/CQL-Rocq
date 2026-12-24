(* Piece base-saturate: saturation of the entity side of an instance.
   From a schema, the collage of an instance presentation and a decider,
   compute the rows of every entity (one representative term per class
   of entity-sorted terms, starting from the generators and following
   the foreign keys until nothing new appears) and, for each row and
   each foreign key out of its entity, the row it points to.
   The work either finishes, giving the tables, or stops and says why:
   the step limit ran out, the decider refused to be built, the decider
   did not decide a question saturation needed, or the input had a
   variable where CQL throws. It never returns a table it has not
   finished.
   Follows CQL's InitialAlgebra (its main constructor, add, saturate1,
   nf0, and the accessors en, fk, repr, gen, size).
   Not here: the divergence pre-check (checkTermination), the attribute
   side (type algebra, its simplification), require_consistency, the
   proof that the tables present the instance, building the collage,
   and any concrete decider.
   Sources: paper 10-impl.tex
   "Saturation and Query Evaluation"; CQL InitialAlgebra.java,
   InstExpRaw.java, Term.hasTypeType, Schema.fksFrom.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_collage.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Maps written as lists of (key, value): the first entry of a key     *)
(* counts (the convention of base_collage.v and base_schema.v).        *)
(* ------------------------------------------------------------------ *)

Section KeyList.

  Variables K X : Type.
  Variable K_eq_dec : forall x y : K, {x = y} + {x <> y}.

  (* The map's entries in the order CQL's LinkedHashMap iterates them:
     each key once, at its first entry, with the value of that entry. *)
  Fixpoint first_keys (l : list (K * X)) : list (K * X) :=
    match l with
    | [] => []
    | (k, v) :: l' =>
        (k, v) :: filter (fun p => if K_eq_dec (fst p) k then false else true)
                         (first_keys l')
    end.

  (* The value of the first entry of k. None when there is none. *)
  Fixpoint key_lookup (k : K) (l : list (K * X)) : option X :=
    match l with
    | [] => None
    | (k', v) :: l' => if K_eq_dec k k' then Some v else key_lookup k l'
    end.

End KeyList.

Arguments first_keys {K X} _ _.
Arguments key_lookup {K X} _ _ _.

(* ------------------------------------------------------------------ *)
(* Saturation.                                                         *)
(* ------------------------------------------------------------------ *)

Section Saturate.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  (* Entities, foreign keys and generators are compared: CQL compares
     them with equals (as keys of its maps, and in fksFrom). *)
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation ceq := (col_eq V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation sch := (schema V Ty En Sym Fk Att Obj).
  Local Abbreviation qfn := (question_fn V Ty En Sym Fk Att Gen Sk Obj).

  (* ---------------------------------------------------------------- *)
  (* Why saturation stopped without tables.                            *)
  (* ---------------------------------------------------------------- *)

  (* ss_out_of_steps      the step limit ran out (CQL: the `timeout`
                          option, the interrupted-thread check in add)
     ss_refused why       the decider refused to be built from the
                          entity-side equations (CQL: createInstance
                          throws in the constructor)
     ss_undecided l r why the decider did not decide whether l = r, a
                          question nf0 asked (CQL: dp_en.eq throws)
     ss_variable e        the left side of the ground collage equation e
                          has a variable where hasTypeType looks (CQL:
                          "Encountered variable... in hasTypeType")
     ss_no_row en t       after add, nf0 found no row of en for t (CQL
                          would store -1; this cannot happen with a
                          decider that answers "equal" on a term and
                          itself, and is reported, not hidden) *)
  Inductive sat_stop : Type :=
  | ss_out_of_steps
  | ss_refused (why : decide_reason)
  | ss_undecided (lhs rhs : tm) (why : decide_reason)
  | ss_variable (e : ceq)
  | ss_no_row (en : En) (t : tm).

  (* A computation that gives an A or stops with a reason. *)
  Inductive sat_run (A : Type) : Type :=
  | run_ok (a : A)
  | run_stop (why : sat_stop).

  Arguments run_ok {A} a.
  Arguments run_stop {A} why.

  (* ---------------------------------------------------------------- *)
  (* The equations the entity-side decider is built from.              *)
  (* CQL: the collage `zzz` of InitialAlgebra's main constructor.      *)
  (* ---------------------------------------------------------------- *)

  (* CQL: Term.hasTypeType. A generator: false. An external value, a
     labelled null, a typeside symbol, an attribute: true. A foreign key:
     the answer for its argument. A variable: CQL throws (None). *)
  Fixpoint has_type_type (t : tm) : option bool :=
    match t with
    | t_obj _ _ => Some true
    | t_sk _ => Some true
    | t_gen _ => Some false
    | t_sym _ _ => Some true
    | t_fk _ arg => has_type_type arg
    | t_att _ _ => Some true
    | t_var _ => None
    end.

  (* CQL: !schema.type(eq.first, eq.second).left, the left side of a
     schema equation, in the context (x: entity), has an entity as its
     sort. For a schema term whose sort is defined in that context this
     holds exactly when it is the variable or a foreign key applied to a
     term. *)
  Definition sch_side_is_entity (t : sch_term V Ty Sym Fk Att Obj) : bool :=
    match t with
    | t_var _ => true
    | t_fk _ _ => true
    | _ => false
    end.

  (* The schema equations kept, as collage equations in the context
     (x: entity). CQL: the loop over schema.eqs. *)
  Definition en_eqs_of_sch (sc : sch) : list ceq :=
    map sch_eq_to_col
        (filter (fun e => sch_side_is_entity (sch_eq_lhs e)) (sch_eqs sc)).

  (* The collage equations kept, in order: those with the empty context
     whose left side does not have type type. CQL: the loop over
     col.eqs(); the first variable met stops the work. *)
  Fixpoint en_eqs_of_col (es : list ceq) : sat_run (list ceq) :=
    match es with
    | [] => run_ok []
    | e :: es' =>
        match ceq_ctx e with
        | _ :: _ => en_eqs_of_col es'
        | [] =>
            match has_type_type (ceq_lhs e) with
            | None => run_stop (ss_variable e)
            | Some true => en_eqs_of_col es'
            | Some false =>
                match en_eqs_of_col es' with
                | run_ok r => run_ok (e :: r)
                | run_stop w => run_stop w
                end
            end
        end
    end.

  (* The collage `zzz`: the schema's entities and foreign keys, the
     generators of C, and the kept equations, schema equations first.
     No types, typeside symbols, attributes or labelled nulls. *)
  Definition sat_en_collage (sc : sch) (C : col) : sat_run col :=
    match en_eqs_of_col (col_eqs C) with
    | run_stop w => run_stop w
    | run_ok es =>
        run_ok (Build_collage (Build_base_sig [] []) (sch_ens sc) []
                              (sch_fks sc) (col_gens C) []
                              (en_eqs_of_sch sc ++ es))
    end.

  (* ---------------------------------------------------------------- *)
  (* The state of the loop.  CQL: the fields ens, reprs, fks, nfs,     *)
  (* fresh of InitialAlgebra, and the steps left.                      *)
  (* ---------------------------------------------------------------- *)

  (* st_rows   row id |-> (entity, representative), in the order the
               rows were made        (CQL: ens and reprs)
     st_fks    row id |-> (foreign key |-> row id)   (CQL: fks)
     st_nfs    term |-> row id, every term whose row is known
                                     (CQL: nfs)
     st_fresh  the next row id       (CQL: fresh)
     st_steps  calls of add still allowed *)
  Record sat_state : Type := mk_sat_state {
    st_rows  : list (nat * (En * tm));
    st_fks   : list (nat * list (Fk * nat));
    st_nfs   : list (tm * nat);
    st_fresh : nat;
    st_steps : nat
  }.

  (* Are two terms the same term built from generators and foreign
     keys? Saturation only ever looks up such terms (CQL: the key
     equality of nfs, Term.equals). Any other term is never the same. *)
  Fixpoint ent_term_eqb (t u : tm) : bool :=
    match t, u with
    | t_gen g, t_gen h => if Gen_eq_dec g h then true else false
    | t_fk k t', t_fk l u' =>
        if Fk_eq_dec k l then ent_term_eqb t' u' else false
    | _, _ => false
    end.

  (* CQL: nfs.get(term). *)
  Fixpoint nfs_lookup (t : tm) (l : list (tm * nat)) : option nat :=
    match l with
    | [] => None
    | (u, x) :: l' => if ent_term_eqb t u then Some x else nfs_lookup t l'
    end.

  (* The rows of entity en, with their representatives, oldest first.
     CQL: ens.get(en) (iterated) with repr. *)
  Definition rows_of (rows : list (nat * (En * tm))) (en : En)
      : list (nat * tm) :=
    map (fun r => (fst r, snd (snd r)))
        (filter (fun r => if En_eq_dec (fst (snd r)) en then true else false)
                rows).

  (* The foreign keys out of en, each with its target entity, in the
     order of the schema's foreign keys.  CQL: schema().fksFrom(en),
     with schema().fks.get(fk).second. *)
  Definition fks_from (sc : sch) (en : En) : list (Fk * En) :=
    map (fun p => (fst p, snd (snd p)))
        (filter (fun p => if En_eq_dec (fst (snd p)) en then true else false)
                (first_keys Fk_eq_dec (sch_fks sc))).

  (* CQL: nf0(en, term). The known row of the term if there is one;
     else ask the decider, term against each row of en in turn, and
     remember the first row it is equal to. "Not equal" goes on to the
     next row; "did not decide" stops the work. None: no row. *)
  Definition nf0 (q : qfn) (st : sat_state) (en : En) (t : tm)
      : sat_run (sat_state * option nat) :=
    match nfs_lookup t (st_nfs st) with
    | Some x => run_ok (st, Some x)
    | None =>
        let fix scan (rs : list (nat * tm)) : sat_run (option nat) :=
          match rs with
          | [] => run_ok None
          | (x, r) :: rs' =>
              match q [] t r with
              | d_equal => run_ok (Some x)
              | d_not_equal => scan rs'
              | d_undecided why => run_stop (ss_undecided t r why)
              end
          end in
        match scan (rows_of (st_rows st) en) with
        | run_stop w => run_stop w
        | run_ok None => run_ok (st, None)
        | run_ok (Some x) =>
            run_ok (mk_sat_state (st_rows st) (st_fks st)
                                 (st_nfs st ++ [(t, x)])
                                 (st_fresh st) (st_steps st), Some x)
        end
    end.

  (* CQL: add(en, term). One step. If the term has a row, nothing
     changes (false). Otherwise it becomes the representative of a new
     row of en, and at once, for each foreign key fk out of en, the term
     fk(term) is added in its target entity and the row it lands in is
     recorded as fk of the new row (true).
     The structural bound n is the step limit again: every call deeper
     down has used a step, so n never runs out before st_steps does. *)
  Fixpoint add (q : qfn) (sc : sch) (n : nat) (st : sat_state) (en : En)
      (t : tm) {struct n} : sat_run (sat_state * bool) :=
    match n with
    | O => run_stop ss_out_of_steps
    | S n' =>
        match st_steps st with
        | O => run_stop ss_out_of_steps
        | S k =>
            let st := mk_sat_state (st_rows st) (st_fks st) (st_nfs st)
                                   (st_fresh st) k in
            match nf0 q st en t with
            | run_stop w => run_stop w
            | run_ok (st, Some _) => run_ok (st, false)
            | run_ok (st, None) =>
                let x := st_fresh st in
                let st := mk_sat_state (st_rows st ++ [(x, (en, t))])
                                       (st_fks st)
                                       (st_nfs st ++ [(t, x)])
                                       (S x) (st_steps st) in
                let fix go (fs : list (Fk * En)) (st : sat_state)
                        (acc : list (Fk * nat))
                        : sat_run (sat_state * list (Fk * nat)) :=
                  match fs with
                  | [] => run_ok (st, rev acc)
                  | (fk, e) :: fs' =>
                      match add q sc n' st e (t_fk fk t) with
                      | run_stop w => run_stop w
                      | run_ok (st, _) =>
                          match nf0 q st e (t_fk fk t) with
                          | run_stop w => run_stop w
                          | run_ok (_, None) =>
                              run_stop (ss_no_row e (t_fk fk t))
                          | run_ok (st, Some y) => go fs' st ((fk, y) :: acc)
                          end
                      end
                  end in
                match go (fks_from sc en) st [] with
                | run_stop w => run_stop w
                | run_ok (st, m) =>
                    run_ok (mk_sat_state (st_rows st) (st_fks st ++ [(x, m)])
                                         (st_nfs st) (st_fresh st)
                                         (st_steps st), true)
                end
            end
        end
    end.

  (* CQL: saturate1(col). Add every generator of C, in order; then, for
     each foreign key fk: e1 -> e2 of the schema in order, add
     fk(representative) for each row of e1 present when that foreign
     key's turn starts. True when some add made a row. *)
  Definition saturate1 (q : qfn) (sc : sch) (C : col) (n : nat)
      (st : sat_state) : sat_run (sat_state * bool) :=
    let fix loop_gens (gs : list (Gen * En)) (st : sat_state) (ch : bool)
          : sat_run (sat_state * bool) :=
      match gs with
      | [] => run_ok (st, ch)
      | (g, en) :: gs' =>
          match add q sc n st en (t_gen g) with
          | run_stop w => run_stop w
          | run_ok (st, b) => loop_gens gs' st (orb ch b)
          end
      end in
    let fix loop_rows (fk : Fk) (e2 : En) (rs : list (nat * tm))
          (st : sat_state) (ch : bool) : sat_run (sat_state * bool) :=
      match rs with
      | [] => run_ok (st, ch)
      | (_, r) :: rs' =>
          match add q sc n st e2 (t_fk fk r) with
          | run_stop w => run_stop w
          | run_ok (st, b) => loop_rows fk e2 rs' st (orb ch b)
          end
      end in
    let fix loop_fks (fs : list (Fk * (En * En))) (st : sat_state) (ch : bool)
          : sat_run (sat_state * bool) :=
      match fs with
      | [] => run_ok (st, ch)
      | (fk, (e1, e2)) :: fs' =>
          match loop_rows fk e2 (rows_of (st_rows st) e1) st ch with
          | run_stop w => run_stop w
          | run_ok (st, ch) => loop_fks fs' st ch
          end
      end in
    match loop_gens (first_keys Gen_eq_dec (col_gens C)) st false with
    | run_stop w => run_stop w
    | run_ok (st, ch) => loop_fks (first_keys Fk_eq_dec (sch_fks sc)) st ch
    end.

  (* CQL: while (saturate1(col)); at most `rounds` passes. *)
  Fixpoint sat_loop (q : qfn) (sc : sch) (C : col) (n rounds : nat)
      (st : sat_state) : sat_run sat_state :=
    match rounds with
    | O => run_stop ss_out_of_steps
    | S r =>
        match saturate1 q sc C n st with
        | run_stop w => run_stop w
        | run_ok (st, true) => sat_loop q sc C n r st
        | run_ok (st, false) => run_ok st
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The tables.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* sat_rows  row id |-> (entity, representative), in the order made
     sat_fks   row id |-> (foreign key |-> row id)
     sat_nfs   every term whose row is known |-> its row id *)
  Record sat_tables : Type := mk_sat_tables {
    sat_rows : list (nat * (En * tm));
    sat_fks  : list (nat * list (Fk * nat));
    sat_nfs  : list (tm * nat)
  }.

  (* Saturation. One step limit `fuel`: it is given to the decider when
     it is built, and it bounds the number of calls of add. The decider
     is built from the entity-side collage (CQL:
     CqlProver.createInstance(ops, zzz, schema)), then the loop runs. *)
  Definition saturate
      (d : decider V Ty En Sym Fk Att Gen Sk Obj col)
      (fuel : nat) (sc : sch) (C : col) : sat_run sat_tables :=
    match sat_en_collage sc C with
    | run_stop w => run_stop w
    | run_ok Z =>
        match d fuel Z with
        | built_refused why => run_stop (ss_refused why)
        | built_ok q =>
            match sat_loop q sc C fuel (S fuel)
                           (mk_sat_state [] [] [] 0 fuel) with
            | run_stop w => run_stop w
            | run_ok st =>
                run_ok (mk_sat_tables (st_rows st) (st_fks st) (st_nfs st))
            end
        end
    end.

  (* Saturation of an instance presentation: its schema and its
     collage, as InstExpRaw.eval0 hands them to InitialAlgebra. *)
  Definition saturate_inst
      (d : decider V Ty En Sym Fk Att Gen Sk Obj col)
      (fuel : nat) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      : sat_run sat_tables :=
    saturate d fuel (inst_sch I) (inst_collage I).

  (* ---------------------------------------------------------------- *)
  (* Reading the tables.  CQL: the accessors of InitialAlgebra.        *)
  (* ---------------------------------------------------------------- *)

  (* The rows of en, oldest first.  CQL: en(en). *)
  Definition sat_en (T : sat_tables) (en : En) : list nat :=
    map fst (rows_of (sat_rows T) en).

  (* The number of rows of en.  CQL: size(en). *)
  Definition sat_size (T : sat_tables) (en : En) : nat :=
    length (sat_en T en).

  (* The representative of row x.  CQL: repr(en, x). *)
  Definition sat_repr (T : sat_tables) (x : nat) : option tm :=
    match key_lookup Nat.eq_dec x (sat_rows T) with
    | Some (_, t) => Some t
    | None => None
    end.

  (* The row that foreign key fk sends row x to.  CQL: fk(fk, x). *)
  Definition sat_fk (T : sat_tables) (fk : Fk) (x : nat) : option nat :=
    match key_lookup Nat.eq_dec x (sat_fks T) with
    | Some m => key_lookup Fk_eq_dec fk m
    | None => None
    end.

  (* The row of a term whose row is known.  CQL: nfs.get(term). *)
  Definition sat_row_of (T : sat_tables) (t : tm) : option nat :=
    nfs_lookup t (sat_nfs T).

  (* The row of generator g.  CQL: gen(gen). *)
  Definition sat_gen (T : sat_tables) (g : Gen) : option nat :=
    sat_row_of T (t_gen g).

End Saturate.

Arguments sat_stop V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments ss_out_of_steps {V Ty En Sym Fk Att Gen Sk Obj}.
Arguments ss_refused {V Ty En Sym Fk Att Gen Sk Obj} why.
Arguments ss_undecided {V Ty En Sym Fk Att Gen Sk Obj} lhs rhs why.
Arguments ss_variable {V Ty En Sym Fk Att Gen Sk Obj} e.
Arguments ss_no_row {V Ty En Sym Fk Att Gen Sk Obj} en t.
Arguments sat_run V Ty En Sym Fk Att Gen Sk Obj A : clear implicits.
Arguments run_ok {V Ty En Sym Fk Att Gen Sk Obj A} a.
Arguments run_stop {V Ty En Sym Fk Att Gen Sk Obj A} why.
Arguments has_type_type {V Ty Sym Fk Att Gen Sk Obj} t.
Arguments sch_side_is_entity {V Ty Sym Fk Att Obj} t.
Arguments en_eqs_of_sch {V Ty En Sym Fk Att Gen Sk Obj} sc.
Arguments en_eqs_of_col {V Ty En Sym Fk Att Gen Sk Obj} es.
Arguments sat_en_collage {V Ty En Sym Fk Att Gen Sk Obj} sc C.
Arguments sat_state V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments mk_sat_state {V Ty En Sym Fk Att Gen Sk Obj} _ _ _ _ _.
Arguments st_rows {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments st_fks {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments st_nfs {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments st_fresh {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments st_steps {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments ent_term_eqb {V Ty Sym Fk Att Gen Sk Obj} Fk_eq_dec Gen_eq_dec t u.
Arguments nfs_lookup {V Ty Sym Fk Att Gen Sk Obj} Fk_eq_dec Gen_eq_dec t l.
Arguments rows_of {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec rows en.
Arguments fks_from {V Ty En Sym Fk Att Obj} En_eq_dec Fk_eq_dec sc en.
Arguments nf0 {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec Fk_eq_dec Gen_eq_dec
  q st en t.
Arguments add {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec Fk_eq_dec Gen_eq_dec
  q sc n st en t.
Arguments saturate1 {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec Fk_eq_dec
  Gen_eq_dec q sc C n st.
Arguments sat_loop {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec Fk_eq_dec
  Gen_eq_dec q sc C n rounds st.
Arguments sat_tables V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments mk_sat_tables {V Ty En Sym Fk Att Gen Sk Obj} _ _ _.
Arguments sat_rows {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments sat_fks {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments sat_nfs {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments saturate {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec Fk_eq_dec
  Gen_eq_dec d fuel sc C.
Arguments saturate_inst {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec Fk_eq_dec
  Gen_eq_dec d fuel I.
Arguments sat_en {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec T en.
Arguments sat_size {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec T en.
Arguments sat_repr {V Ty En Sym Fk Att Gen Sk Obj} T x.
Arguments sat_fk {V Ty En Sym Fk Att Gen Sk Obj} Fk_eq_dec T fk x.
Arguments sat_row_of {V Ty En Sym Fk Att Gen Sk Obj} Fk_eq_dec Gen_eq_dec T t.
Arguments sat_gen {V Ty En Sym Fk Att Gen Sk Obj} Fk_eq_dec Gen_eq_dec T g.

(* ------------------------------------------------------------------ *)
(* Statements only; proofs in Proofs/base_saturate.v.                  *)
(* Each says something saturation has established when it hands back  *)
(* tables, or how it stops.                                            *)
(* ------------------------------------------------------------------ *)

(* A decider that refuses to be built stops saturation with its reason:
   no tables. *)
Definition saturate_build_refused : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (sc : schema V Ty En Sym Fk Att Obj)
         (C : collage V Ty En Sym Fk Att Gen Sk Obj)
         (Z : collage V Ty En Sym Fk Att Gen Sk Obj) (why : decide_reason),
    sat_en_collage sc C = run_ok Z ->
    d fuel Z = built_refused why ->
    saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C
    = run_stop (ss_refused why).

(* Two rows of one entity are different classes: the decider said "not
   equal" to the younger representative against the older one. *)
Definition saturate_rows_not_equal : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (sc : schema V Ty En Sym Fk Att Obj)
         (C : collage V Ty En Sym Fk Att Gen Sk Obj)
         (Z : collage V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (x y : nat) (en : En) (tx ty : term V Ty Sym Fk Att Gen Sk Obj),
    sat_en_collage sc C = run_ok Z ->
    d fuel Z = built_ok q ->
    saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
    In (x, (en, tx)) (sat_rows T) ->
    In (y, (en, ty)) (sat_rows T) ->
    x < y ->
    q [] ty tx = d_not_equal.

(* Every term whose row is known is that row's representative, or the
   decider said "equal" to it against the representative. *)
Definition saturate_nfs_established : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (sc : schema V Ty En Sym Fk Att Obj)
         (C : collage V Ty En Sym Fk Att Gen Sk Obj)
         (Z : collage V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (t : term V Ty Sym Fk Att Gen Sk Obj) (x : nat),
    sat_en_collage sc C = run_ok Z ->
    d fuel Z = built_ok q ->
    saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
    In (t, x) (sat_nfs T) ->
    exists en tx,
      In (x, (en, tx)) (sat_rows T) /\ (t = tx \/ q [] t tx = d_equal).

(* Each foreign key fk: en -> e2 of the schema is defined on every row
   of en, and lands in a row of e2. *)
Definition saturate_fk_total : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (sc : schema V Ty En Sym Fk Att Obj)
         (C : collage V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (x : nat) (en e2 : En) (tx : term V Ty Sym Fk Att Gen Sk Obj)
         (fk : Fk),
    saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
    In (x, (en, tx)) (sat_rows T) ->
    In (fk, (en, e2)) (first_keys Fk_eq_dec (sch_fks sc)) ->
    exists y ty,
      sat_fk Fk_eq_dec T fk x = Some y /\ In (y, (e2, ty)) (sat_rows T).

(* Every generator of C has a row of its entity. *)
Definition saturate_gens_have_rows : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (sc : schema V Ty En Sym Fk Att Obj)
         (C : collage V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (g : Gen) (en : En),
    saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
    In (g, en) (first_keys Gen_eq_dec (col_gens C)) ->
    exists x tg,
      sat_gen Fk_eq_dec Gen_eq_dec T g = Some x /\ In (x, (en, tg)) (sat_rows T).
