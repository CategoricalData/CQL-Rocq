(* Piece base-schema-read: reading the entities, foreign keys and
   attributes of a schema literal
     schema S = literal: T { entity E foreign_keys... attributes...
                              entities...  foreign_keys...
                              attributes... }
   into the schema record of base_schema.v, as CQL's SchExpRaw
   constructor and SchExpRaw.eval0 do.
     1. The long form and the short form are joined, long form first
        (SchExpRaw.whee).
     2. Entities: each name once, in order of first occurrence
        (LocStr.set1, a LinkedHashSet).
     3. Foreign-key and attribute lines (name, source, target): each
        line once, identical repeats dropped, in order of first
        occurrence (LocStr.set2, a LinkedHashSet of Pairs).
     4. Each line becomes a key (source entity, name) (Fk.Fk / Att.Att).
        Two foreign-key lines with the same key refuse the literal
        (conv1: "Duplicate column on same table"); two attribute lines
        with the same key and different values refuse it (conv2 through
        NiceMap.put: "Conflict on...").
   Not here: imports, the equations (path_equations,
   observation_equations: they are passed in already read), options,
   the parser, and the checks on the record (base-schema-check).*)

From Stdlib Require Import List.
Import ListNotations.
Local Open Scope bool_scope.
From CqlCoq Require Import Spec.base_typeside Spec.base_schema.

(* ------------------------------------------------------------------ *)
(* Answers that can fail.                                              *)
(* ------------------------------------------------------------------ *)

(* Why a schema literal is refused. N: the names of the text. *)
Inductive sr_err (N : Type) : Type :=
| sr_dup_fk (src name : N)
    (* two foreign-key lines name `name` on entity `src` with different
       targets. CQL conv1: "Duplicate column on same table: name on src" *)
| sr_att_conflict (src name : N) (was now : N * N).
    (* two attribute lines name `name` on entity `src`; the first gives
       (src, type) = was, a later one now, and was <> now.
       CQL NiceMap.put: "Conflict on name, was (was) now is (now)" *)

Arguments sr_dup_fk {N} src name.
Arguments sr_att_conflict {N} src name was now.

(* An answer a, or the reason for refusing. *)
Inductive sr_res (N A : Type) : Type :=
| sr_ok (a : A)
| sr_bad (why : sr_err N).

Arguments sr_ok {N A} a.
Arguments sr_bad {N A} why.

Section Read.

  (* N    names: entities, types, foreign keys, attributes as written
          (CQL: String).
     V Sym Obj  the variables, symbols and external values of the
          typeside. LEFT OPEN: this reader does not look at them. *)
  Variables N V Sym Obj : Type.
  Variable N_eq_dec : forall x y : N, {x = y} + {x <> y}.

  Definition sr_eqb (x y : N) : bool :=
    if N_eq_dec x y then true else false.

  Definition sr_pair_eqb (x y : N * N) : bool :=
    sr_eqb (fst x) (fst y) && sr_eqb (snd x) (snd y).

  (* (name, (source, target)): CQL Pair<String, Pair<String, String>>
     compared with Pair.equals. *)
  Definition sr_line_eqb (x y : N * (N * N)) : bool :=
    sr_eqb (fst x) (fst y) && sr_pair_eqb (snd x) (snd y).

  (* Keep the first occurrence of each element, in order: what a
     LinkedHashSet built by repeated add holds. *)
  Definition sr_dedup {A : Type} (eqb : A -> A -> bool) (l : list A)
    : list A :=
    (fix go (seen l : list A) : list A :=
       match l with
       | [] => []
       | x :: l' =>
           if existsb (eqb x) seen then go seen l' else x :: go (x :: seen) l'
       end) [] l.

  (* ---------------------------------------------------------------- *)
  (* The raw literal: what the parser hands to the SchExpRaw           *)
  (* constructor, without source positions.                            *)
  (* ---------------------------------------------------------------- *)

  (* rs_ts     the typeside, already evaluated        (CQL: typeSide.eval)
     rs_simpl  the short-form blocks `entity E foreign_keys f g: B
               attributes a: t`, in order: (E, (fks, atts)), each
               foreign key as (name, target entity), each attribute as
               (name, target type), one entry per name. (CQL: ensSimpl)
     rs_ens    the names after `entities`, in order    (CQL: ens)
     rs_fks    the lines after `foreign_keys`, one entry per name:
               (name, (source, target))                (CQL: fks)
     rs_atts   the lines after `attributes`, one entry per name:
               (name, (source, type))                  (CQL: atts) *)
  Record raw_sch : Type := Build_raw_sch {
    rs_ts    : typeside V N Sym Obj;
    rs_simpl : list (N * (list (N * N) * list (N * N)));
    rs_ens   : list N;
    rs_fks   : list (N * (N * N));
    rs_atts  : list (N * (N * N))
  }.

  (* SchExpRaw.whee: the long form, then the short form. *)
  Definition all_ens (R : raw_sch) : list N :=
    rs_ens R ++ map fst (rs_simpl R).

  Definition all_fks (R : raw_sch) : list (N * (N * N)) :=
    rs_fks R ++
    flat_map (fun b => map (fun p => (fst p, (fst b, snd p))) (fst (snd b)))
             (rs_simpl R).

  Definition all_atts (R : raw_sch) : list (N * (N * N)) :=
    rs_atts R ++
    flat_map (fun b => map (fun p => (fst p, (fst b, snd p))) (snd (snd b)))
             (rs_simpl R).

  (* LocStr.set1 and LocStr.set2. *)
  Definition ens_set (R : raw_sch) : list N := sr_dedup sr_eqb (all_ens R).
  Definition fks_set (R : raw_sch) : list (N * (N * N)) :=
    sr_dedup sr_line_eqb (all_fks R).
  Definition atts_set (R : raw_sch) : list (N * (N * N)) :=
    sr_dedup sr_line_eqb (all_atts R).

  (* ---------------------------------------------------------------- *)
  (* From lines to keys: conv1 and conv2.                              *)
  (* ---------------------------------------------------------------- *)

  (* The value of key k in l, the first entry for it. *)
  Fixpoint sr_lookup (l : list ((N * N) * (N * N))) (k : N * N)
    : option (N * N) :=
    match l with
    | [] => None
    | (k', v) :: l' => if sr_pair_eqb k k' then Some v else sr_lookup l' k
    end.

  (* conv1: each line (name, (src, tgt)) becomes key (src, name) with
     value (src, tgt), in order; a key met a second time refuses. *)
  Fixpoint conv_fks (seen : list (N * N)) (l : list (N * (N * N)))
    : sr_res N (list ((N * N) * (N * N))) :=
    match l with
    | [] => sr_ok []
    | (n, (s, t)) :: l' =>
        if existsb (sr_pair_eqb (s, n)) seen then sr_bad (sr_dup_fk s n)
        else match conv_fks ((s, n) :: seen) l' with
             | sr_ok r => sr_ok (((s, n), (s, t)) :: r)
             | sr_bad e => sr_bad e
             end
    end.

  (* conv2 through NiceMap.put: each line (name, (src, ty)) becomes key
     (src, name) with value (src, ty), in order. A key already present
     with a different value refuses; with the same value nothing
     changes (a LinkedHashMap keeps the key where it first came).
     `done` holds the entries put so far, newest first. *)
  Fixpoint conv_atts (done : list ((N * N) * (N * N)))
                     (l : list (N * (N * N)))
    : sr_res N (list ((N * N) * (N * N))) :=
    match l with
    | [] => sr_ok (rev done)
    | (n, (s, t)) :: l' =>
        match sr_lookup done (s, n) with
        | Some old =>
            if sr_pair_eqb old (s, t) then conv_atts done l'
            else sr_bad (sr_att_conflict s n old (s, t))
        | None => conv_atts (((s, n), (s, t)) :: done) l'
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The reader.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* The schema it reads: entities N, types N, foreign keys and
     attributes (source entity, name), as CQL's Fk.Fk(en, str) and
     Att.Att(en, str). *)
  Definition rschema : Type :=
    schema V N N Sym (N * N) (N * N) Obj.

  (* The entities, foreign keys and attributes, in eval0's order:
     entities, then conv1 (foreign keys), then conv2 (attributes). *)
  Definition sch_read_decls (R : raw_sch)
    : sr_res N (list N * list ((N * N) * (N * N))
                       * list ((N * N) * (N * N))) :=
    match conv_fks [] (fks_set R) with
    | sr_bad e => sr_bad e
    | sr_ok fks =>
        match conv_atts [] (atts_set R) with
        | sr_bad e => sr_bad e
        | sr_ok atts => sr_ok (ens_set R, fks, atts)
        end
    end.

  (* The schema record: the typeside, the three lists, and the
     equations eqs, read elsewhere and passed in unchanged. *)
  Definition sch_read (R : raw_sch) (eqs : list (sch_eq V N N Sym (N * N)
                                                       (N * N) Obj))
    : sr_res N rschema :=
    match sch_read_decls R with
    | sr_bad e => sr_bad e
    | sr_ok (ens, fks, atts) =>
        sr_ok (Build_schema (rs_ts R) ens fks atts eqs)
    end.

End Read.

Arguments sr_eqb {N} N_eq_dec x y.
Arguments sr_pair_eqb {N} N_eq_dec x y.
Arguments sr_line_eqb {N} N_eq_dec x y.
Arguments sr_dedup {A} eqb l.
Arguments raw_sch N V Sym Obj : clear implicits.
Arguments Build_raw_sch {N V Sym Obj} _ _ _ _ _.
Arguments rs_ts {N V Sym Obj} _.
Arguments rs_simpl {N V Sym Obj} _.
Arguments rs_ens {N V Sym Obj} _.
Arguments rs_fks {N V Sym Obj} _.
Arguments rs_atts {N V Sym Obj} _.
Arguments all_ens {N V Sym Obj} _.
Arguments all_fks {N V Sym Obj} _.
Arguments all_atts {N V Sym Obj} _.
Arguments ens_set {N V Sym Obj} N_eq_dec _.
Arguments fks_set {N V Sym Obj} N_eq_dec _.
Arguments atts_set {N V Sym Obj} N_eq_dec _.
Arguments sr_lookup {N} N_eq_dec l k.
Arguments conv_fks {N} N_eq_dec seen l.
Arguments conv_atts {N} N_eq_dec done l.
Arguments rschema N V Sym Obj : clear implicits.
Arguments sch_read_decls {N V Sym Obj} N_eq_dec R.
Arguments sch_read {N V Sym Obj} N_eq_dec R eqs.

(* ------------------------------------------------------------------ *)
(* What the reader gives, as propositions (proved elsewhere).          *)
(* ------------------------------------------------------------------ *)

(* When the literal is read, the entities are the written ones, each
   once: the paper's set G_0. *)
Definition sch_read_ens_set : Prop :=
  forall (N V Sym Obj : Type) (N_eq_dec : forall x y : N, {x = y} + {x <> y})
         (R : raw_sch N V Sym Obj) eqs (S : rschema N V Sym Obj),
    sch_read N_eq_dec R eqs = sr_ok S ->
    NoDup (sch_ens S) /\
    (forall e, In e (sch_ens S) <-> In e (all_ens R)).

(* When the literal is read, each foreign key and attribute is one key
   (source, name), given once, and its entries are exactly the written
   lines: the paper's sets G_1 and Upsilon with dom and cod. *)
Definition sch_read_fks_atts_set : Prop :=
  forall (N V Sym Obj : Type) (N_eq_dec : forall x y : N, {x = y} + {x <> y})
         (R : raw_sch N V Sym Obj) eqs (S : rschema N V Sym Obj),
    sch_read N_eq_dec R eqs = sr_ok S ->
    NoDup (map fst (sch_fks S)) /\
    NoDup (map fst (sch_atts S)) /\
    (forall n s t, In ((s, n), (s, t)) (sch_fks S) <-> In (n, (s, t)) (all_fks R)) /\
    (forall k v, In (k, v) (sch_fks S) -> fst k = fst v) /\
    (forall n s t, In ((s, n), (s, t)) (sch_atts S) <-> In (n, (s, t)) (all_atts R)) /\
    (forall k v, In (k, v) (sch_atts S) -> fst k = fst v) /\
    sch_ts S = rs_ts R /\ sch_eqs S = eqs.

(* The literal is refused exactly when one name on one source entity is
   written with two different targets, among the foreign keys or among
   the attributes. *)
Definition sch_read_refuses : Prop :=
  forall (N V Sym Obj : Type) (N_eq_dec : forall x y : N, {x = y} + {x <> y})
         (R : raw_sch N V Sym Obj) eqs,
    (exists e, sch_read N_eq_dec R eqs = sr_bad e) <->
    (exists n s t1 t2, t1 <> t2 /\
       ((In (n, (s, t1)) (all_fks R) /\ In (n, (s, t2)) (all_fks R)) \/
        (In (n, (s, t1)) (all_atts R) /\ In (n, (s, t2)) (all_atts R)))).
