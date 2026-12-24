(* Piece pi-coquery: toCoQuery F, the query CQL builds from a mapping
   F: S -> T (CQL: QueryExpDeltaCoEval.eval0). The query goes from S to
   T: its source schema is F's source, its target schema F's target.
   For each entity e of T, in T's order:
     - y(e), the representable instance on T (one generator of entity e,
       saturated), and J = Delta_F(y(e)), an instance on S;
     - FROM: one entity-sorted variable gen_n per row of J, numbered from
       1000 in J's row order (CQL: intifyX(1000), "gen" + n); then one
       type-sorted variable sk_m per labelled null of J's type algebra,
       m counted across all entities of T (CQL: skidx, "sk" + m);
     - for each labelled null p: a search, for a fixed number of rounds,
       among the closed terms over J built from J's rows, S's foreign
       keys and attributes and the typeside's symbols, for one J's
       decider says equals p; if one is found, the WHERE equation
       sk_m = (that term), and p is read as that term; if none, p is read
       as sk_m;
     - WHERE: then J's equations, rows renamed to their gen variables and
       nulls read as above, each kept unless both sides are the same.
   For each foreign key fk: e1 -> e2 of T: the images of the FROM
   variables of the block of e2 in the block of e1, through the transform
   y(e2) -> y(e1) sending the generator v to fk(v), pushed through Delta.
   For each attribute att: e -> ty of T: att(v) in y(e), read through J
   and with nulls read as above.
   Every lookup that can fail, every decider question not decided, and
   every place CQL throws gives an error value. The term search runs a
   given number of rounds; saturation takes its step limit.
   Not here: removing redundant variables (query_remove_redundancy,
   piece eval-query-redundancy); the checks CQL runs on y(e), J, the
   transforms and the Query (validate, validateMore, consistency);
   options; evaluating or co-evaluating the query; pi itself; that
   evaluating it is pi; external (Java) functions (js.reduce).
   Sources: CQL QueryExpDeltaCoEval, Algebra, Instance, Transform,
   LiteralTransform, DeltaTransform, CqlOptions; paper Section 8 Pi as
   Gamma of the conjoint.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_term_type Spec.pi_repr Spec.delta_inst
  Spec.rel_query.
From CqlCoq Require Spec.base_sig Spec.base_typeside
  Spec.base_typeside_check.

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
(* The generator of y(e).                                              *)
(* ------------------------------------------------------------------ *)

(* y(e) has one generator, CQL's "v"; here its name is tt. It has no
   labelled nulls of its own: their type is Empty_set (CQL: Void). *)
Definition cq_unit_eq_dec (x y : unit) : {x = y} + {x <> y} :=
  match x as a, y as b return {a = b} + {a <> b} with
  | tt, tt => left eq_refl
  end.

(* CQL's option toCoQuery_max_term_size: its default, the only value
   the construction can ever read (CqlOptions: `-> 3`; any value given
   fails to parse or to cast). *)
Definition cq_max_term_size : nat := 3.

(* The elements of l whose key has not appeared earlier in l: each key
   once, at its first occurrence, in list order. CQL keeps the target
   schema's entities, foreign keys and attributes, and the query's
   blocks and clauses, in hash maps and sets keyed by name, so each name
   has one entry there. *)
Fixpoint cq_first_go {A K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (key : A -> K) (seen : list K) (l : list A) : list A :=
  match l with
  | [] => []
  | a :: l' =>
      if existsb (fun k => if K_eq_dec (key a) k then true else false) seen
      then cq_first_go K_eq_dec key seen l'
      else a :: cq_first_go K_eq_dec key (key a :: seen) l'
  end.

Definition cq_first_by {A K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (key : A -> K) (l : list A) : list A :=
  cq_first_go K_eq_dec key [] l.

Section PiCoquery.

  (* The ten types of the mapping F: S -> T (base_mapping.v):
       V     names of variables; also the names of FROM variables
                                                  (CQL: String)
       Ty    types of the typeside, shared        (CQL: Ty)
       Sym   typeside function symbols, shared    (CQL: Sym)
       En1, Fk1, Att1   entities, foreign keys, attributes of S
       En2, Fk2, Att2   entities, foreign keys, attributes of T
       Obj   external values. LEFT OPEN, as in base_term.v.
     The query built goes from S to T (rel_query.v): its source
     parameters are En1, Fk1, Att1, its target ones En2, Fk2, Att2. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.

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
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  (* The names of the FROM variables. CQL: the strings "gen" + n and
     "sk" + n. Here the caller gives the two naming functions. *)
  Variable gen_name : nat -> V.
  Variable sk_name  : nat -> V.

  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation sch1 := (schema V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation ycol := (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation decY := (decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj ycol).
  Local Abbreviation ytab := (sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation yalg := (talg V Ty Sym Empty_set Att2 Obj).
  Local Abbreviation ygen := (talg_gen Empty_set Att2).
  Local Abbreviation ttm := (talg_term V Ty Sym Empty_set Att2 Obj).
  Local Abbreviation ytm := (term V Ty Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation row := (delta_row En1).
  Local Abbreviation dout := (delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj).
  Local Abbreviation dstop :=
    (delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation jtm := (term V Ty Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation stm := (term V Ty Sym Fk1 Att1 row Empty_set Obj).
  Local Abbreviation jq := (question_fn V Ty En1 Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation yq := (question_fn V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation srt := (Ty + En1)%type.
  Local Abbreviation qtm := (q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation qeq := (q_eq V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation qblk := (q_block V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation qfk := (q_fk V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation qry := (query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).

  (* ---------------------------------------------------------------- *)
  (* Why there is no query.                                            *)
  (* ---------------------------------------------------------------- *)

  (* cqs_repr e w          y(e) has no tables: saturation stopped, or e
                           is not an entity of T (pi_repr.v)
     cqs_talg e w          y(e)'s type algebra could not be built
     cqs_refused e w       y(e)'s decider refused to be built on y(e)'s
                           collage (CQL: initial.dp(), called when y is
                           constructed, throws)
     cqs_delta e w         Delta_F(y(e)) could not be built
     cqs_undecided e p s w J's decider did not decide whether the null
                           p equals the search term s (CQL: J.dp().eq
                           throws)
     cqs_no_number r       r is not a row of the J it is read in, so it
                           has no gen number (CQL: the Trove map gives
                           its no-entry value, a made-up number)
     cqs_no_null p         a null p with no reading in its block (CQL:
                           replace leaves Term.Sk(p), of the wrong type)
     cqs_no_block e        e, an end of a foreign key or the entity of an
                           attribute of T, is not an entity of T, so has
                           no block (CQL: ys.get / ens.get give null)
     cqs_fk_no_repr k x    row x of y(e2) has no representative (fk k)
     cqs_fk_bad_repr k t   a representative t of y(e2) is not built
                           from the generator and foreign keys (CQL:
                           trans0, "Anomaly: please report")
     cqs_fk_no_row k t     the term t over y(e1) has no row there
     cqs_fk_delta k w      J's reprT / y(e1)'s intoY stopped (fk k)
     cqs_no_att_mapping k p  the null p of y(e1) has no sk number (CQL:
                           "No attribute mapping for...")
     cqs_att_delta a w     y(e)'s intoY or J's reprT stopped (att a) *)
  Inductive cq_stop : Type :=
  | cqs_repr (e : En2) (w : repr_stop V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
  | cqs_talg (e : En2) (w : talg_stop V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
  | cqs_refused (e : En2) (w : decide_reason)
  | cqs_delta (e : En2) (w : dstop)
  | cqs_undecided (e : En2) (p : ygen) (s : stm) (w : decide_reason)
  | cqs_no_number (r : row)
  | cqs_no_null (p : ygen)
  | cqs_no_block (e : En2)
  | cqs_fk_no_repr (k : Fk2) (x : nat)
  | cqs_fk_bad_repr (k : Fk2) (t : ytm)
  | cqs_fk_no_row (k : Fk2) (t : ytm)
  | cqs_fk_delta (k : Fk2) (w : dstop)
  | cqs_no_att_mapping (k : Fk2) (p : ygen)
  | cqs_att_delta (a : Att2) (w : dstop).

  (* A computation that gives an A or stops with a reason. *)
  Inductive cq_run (A : Type) : Type :=
  | cq_ok (a : A)
  | cq_fail (why : cq_stop).

  Arguments cq_ok {A} a.
  Arguments cq_fail {A} why.

  Definition cq_bind {A B : Type} (r : cq_run A) (f : A -> cq_run B)
      : cq_run B :=
    match r with
    | cq_ok a => f a
    | cq_fail w => cq_fail w
    end.

  Definition cq_of_option {A : Type} (o : option A) (w : cq_stop)
      : cq_run A :=
    match o with
    | Some a => cq_ok a
    | None => cq_fail w
    end.

  Definition cq_of_delta {A : Type}
      (r : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj A)
      (f : dstop -> cq_stop) : cq_run A :=
    match r with
    | dl_ok a => cq_ok a
    | dl_stop w => cq_fail (f w)
    end.

  Fixpoint cq_map {A B : Type} (f : A -> cq_run B) (l : list A)
      : cq_run (list B) :=
    match l with
    | [] => cq_ok []
    | a :: l' =>
        cq_bind (f a) (fun b =>
          cq_bind (cq_map f l') (fun bs => cq_ok (b :: bs)))
    end.

  (* ---------------------------------------------------------------- *)
  (* One entity of T: y(e), its type algebra, and J = Delta_F(y(e)).   *)
  (* ---------------------------------------------------------------- *)

  (* CQL: col = copy of F0.dst.collage() with gens().put(v, en2);
     initial = new InitialAlgebra(ops, F0.dst, col,...);
     y = new LiteralInstance(F0.dst, col.gens(), col.sks(),
     col.eqsAsPairs(), initial.dp(), initial,...);
     J = new DeltaInstance(F0, y).
     dY is y's decider (initial.dp()), fuel its step limit; the same
     decider saturates y (pi_repr.v). The decider on y's whole collage
     is built here, once, before J and before any search: initial.dp()
     is an argument of y's constructor, so Java calls it when y is
     built, whether or not a question is ever asked. A refusal to build
     stops the construction (cqs_refused). *)
  Definition cq_prep (dY : decY) (fuel : nat) (M : mp) (e : En2)
      : cq_run (ytab * yalg * dout * yq) :=
    let Y := @repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (map_dst M) tt e in
    match repr_tables En2_eq_dec Fk2_eq_dec cq_unit_eq_dec dY fuel
            (map_dst M) tt e with
    | rr_stop w => cq_fail (cqs_repr e w)
    | rr_ok YT =>
        match talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                Att2_eq_dec cq_unit_eq_dec empty_set_eq_dec Obj_eq_dec
                (map_dst M) (inst_collage Y) YT with
        | ta_stop w => cq_fail (cqs_talg e w)
        | ta_ok YA =>
            match dY fuel (inst_collage Y) with
            | built_refused w => cq_fail (cqs_refused e w)
            | built_ok qY =>
                match delta_inst _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
                        Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                        Fk2_eq_dec Att2_eq_dec cq_unit_eq_dec empty_set_eq_dec
                        Obj_eq_dec M YT YA with
                | dl_stop w => cq_fail (cqs_delta e w)
                | dl_ok DO => cq_ok (YT, YA, DO, qY)
                end
            end
        end
    end.

  (* J's decider: a question over S goes to y(e)'s built decider qY
     through Delta (CQL: DeltaInstance.dp(), delta_question of
     delta_inst.v). *)
  Definition cq_question (M : mp) (YT : ytab) (qY : yq) : jq :=
    delta_question _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Fk1_eq_dec Att1_eq_dec
      M YT qY.

  (* ---------------------------------------------------------------- *)
  (* Numbers.                                                          *)
  (* ---------------------------------------------------------------- *)

  (* Each element of l with its number, counting from n. *)
  Definition cq_numbered {A : Type} (n : nat) (l : list A) : list (nat * A) :=
    combine (seq n (length l)) l.

  (* The gen number of row r among the rows l of J: its position from
     1000 (CQL: intifyX(1000), the rows entity by entity in S's order
     and in J's order within an entity, which is the order of
     dlo_rows). *)
  Fixpoint cq_index_row (r : row) (l : list (row * En1)) (n : nat)
      : option nat :=
    match l with
    | [] => None
    | (r', _) :: l' =>
        if delta_row_eq_dec En1_eq_dec r r' then Some n
        else cq_index_row r l' (Datatypes.S n)
    end.

  Definition cq_row_number (rows : list (row * En1)) (r : row) : option nat :=
    cq_index_row r rows 1000.

  (* The sk number of null p among the nulls l of J, the first having
     number n0 (CQL: iso2.first.put(p, skidx)). *)
  Fixpoint cq_index_null (p : ygen) (l : list (ygen * Ty)) (n : nat)
      : option nat :=
    match l with
    | [] => None
    | (p', _) :: l' =>
        if talg_gen_eq_dec Att2_eq_dec empty_set_eq_dec p p' then Some n
        else cq_index_null p l' (Datatypes.S n)
    end.

  (* ---------------------------------------------------------------- *)
  (* The term search (CQL: applyAllSymbolsNotSk, getForTy, helper,     *)
  (* and the loop `outer`).                                            *)
  (* ---------------------------------------------------------------- *)

  (* A search term is a closed term over J with no labelled nulls,
     carried with its sort: inl ty a type, inr en an entity (CQL:
     Instance.type, Chc<Ty, En>, type on the left). *)

  Definition cq_srt_eqb (a b : srt) : bool :=
    match a, b with
    | inl x, inl y => if Ty_eq_dec x y then true else false
    | inr x, inr y => if En1_eq_dec x y then true else false
    | _, _ => false
    end.

  Definition cq_stm_eqb (t u : stm) : bool :=
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (delta_row_eq_dec En1_eq_dec) empty_set_eq_dec Obj_eq_dec t u.

  (* Adding to a set of terms: a term already there is not added again
     (CQL: THashSet.add, by term equality). *)
  Definition cq_add (l : list (stm * srt)) (x : stm * srt)
      : list (stm * srt) :=
    if existsb (fun y => cq_stm_eqb (fst x) (fst y)) l then l else l ++ [x].

  Definition cq_union (l m : list (stm * srt)) : list (stm * srt) :=
    fold_left cq_add m l.

  (* The terms of set of type ty.  CQL: getForTy(J, Chc.inLeft(t), set). *)
  Definition cq_for_ty (ty : Ty) (set : list (stm * srt)) : list stm :=
    map fst (filter (fun x => cq_srt_eqb (snd x) (inl ty)) set).

  (* Every argument list for the argument types tys, each argument from
     set of its type.  CQL: helper, `for (Ty t: pair.first)
     for (l: getForTy(...)) for (x: ret) z = x + [l]`. *)
  Definition cq_args (tys : list Ty) (set : list (stm * srt))
      : list (list stm) :=
    fold_left (fun ret ty =>
                 flat_map (fun l => map (fun x => x ++ [l]) ret)
                          (cq_for_ty ty set))
              tys [[]].

  (* One round: every row of J; every foreign key of S on every term of
     set of its source entity; every attribute of S on every term of set
     of its entity; every typeside symbol on every argument list from
     set.  CQL: applyAllSymbolsNotSk(J, set). *)
  Definition cq_apply_all (sc : sch1) (rows : list (row * En1))
      (set : list (stm * srt)) : list (stm * srt) :=
    cq_union []
      (map (fun r => (t_gen (fst r), inr (snd r))) rows
       ++ flat_map (fun k =>
            flat_map (fun x =>
              match snd x with
              | inr en =>
                  if En1_eq_dec en (fst (snd k))
                  then [(t_fk (fst k) (fst x), inr (snd (snd k)))] else []
              | inl _ => []
              end) set) (sch_fks sc)
       ++ flat_map (fun a =>
            flat_map (fun x =>
              match snd x with
              | inr en =>
                  if En1_eq_dec en (fst (snd a))
                  then [(t_att (fst a) (fst x), inl (snd (snd a)))] else []
              | inl _ => []
              end) set) (sch_atts sc)
       ++ flat_map (fun f =>
            map (fun args => (t_sym (fst f) args, inl (snd (snd f))))
                (cq_args (fst (snd f)) set))
            (Spec.base_sig.sig_syms
               (Spec.base_typeside.ts_sig (sch_ts sc)))).

  (* A search term read as a term over J (CQL: s.convert()). *)
  Fixpoint cq_conv (t : stm) : jtm :=
    match t with
    | t_var v => t_var v
    | t_sym f args => t_sym f (map cq_conv args)
    | t_att a x => t_att a (cq_conv x)
    | t_fk k x => t_fk k (cq_conv x)
    | t_gen r => t_gen r
    | t_sk s => match s with end
    | t_obj o ty => t_obj o ty
    end.

  (* Look through l, in order, for a term of type ty that J's decider q
     says equals the null p.  CQL: `for (s: set2) if (J.type(Sk p)
.equals(J.type(s))) if (J.dp().eq(null, Sk p, s))... break outer`. *)
  Fixpoint cq_find (e : En2) (q : jq) (p : ygen) (ty : Ty)
      (l : list (stm * srt)) : cq_run (option stm) :=
    match l with
    | [] => cq_ok None
    | (s, so) :: l' =>
        if cq_srt_eqb so (inl ty) then
          match q [] (t_sk p) (cq_conv s) with
          | d_equal => cq_ok (Some s)
          | d_not_equal => cq_find e q p ty l'
          | d_undecided w => cq_fail (cqs_undecided e p s w)
          end
        else cq_find e q p ty l'
    end.

  (* At most n rounds, set the terms of the rounds before.  CQL:
     `for (i = 0; i < max_term_size; i++) { set2 = applyAllSymbolsNotSk(J,
     set);...; set.addAll(set2); }`. *)
  Fixpoint cq_rounds (e : En2) (sc : sch1) (rows : list (row * En1))
      (q : jq) (p : ygen) (ty : Ty) (n : nat) (set : list (stm * srt))
      : cq_run (option stm) :=
    match n with
    | 0 => cq_ok None
    | Datatypes.S n' =>
        let set2 := cq_apply_all sc rows set in
        match cq_find e q p ty set2 with
        | cq_fail w => cq_fail w
        | cq_ok (Some s) => cq_ok (Some s)
        | cq_ok None => cq_rounds e sc rows q p ty n' (cq_union set set2)
        end
    end.

  (* The search for the null p of type ty, size rounds, starting from no
     terms (CQL: `set = new THashSet<>()`). *)
  Definition cq_search (e : En2) (sc : sch1) (rows : list (row * En1))
      (q : jq) (size : nat) (p : ygen) (ty : Ty) : cq_run (option stm) :=
    cq_rounds e sc rows q p ty size [].

  (* ---------------------------------------------------------------- *)
  (* Renaming into block terms.                                        *)
  (* ---------------------------------------------------------------- *)

  (* A found search term with each row r renamed gen_(number of r).
     CQL: s.mapGenSk(pp -> "gen" + iso.first.get(pp), Util.voidFn()). *)
  Fixpoint cq_found_term (rows : list (row * En1)) (t : stm) {struct t}
      : cq_run qtm :=
    match t with
    | t_var v => cq_ok (t_var v)
    | t_sym f args =>
        let fix go (ts : list stm) : cq_run (list qtm) :=
          match ts with
          | [] => cq_ok []
          | u :: us =>
              cq_bind (cq_found_term rows u) (fun u' =>
                cq_bind (go us) (fun us' => cq_ok (u' :: us')))
          end in
        cq_bind (go args) (fun args' => cq_ok (t_sym f args'))
    | t_att a x => cq_bind (cq_found_term rows x) (fun x' => cq_ok (t_att a x'))
    | t_fk k x => cq_bind (cq_found_term rows x) (fun x' => cq_ok (t_fk k x'))
    | t_gen r =>
        cq_bind (cq_of_option (cq_row_number rows r) (cqs_no_number r))
          (fun n => cq_ok (t_gen (gen_name n)))
    | t_sk s => match s with end
    | t_obj o ty => cq_ok (t_obj o ty)
    end.

  (* A term over J with each row renamed gen_(number), then each null p
     replaced by its reading in surj.  CQL: a.mapGen(genf) then
.replace(surjX), whose keys are the terms Term.Sk(p). *)
  Fixpoint cq_block_term (rows : list (row * En1)) (surj : list (ygen * qtm))
      (t : jtm) {struct t} : cq_run qtm :=
    match t with
    | t_var v => cq_ok (t_var v)
    | t_sym f args =>
        let fix go (ts : list jtm) : cq_run (list qtm) :=
          match ts with
          | [] => cq_ok []
          | u :: us =>
              cq_bind (cq_block_term rows surj u) (fun u' =>
                cq_bind (go us) (fun us' => cq_ok (u' :: us')))
          end in
        cq_bind (go args) (fun args' => cq_ok (t_sym f args'))
    | t_att a x => cq_bind (cq_block_term rows surj x) (fun x' => cq_ok (t_att a x'))
    | t_fk k x => cq_bind (cq_block_term rows surj x) (fun x' => cq_ok (t_fk k x'))
    | t_gen r =>
        cq_bind (cq_of_option (cq_row_number rows r) (cqs_no_number r))
          (fun n => cq_ok (t_gen (gen_name n)))
    | t_sk p =>
        cq_of_option
          (assoc_lookup (talg_gen_eq_dec Att2_eq_dec empty_set_eq_dec) p surj)
          (cqs_no_null p)
    | t_obj o ty => cq_ok (t_obj o ty)
    end.

  Definition cq_qtm_eqb (t u : qtm) : bool :=
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      V_eq_dec V_eq_dec Obj_eq_dec t u.

  (* ---------------------------------------------------------------- *)
  (* One block.                                                        *)
  (* ---------------------------------------------------------------- *)

  (* What one entity e of T hands on: e, y(e)'s tables and type
     algebra, J, the sk number of J's first null, the reading of each of
     J's nulls (CQL: surj.get(e)), and the block. *)
  Record cq_ent : Type := mk_cq_ent {
    ce_en    : En2;
    ce_ytab  : ytab;
    ce_yalg  : yalg;
    ce_delta : dout;
    ce_sk0   : nat;
    ce_surj  : list (ygen * qtm);
    ce_block : qblk
  }.

  (* The nulls of J, each with its type, in the order of J's type
     algebra (CQL: J.algebra().talg().sks). *)
  Definition cq_nulls (DO : dout) : list (ygen * Ty) := talg_sks (dlo_talg DO).

  (* The reading of the null p (number m) and its WHERE equations.
     Found u: p reads as u, and sk_m = u.  None: p reads as sk_m, no
     equation.  CQL lines 649-668. *)
  Definition cq_null_reading (rows : list (row * En1)) (m : nat) (p : ygen)
      (found : option stm) : cq_run ((ygen * qtm) * list qeq) :=
    match found with
    | None => cq_ok ((p, t_sk (sk_name m)), [])
    | Some s =>
        cq_bind (cq_found_term rows s) (fun u =>
          cq_ok ((p, u), [Build_inst_eq (t_sk (sk_name m)) u]))
    end.

  (* One of J's equations, renamed and read; dropped when both sides are
     then the same term.  CQL: `if (!tt.equals(ttA)) wh.add(...)`. *)
  Definition cq_where_eq (rows : list (row * En1)) (surj : list (ygen * qtm))
      (eq : inst_eq V Ty Sym Fk1 Att1 row ygen Obj) : cq_run (list qeq) :=
    cq_bind (cq_block_term rows surj (ieq_lhs eq)) (fun l =>
      cq_bind (cq_block_term rows surj (ieq_rhs eq)) (fun r =>
        cq_ok (if cq_qtm_eqb l r then [] else [Build_inst_eq l r]))).

  (* The block of entity e, its nulls numbered from sk0, each searched
     for size rounds.  FROM: the rows of J as gen_1000, gen_1001,...
     with their entities, then the nulls as sk_sk0,... with their
     types. WHERE: the search equations in the order of the nulls, then
     J's equations (CQL: J.eqs, the equations of dlo_pres). *)
  Definition cq_entity (size : nat) (dY : decY) (fuel : nat) (M : mp)
      (e : En2) (sk0 : nat) : cq_run cq_ent :=
    cq_bind (cq_prep dY fuel M e) (fun prep =>
      let '(YT, YA, DO, qY) := prep in
      let rows := dlo_rows DO in
      let q := cq_question M YT qY in
      let nulls := cq_numbered sk0 (cq_nulls DO) in
      cq_bind (cq_map (fun mp =>
                 let '(m, (p, ty)) := mp in
                 cq_bind (cq_search e (map_src M) rows q size p ty) (fun found =>
                   cq_null_reading rows m p found)) nulls) (fun reads =>
        let surj := map fst reads in
        let search_eqs := flat_map snd reads in
        cq_bind (cq_map (cq_where_eq rows surj) (inst_eqs (dlo_pres DO)))
          (fun jeqs =>
             let from :=
               map (fun kr => (gen_name (fst kr), inl (snd (snd kr))))
                   (cq_numbered 1000 rows)
               ++ map (fun mp => (sk_name (fst mp), inr (snd (snd mp)))) nulls in
             cq_ok (mk_cq_ent e YT YA DO sk0 surj
                      (Build_q_block from (search_eqs ++ List.concat jeqs)))))).

  (* Every entity of T in order, the sk numbers running on across
     entities (CQL: skidx, declared once before the loop). *)
  Fixpoint cq_entities (size : nat) (dY : decY) (fuel : nat) (M : mp)
      (l : list En2) (sk0 : nat) : cq_run (list cq_ent) :=
    match l with
    | [] => cq_ok []
    | e :: l' =>
        cq_bind (cq_entity size dY fuel M e sk0) (fun c =>
          cq_bind (cq_entities size dY fuel M l'
                     (sk0 + length (cq_nulls (ce_delta c)))) (fun cs =>
            cq_ok (c :: cs)))
    end.

  Fixpoint cq_ent_of (cs : list cq_ent) (e : En2) : option cq_ent :=
    match cs with
    | [] => None
    | c :: cs' => if En2_eq_dec e (ce_en c) then Some c else cq_ent_of cs' e
    end.

  (* ---------------------------------------------------------------- *)
  (* Foreign-key clauses.                                              *)
  (* ---------------------------------------------------------------- *)

  (* The transform y(e2) -> y(e1) of fk: e1 -> e2 on a representative
     of y(e2): the generator becomes fk(generator); foreign keys are
     kept; anything else is an error.  CQL: LiteralTransform with gens
     (a, b) -> Term.Fk(fk2, Term.Gen(v)), Transform.trans0. *)
  Fixpoint cq_shift0 (k : Fk2) (t : ytm) : cq_run ytm :=
    match t with
    | t_gen g => cq_ok (t_fk k (t_gen g))
    | t_fk k' x => cq_bind (cq_shift0 k x) (fun x' => cq_ok (t_fk k' x'))
    | _ => cq_fail (cqs_fk_bad_repr k t)
    end.

  (* The same transform on any term over y(e2).  CQL: Transform.trans;
     y(e2) has no labelled nulls (Util.abort is never reached). *)
  Fixpoint cq_shift (k : Fk2) (t : ytm) : ytm :=
    match t with
    | t_var v => t_var v
    | t_sym f args => t_sym f (map (cq_shift k) args)
    | t_att a x => t_att a (cq_shift k x)
    | t_fk k' x => t_fk k' (cq_shift k x)
    | t_gen g => t_fk k (t_gen g)
    | t_sk s => match s with end
    | t_obj o ty => t_obj o ty
    end.

  (* A term of y(e1)'s type algebra with each null renamed sk_(its
     number in the block of e1).  CQL: convert, then mapGenSk(genf,
     skf); skf throws "No attribute mapping for..." on a null with no
     number. *)
  Fixpoint cq_sk_rename (k : Fk2) (c1 : cq_ent) (y : ttm) {struct y}
      : cq_run qtm :=
    match y with
    | t_var v => cq_ok (t_var v)
    | t_sym f args =>
        let fix go (ts : list ttm) : cq_run (list qtm) :=
          match ts with
          | [] => cq_ok []
          | u :: us =>
              cq_bind (cq_sk_rename k c1 u) (fun u' =>
                cq_bind (go us) (fun us' => cq_ok (u' :: us')))
          end in
        cq_bind (go args) (fun args' => cq_ok (t_sym f args'))
    | t_sk p =>
        cq_bind (cq_of_option (cq_index_null p (cq_nulls (ce_delta c1)) (ce_sk0 c1))
                              (cqs_no_att_mapping k p))
          (fun m => cq_ok (t_sk (sk_name m)))
    | t_obj o ty => cq_ok (t_obj o ty)
    | t_att a _ => match a with end
    | t_fk f _ => match f with end
    | t_gen g => match g with end
    end.

  (* The image of the row (en1, x) of J at e2: the row of J at e1 that
     the Delta of the transform sends it to, as its gen variable.
     CQL: h.repr(x.first, x) = (en1, nf in y(e1) of trans0(repr of x in
     y(e2))), then h.dst().algebra().repr(...) = Gen, mapGen(genf). *)
  Definition cq_fk_gen (k : Fk2) (c1 c2 : cq_ent) (r : row) : cq_run qtm :=
    cq_bind (cq_of_option (sat_repr (ce_ytab c2) (snd r))
                          (cqs_fk_no_repr k (snd r))) (fun rep =>
    cq_bind (cq_shift0 k rep) (fun b =>
    cq_bind (cq_of_option (talg_nf Fk2_eq_dec cq_unit_eq_dec (ce_ytab c1) b)
                          (cqs_fk_no_row k b)) (fun x' =>
    let r' := (fst r, x') in
    cq_bind (cq_of_option (cq_row_number (dlo_rows (ce_delta c1)) r')
                          (cqs_no_number r')) (fun n =>
    cq_ok (t_gen (gen_name n)))))).

  (* The image of the null p of J at e2.  CQL: h.reprT(x): J's reprT of
     Sk p is Sk p; DeltaTransform's sks: y(e1).intoY(trans(y(e2).reprT
     (Sk p))); then mapGenSk(genf, skf). *)
  Definition cq_fk_sk (k : Fk2) (c1 c2 : cq_ent) (p : ygen) : cq_run qtm :=
    cq_bind (cq_of_delta
               (delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
                  (ce_ytab c2) (t_sk p))
               (cqs_fk_delta k)) (fun a =>
    cq_bind (cq_of_delta
               (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
                  Fk2_eq_dec Att2_eq_dec cq_unit_eq_dec empty_set_eq_dec
                  (ce_yalg c1) (ce_ytab c1) (cq_shift k a))
               (cqs_fk_delta k)) (fun y =>
    cq_sk_rename k c1 y)).

  (* The clause of fk: e1 -> e2: for each FROM variable of the block of
     e2, in FROM order, its image in the block of e1. *)
  Definition cq_fk (cs : list cq_ent) (kd : Fk2 * (En2 * En2))
      : cq_run (Fk2 * qfk) :=
    let '(k, (e1, e2)) := kd in
    cq_bind (cq_of_option (cq_ent_of cs e1) (cqs_no_block e1)) (fun c1 =>
    cq_bind (cq_of_option (cq_ent_of cs e2) (cqs_no_block e2)) (fun c2 =>
    cq_bind (cq_map (fun nr =>
               cq_bind (cq_fk_gen k c1 c2 (fst (snd nr))) (fun t =>
                 cq_ok (gen_name (fst nr), t)))
             (cq_numbered 1000 (dlo_rows (ce_delta c2)))) (fun gens =>
    cq_bind (cq_map (fun np =>
               cq_bind (cq_fk_sk k c1 c2 (fst (snd np))) (fun t =>
                 cq_ok (sk_name (fst np), t)))
             (cq_numbered (ce_sk0 c2) (cq_nulls (ce_delta c2)))) (fun sks =>
    cq_ok (k, Build_q_fk gens sks))))).

  (* ---------------------------------------------------------------- *)
  (* Attribute clauses.                                                *)
  (* ---------------------------------------------------------------- *)

  (* The clause of att: e -> ty: att(v) read in y(e) (intoY), then as a
     term over J (J.reprT), renamed and with nulls read as in the block
     of e.  CQL lines 887-911. *)
  Definition cq_att (cs : list cq_ent) (ad : Att2 * (En2 * Ty))
      : cq_run (Att2 * qtm) :=
    let '(a, (e, _)) := ad in
    cq_bind (cq_of_option (cq_ent_of cs e) (cqs_no_block e)) (fun c =>
    cq_bind (cq_of_delta
               (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
                  Fk2_eq_dec Att2_eq_dec cq_unit_eq_dec empty_set_eq_dec
                  (ce_yalg c) (ce_ytab c) (t_att a (t_gen tt)))
               (cqs_att_delta a)) (fun t =>
    cq_bind (cq_of_delta
               (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj t)
               (cqs_att_delta a)) (fun s =>
    cq_bind (cq_block_term (dlo_rows (ce_delta c)) (ce_surj c) s) (fun u =>
    cq_ok (a, u))))).

  (* ---------------------------------------------------------------- *)
  (* toCoQuery.                                                        *)
  (* ---------------------------------------------------------------- *)

  (* toCoQuery F with size search rounds, y's decider dY and step limit
     fuel. Source schema: F's source; target schema: F's target.
     The entities of T first (each: y, J, search, WHERE), then the
     foreign keys of T, then its attributes, each in list order; the
     first stop met is reported.  CQL: eval0 then
     Query.makeQuery(ens, atts, fks, sks, F0.src, F0.dst, ops), before
     its redundancy removal. *)
  Definition to_coquery_n (size : nat) (dY : decY) (fuel : nat) (M : mp)
      : cq_run qry :=
    let T := map_dst M in
    cq_bind (cq_entities size dY fuel M
               (cq_first_by En2_eq_dec (fun x => x) (sch_ens T)) 0) (fun cs =>
    cq_bind (cq_map (cq_fk cs) (cq_first_by Fk2_eq_dec fst (sch_fks T))) (fun fks =>
    cq_bind (cq_map (cq_att cs) (cq_first_by Att2_eq_dec fst (sch_atts T))) (fun atts =>
    cq_ok (Build_query (map_src M) T
             (map (fun c => (ce_en c, ce_block c)) cs) atts fks)))).

  (* toCoQuery F as CQL runs it: the search has 3 rounds. *)
  Definition to_coquery (dY : decY) (fuel : nat) (M : mp) : cq_run qry :=
    to_coquery_n cq_max_term_size dY fuel M.

End PiCoquery.

Arguments cq_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : clear implicits.
Arguments cqs_repr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} e w.
Arguments cqs_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} e w.
Arguments cqs_refused {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} e w.
Arguments cqs_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} e w.
Arguments cqs_undecided {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} e p s w.
Arguments cqs_no_number {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} r.
Arguments cqs_no_null {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} p.
Arguments cqs_no_block {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} e.
Arguments cqs_fk_no_repr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} k x.
Arguments cqs_fk_bad_repr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} k t.
Arguments cqs_fk_no_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} k t.
Arguments cqs_fk_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} k w.
Arguments cqs_no_att_mapping {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} k p.
Arguments cqs_att_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} a w.
Arguments cq_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj A : clear implicits.
Arguments cq_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj A} a.
Arguments cq_fail {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj A} why.

(* ------------------------------------------------------------------ *)
(* Statements only; the proofs are in Proofs/pi_coquery.v.             *)
(* Each assumes the typesides of S and T well formed (ts_wf of         *)
(* base_typeside_check.v, its external types java_tys and value test   *)
(* obj_test passed in), and nothing else.                              *)
(* ------------------------------------------------------------------ *)

(* The quantified inputs, the same in every statement: the ten types
   and their equality tests, the two naming functions, the number of
   search rounds size, the decider dY for the y(e) and its step limit
   fuel, the mapping M, and, for the well-formedness assumption, the
   class type Cls, the external types java_tys and the value test
   obj_test of base_typeside_check.v. *)

(* The query goes from F's source schema to F's target schema. *)
Definition to_coquery_schemas : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (gen_name sk_name : nat -> V) (size : nat)
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    to_coquery_n V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      size dY fuel M = cq_ok Q ->
    Spec.rel_query.q_src Q = Spec.base_mapping.map_src M
    /\ Spec.rel_query.q_dst Q = Spec.base_mapping.map_dst M.

(* The query has one block per entity of T, one clause per attribute
   of T and one per foreign key of T, in T's order, each name once (at
   its first place in T's lists). *)
Definition to_coquery_keys : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (gen_name sk_name : nat -> V) (size : nat)
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    to_coquery_n V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      size dY fuel M = cq_ok Q ->
    map fst (Spec.rel_query.q_ens Q)
      = cq_first_by En2_eq_dec (fun x => x)
          (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M))
    /\ map fst (Spec.rel_query.q_atts Q)
         = map fst (cq_first_by Att2_eq_dec fst
                      (Spec.base_schema.sch_atts (Spec.base_mapping.map_dst M)))
    /\ map fst (Spec.rel_query.q_fks Q)
         = map fst (cq_first_by Fk2_eq_dec fst
                      (Spec.base_schema.sch_fks (Spec.base_mapping.map_dst M)))
    /\ NoDup (map fst (Spec.rel_query.q_ens Q))
    /\ NoDup (map fst (Spec.rel_query.q_atts Q))
    /\ NoDup (map fst (Spec.rel_query.q_fks Q)).

(* The FROM clause of the block of an entity e of T: its entity-sorted
   variables are J's rows, with their entities, in J's order; its
   type-sorted variables are J's labelled nulls, with their types, in
   the order of J's type algebra. (J is what cq_prep builds for e.) *)
Definition to_coquery_from : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (gen_name sk_name : nat -> V) (size : nat)
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (e : En2)
         (YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
         (YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj)
         (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj)
         (qY : Spec.base_decide.question_fn V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
         (b : Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    to_coquery_n V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      size dY fuel M = cq_ok Q ->
    cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e
      = cq_ok (YT, YA, DO, qY) ->
    Spec.rel_query.q_block_of En2_eq_dec Q e = Some b ->
    map snd (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b))
      = map snd (Spec.delta_inst.dlo_rows DO)
    /\ map snd (Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b))
         = map snd (Spec.base_talg.talg_sks (Spec.delta_inst.dlo_talg DO)).

(* No WHERE equation of any block has the same term on both sides. *)
Definition to_coquery_where_proper : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (gen_name sk_name : nat -> V) (size : nat)
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (e : En2) (b : Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj)
         (eq : Spec.rel_query.q_eq V Ty Sym Fk1 Att1 Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    to_coquery_n V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      size dY fuel M = cq_ok Q ->
    In (e, b) (Spec.rel_query.q_ens Q) ->
    In eq (Spec.rel_query.qb_where b) ->
    Spec.base_instance.ieq_lhs eq <> Spec.base_instance.ieq_rhs eq.

(* A term the search returns for the null p is one J's decider says
   equals p (CQL: J.dp().eq(null, Term.Sk(p), s) was true). *)
Definition cq_search_found_equal : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (e : En2) (sc : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
         (rows : list (Spec.delta_inst.delta_row En1 * En1))
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Empty_set Att2) Obj)
         (size : nat) (p : Spec.base_talg.talg_gen Empty_set Att2) (ty : Ty)
         (s : Spec.base_term.term V Ty Sym Fk1 Att1
                (Spec.delta_inst.delta_row En1) Empty_set Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test (Spec.base_schema.sch_ts sc) ->
    cq_search V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Obj_eq_dec e sc rows q size p ty = cq_ok (Some s) ->
    q [] (Spec.base_term.t_sk p)
      (cq_conv V Ty Sym En1 Fk1 Att1 Att2 Obj s) = Spec.base_decide.d_equal.

(* A stop in building y(e) or J for an entity e of T is passed on: no
   query is made. *)
Definition to_coquery_prep_stop : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (gen_name sk_name : nat -> V) (size : nat)
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (e : En2) (w : cq_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    In e (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e = cq_fail w ->
    to_coquery_n V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      size dY fuel M <> cq_ok Q.
