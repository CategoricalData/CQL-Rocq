(* Piece base-typeside-read: reading a typeside literal into the typed
   record of base_typeside.v.
   CQL reads `typeside T = literal {... }` in TyExpRaw.eval0: for each
   equation it calls RawTerm.infer1x, which lists every typing of each
   side (RawTerm.infer_good), pairs them, and keeps the answer only when
   exactly one typing of the whole equation is left. This is where a
   name is matched to one of the declared symbols that carry it
   (overloading), where a `forall` variable written without a sort gets
   one, and where CQL refuses with:
     - "Annotation... is not a type"
     - "Wrong number of arguments to top-level application"
     - "Cannot infer a well-sorted term for..." (one side, or the pair),
       with "Undefined (or not java-parseable) symbol" when the name is
       nothing at all
     - "Cannot infer a unique well-sorted term"
   and with the duplicate-variable refusal of base_typeside_check.v
   (first_dup_var, used here unchanged), which CQL makes just before.
   Not here: TypeSide.validate and Term.type (base_typeside_check.v,
   base_term_type.v), the choice of CQL's prover, and what an external
   value is and how a literal's text becomes one (passed in as `parse`).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_typeside_check.

Set Warnings "-register-all".
Local Open Scope bool_scope.

(* In this file only: the type arguments of the constructors of `term`
   are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* The raw input.                                                      *)
(* ------------------------------------------------------------------ *)

(* A raw term, as CQL's parser makes it (RawTerm: head, args,
   annotation). N is CQL's String: the one type of every name, whether
   it names a variable, a symbol or a type.
     r_app h args   h(args), or the bare name h when args = []
                    (also x.f, read by the parser as f(x), and (a f b),
                    read as f(a, b))
     r_ann text ty  text@ty, a literal with its type written; CQL's
                    constructor refuses an annotation on a term with
                    arguments, so an annotated term has none. *)
Inductive rterm (N : Type) : Type :=
| r_app (h : N) (args : list (rterm N))
| r_ann (text : N) (ty : N).

Arguments r_app {N} h args.
Arguments r_ann {N} text ty.

(* RawTerm.head: the name at the top of a raw term. *)
Definition rhead {N : Type} (r : rterm N) : N :=
  match r with
  | r_app h _ => h
  | r_ann text _ => text
  end.

(* One raw equation: `forall x1 [: s1],.... lhs = rhs` (a missing
   `forall` is the empty context). A variable written without a sort
   has None (CQL: null). *)
Record req (N : Type) : Type := Build_req {
  req_ctx : list (N * option N);
  req_lhs : rterm N;
  req_rhs : rterm N
}.

Arguments Build_req {N} _ _ _.
Arguments req_ctx {N} _.
Arguments req_lhs {N} _.
Arguments req_rhs {N} _.

(* A typeside literal, as the TyExpRaw constructor holds it.
     rl_imports    the imported typesides, already evaluated
     rl_types      `types`
     rl_decls      `constants` then `functions`, one entry per declared
                   name: name, (argument types, result type); a constant
                   has no argument types
     rl_ext_types  the names declared in `external_types`
     rl_ext_fns    `external_functions`: name, (argument types, result
                   type)
     rl_eqs        `equations`
   What external types, parsers and functions mean is another piece;
   only their names and signatures are used here. *)
Record rlit (N Obj : Type) : Type := Build_rlit {
  rl_imports   : list (typeside N N (cql_sym N N) Obj);
  rl_types     : list N;
  rl_decls     : list (N * (list N * N));
  rl_ext_types : list N;
  rl_ext_fns   : list (N * (list N * N));
  rl_eqs       : list (req N)
}.

Arguments Build_rlit {N Obj} _ _ _ _ _ _.
Arguments rl_imports {N Obj} _.
Arguments rl_types {N Obj} _.
Arguments rl_decls {N Obj} _.
Arguments rl_ext_types {N Obj} _.
Arguments rl_ext_fns {N Obj} _.
Arguments rl_eqs {N Obj} _.

(* The table the reading looks names up in (CQL: the collage `col` of
   TyExpRaw): the types, then the external types, then the imported
   types; the declared symbols, then the external functions, then the
   imported symbols. A declared symbol is its name with its signature
   (Sym.Sym(name, type)), as sig_of_decls of base_sig.v makes it. *)
Definition lit_sig {N Obj : Type} (lit : rlit N Obj)
  : base_sig N (cql_sym N N) :=
  Build_base_sig
    (rl_types lit ++ rl_ext_types lit
       ++ flat_map (fun T => sig_sorts (ts_sig T)) (rl_imports lit))
    (sig_syms (sig_of_decls (Ty := N) [] (rl_decls lit ++ rl_ext_fns lit))
       ++ flat_map (fun T => sig_syms (ts_sig T)) (rl_imports lit)).

(* ------------------------------------------------------------------ *)
(* Reasons for refusing.                                               *)
(* ------------------------------------------------------------------ *)

Inductive read_reason (N : Type) : Type :=
| rr_dup_var (x : N)
    (* the context names x twice (base_typeside_check.first_dup_var;
       CQL: "Duplicate bound variable") *)
| rr_annot_not_type (text ty : N)
    (* text@ty, and ty is not a type ("Annotation... is not a type") *)
| rr_parse (text ty : N)
    (* text@ty, and the passed-in parser cannot read text as a value of
       ty (CQL: js.parse throws) *)
| rr_too_many_args (r : rterm N)
    (* r = h(args), and some symbol named h has fewer argument types
       than args ("Wrong number of arguments to top-level application") *)
| rr_no_reading (r : rterm N) (exp : option N)
    (* the side r has no typing (with the expected sort exp, if any)
       ("Cannot infer a well-sorted term for r") *)
| rr_undefined (r : rterm N) (exp : option N)
    (* as rr_no_reading, and the name at the top of r is neither a
       variable nor the name of any symbol ("Undefined (or not
       java-parseable) symbol") *)
| rr_no_pair (e : req N)
    (* both sides have typings, but no typing of the equation
       ("Cannot infer a well-sorted term for lhs = rhs") *)
| rr_not_unique (e : req N).
    (* more than one typing of the equation ("Cannot infer a unique
       well-sorted term") *)

Arguments rr_dup_var {N} x.
Arguments rr_annot_not_type {N} text ty.
Arguments rr_parse {N} text ty.
Arguments rr_too_many_args {N} r.
Arguments rr_no_reading {N} r exp.
Arguments rr_undefined {N} r exp.
Arguments rr_no_pair {N} e.
Arguments rr_not_unique {N} e.

(* An answer, or a refusal with its reason. *)
Inductive rd (N A : Type) : Type :=
| rd_ok (a : A)
| rd_err (why : read_reason N).

Arguments rd_ok {N A} a.
Arguments rd_err {N A} why.

(* The answer for a whole literal: the typeside, or the equation at
   which the reading stopped and why (CQL: "In equation lhs = rhs,..."). *)
Inductive lit_result (N Obj : Type) : Type :=
| lit_ok (T : typeside N N (cql_sym N N) Obj)
| lit_bad (e : req N) (why : read_reason N).

Arguments lit_ok {N Obj} T.
Arguments lit_bad {N Obj} e why.

(* Keep the first of each run of equal elements: a list read as a set. *)
Definition dedup {A : Type} (eqb : A -> A -> bool) (l : list A) : list A :=
  (fix go (seen l : list A) : list A :=
     match l with
     | [] => []
     | x :: l' =>
         if existsb (eqb x) seen then go seen l' else x :: go (x :: seen) l'
     end) [] l.

Section Read.

  (* N    names (CQL: String)
     Obj  external values. LEFT OPEN, as in base_term.v.
     parse ty text: the value the literal `text` denotes in the type ty,
          or None when it denotes none. LEFT OPEN: passed in; it is
          CQL's js.parse (an exception there is None here). *)
  Variables N Obj : Type.
  Variable N_eq_dec   : forall x y : N,   {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable parse : N -> N -> option Obj.

  (* The table looked in (lit_sig). *)
  Variable S : base_sig N (cql_sym N N).

  Local Abbreviation csym := (cql_sym N N).
  Local Abbreviation tm   := (ts_term N N csym Obj).

  (* ---------------------------------------------------------------- *)
  (* Partial sort assignments to the variables of one context.        *)
  (* ---------------------------------------------------------------- *)

  (* An assignment gives some of the context's variables a type: the
     list holds, position by position along the context's names, Some
     type or None. CQL: a Map<String, Chc> whose keys are among the
     context's variables. *)
  Definition asg : Type := list (option N).

  (* No variable has a type. *)
  Definition asg_none (names : list N) : asg := map (fun _ => None) names.

  (* Only x has a type, s. *)
  Definition asg_single (names : list N) (x : N) (s : N) : asg :=
    map (fun y => if N_eq_dec x y then Some s else None) names.

  (* The type x has in a. *)
  Fixpoint asg_get (names : list N) (a : asg) (x : N) : option N :=
    match names, a with
    | n :: names', v :: a' => if N_eq_dec x n then v else asg_get names' a' x
    | _, _ => None
    end.

  (* Give x the type s in a. *)
  Fixpoint asg_put (names : list N) (a : asg) (x : N) (s : N) : asg :=
    match names, a with
    | n :: names', v :: a' =>
        if N_eq_dec x n then Some s :: a' else v :: asg_put names' a' x s
    | _, _ => a
    end.

  (* CQL Util.agreeOnOverlap: where both give a type, the same type. *)
  Fixpoint agreeb (a b : asg) : bool :=
    match a, b with
    | x :: a', y :: b' =>
        match x, y with
        | Some s, Some t => if N_eq_dec s t then agreeb a' b' else false
        | _, _ => agreeb a' b'
        end
    | _, _ => true
    end.

  (* CQL a.putAll(b): b's types, and a's where b has none. *)
  Fixpoint put_all (a b : asg) : asg :=
    match a, b with
    | x :: a', y :: b' =>
        (match y with Some _ => y | None => x end) :: put_all a' b'
    | _, _ => a
    end.

  (* The context, when every variable has a type (CQL: u.keySet()
     equals vars). *)
  Fixpoint asg_full (names : list N) (a : asg) : option (list (N * N)) :=
    match names, a with
    | [], [] => Some []
    | n :: names', Some s :: a' => option_map (cons (n, s)) (asg_full names' a')
    | _, _ => None
    end.

  Fixpoint asg_eqb (a b : asg) : bool :=
    match a, b with
    | [], [] => true
    | x :: a', y :: b' =>
        match x, y with
        | None, None => asg_eqb a' b'
        | Some s, Some t => if N_eq_dec s t then asg_eqb a' b' else false
        | _, _ => false
        end
    | _, _ => false
    end.

  (* ---------------------------------------------------------------- *)
  (* Typings of one raw term.                                          *)
  (* ---------------------------------------------------------------- *)

  (* A typing: a typed term, the types it forces on variables, and its
     sort. CQL: Triple<Term, Map<String, Chc>, Chc>. A typeside has no
     entities, so every sort is a type. *)
  Definition typing : Type := (tm * asg * N)%type.

  (* Does s meet the expected sort, if one is expected? *)
  Definition exp_ok (exp : option N) (s : N) : bool :=
    match exp with
    | None => true
    | Some e => if N_eq_dec e s then true else false
    end.

  Definition csym_eq_dec (x y : csym) : {x = y} + {x <> y}.
  Proof.
    destruct x as [a [d c]], y as [a' [d' c']].
    destruct (N_eq_dec a a') as [Ha|Ha]; [|right; congruence].
    destruct (list_eq_dec N_eq_dec d d') as [Hd|Hd]; [|right; congruence].
    destruct (N_eq_dec c c') as [Hc|Hc]; [|right; congruence].
    left; subst; reflexivity.
  Defined.

  Definition tm_eqb (t u : tm) : bool :=
    term_eqb N_eq_dec N_eq_dec csym_eq_dec empty_eq_dec empty_eq_dec
             empty_eq_dec empty_eq_dec Obj_eq_dec t u.

  Definition typing_eqb (x y : typing) : bool :=
    match x, y with
    | (t, a, s), (t', a', s') =>
        tm_eqb t t' && asg_eqb a a' && (if N_eq_dec s s' then true else false)
    end.

  (* The arguments' typings put together, in order, as in the loop at
     RawTerm.java:248-255: each must agree with those before it and with
     the written sorts, or the whole combination is dropped. *)
  Definition merge_args (names : list N) (written : asg) (as_ : list asg)
    : option asg :=
    (fix go (acc : asg) (as_ : list asg) : option asg :=
       match as_ with
       | [] => Some acc
       | a :: as' =>
           if agreeb a acc && agreeb a written then go (put_all acc a) as'
           else None
       end) (asg_none names) as_.

  (* RawTerm.java:256-266: for each argument whose top name is a
     variable that has no type yet, give it the argument type. *)
  Fixpoint arg_heads (names : list N) (args : list (rterm N)) (dom : list N)
      (a : asg) : asg :=
    match args, dom with
    | r :: args', d :: dom' =>
        let v := rhead r in
        let a' :=
          if mem_dec N_eq_dec v names then
            match asg_get names a v with
            | Some _ => a
            | None => asg_put names a v d
            end
          else a in
        arg_heads names args' dom' a'
    | _, _ => a
    end.

  (* The typings of h(args) through the symbol ss: dom -> cod, from the
     combinations l of the arguments' typings (RawTerm.java:232-277). *)
  Definition sym_typings (names : list N) (written : asg) (exp : option N)
      (args : list (rterm N)) (ss : csym) (dom : list N) (cod : N)
      (l : list (list typing)) : list typing :=
    flat_map
      (fun outcome =>
         match merge_args names written (map (fun y => snd (fst y)) outcome) with
         | None => []
         | Some a0 =>
             let a := arg_heads names args dom a0 in
             if exp_ok exp cod && agreeb a written
             then [(t_sym ss (map (fun y => fst (fst y)) outcome), a, cod)]
             else []
         end)
      l.

  (* All typings of the raw term r, in the context with variables
     `names` and written sorts `written`, with the expected sort exp if
     any.  CQL: RawTerm.infer_good, restricted to a typeside (no
     entities, foreign keys, attributes, generators or labelled nulls).
     It goes down r once, so it always ends. *)
  Fixpoint infer (names : list N) (written : asg) (exp : option N)
      (r : rterm N) {struct r} : rd N (list typing) :=
    match r with
    | r_ann text ty =>
        if mem_dec N_eq_dec ty (sig_sorts S) then
          match parse ty text with
          | None => rd_err (rr_parse text ty)
          | Some o =>
              rd_ok (if exp_ok exp ty then [(t_obj o ty, asg_none names, ty)]
                     else [])
          end
        else rd_err (rr_annot_not_type text ty)
    | r_app h args =>
        let is_var := mem_dec N_eq_dec h names in
        let bare := match args with [] => true | _ => false end in
        (* a variable *)
        let step1 : list typing :=
          if is_var && bare then
            match exp with
            | Some s =>
                if agreeb (asg_single names h s) written
                then [(t_var h, asg_single names h s, s)] else []
            | None =>
                map (fun ty => (t_var h, asg_single names h ty, ty)) (sig_sorts S)
            end
          else [] in
        (* each symbol named h *)
        let step2 : rd N (list typing) :=
          if is_var && bare then rd_ok [] else
          (fix over_syms (es : list (csym * (list N * N)))
             : rd N (list typing) :=
             match es with
             | [] => rd_ok []
             | (ss, (dom, cod)) :: es' =>
                 if N_eq_dec (fst ss) h then
                   match
                     (fix go (us : list (rterm N)) (ds : list N)
                          (l : list (list typing)) {struct us}
                        : rd N (list (list typing)) :=
                        match us with
                        | [] => rd_ok l
                        | u :: us' =>
                            match ds with
                            | [] => rd_err (rr_too_many_args r)
                            | d :: ds' =>
                                match infer names written (Some d) u with
                                | rd_err w => rd_err w
                                | rd_ok z =>
                                    go us' ds'
                                      (flat_map
                                         (fun old =>
                                            map (fun y => old ++ [y])
                                              (filter
                                                 (fun y => if N_eq_dec (snd y) d
                                                           then true else false)
                                                 z))
                                         l)
                                end
                            end
                        end) args dom [[]]
                   with
                   | rd_err w => rd_err w
                   | rd_ok l =>
                       match over_syms es' with
                       | rd_err w => rd_err w
                       | rd_ok rest =>
                           rd_ok (sym_typings names written exp args ss dom cod l
                                  ++ rest)
                       end
                   end
                 else over_syms es'
             end) (sig_syms S) in
        match step2 with
        | rd_err w => rd_err w
        | rd_ok c2 =>
            let found := step1 ++ c2 in
            (* a literal read through the parser, when nothing else
               fits (RawTerm.java:395-418) *)
            let prim : list typing :=
              if bare && negb is_var
                 && (match found with [] => true | _ => false end) then
                match exp with
                | Some s =>
                    if mem_dec N_eq_dec s (sig_sorts S) then
                      match parse s h with
                      | Some o => [(t_obj o s, asg_none names, s)]
                      | None => []
                      end
                    else []
                | None => []
                end
              else [] in
            rd_ok (dedup typing_eqb (found ++ prim))
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* One equation.  CQL: RawTerm.infer1x with no expected sort.        *)
  (* ---------------------------------------------------------------- *)

  (* Is h the name of a symbol? (CQL: isSymbolAll, typeside part.) *)
  Definition is_sym_name (h : N) : bool :=
    existsb (fun e => if N_eq_dec (fst (fst e)) h then true else false)
            (sig_syms S).

  (* The reason when the side r has no typing. *)
  Definition no_side_reason (names : list N) (r : rterm N) (exp : option N)
    : read_reason N :=
    match r with
    | r_app h _ =>
        if negb (mem_dec N_eq_dec h names) && negb (is_sym_name h)
        then rr_undefined r exp else rr_no_reading r exp
    | r_ann _ _ => rr_no_reading r exp
    end.

  (* A typing of the whole equation: its context, the two sides, their
     sort.  CQL: the Quad of infer1x. *)
  Definition eq_typing : Type := (list (N * N) * tm * tm * N)%type.

  Fixpoint ctx_eqb (c d : list (N * N)) : bool :=
    match c, d with
    | [], [] => true
    | (x, s) :: c', (y, t) :: d' =>
        (if N_eq_dec x y then true else false)
        && (if N_eq_dec s t then true else false) && ctx_eqb c' d'
    | _, _ => false
    end.

  Definition eq_typing_eqb (x y : eq_typing) : bool :=
    match x, y with
    | (c, t1, t2, s), (c', t1', t2', s') =>
        ctx_eqb c c' && tm_eqb t1 t1' && tm_eqb t2 t2'
        && (if N_eq_dec s s' then true else false)
    end.

  (* The typings of the equation from the typings of its sides
     (RawTerm.java:555-594): they agree with each other and with the
     written sorts, have one sort (the expected one, if any), and
     together give every variable a type. *)
  Definition pair_typings (names : list N) (written : asg) (exp : option N)
      (lhs rhs : list typing) : list eq_typing :=
    dedup eq_typing_eqb
      (flat_map
         (fun p =>
            flat_map
              (fun q =>
                 match p, q with
                 | (t1, a1, s1), (t2, a2, s2) =>
                     if agreeb a1 a2 && agreeb a1 written && agreeb a2 written
                        && (if N_eq_dec s1 s2 then true else false)
                        && exp_ok exp s1 && exp_ok exp s2
                     then
                       match asg_full names (put_all (put_all a1 a2) written) with
                       | Some c => [(c, t1, t2, s1)]
                       | None => []
                       end
                     else []
                 end)
              rhs)
         lhs).

  (* Read one equation. First the duplicate-variable check of
     base_typeside_check.v (CQL: yyy, called just before infer1x); then
     the left side with no expected sort; then the right side, expecting
     the left side's sort when the left side has exactly one typing;
     then the pairs. *)
  Definition read_eq (e : req N) : rd N (ts_eq N N csym Obj) :=
    let names := map fst (req_ctx e) in
    let written := map snd (req_ctx e) in
    match first_dup_var N (option N) N_eq_dec [] (req_ctx e) with
    | Some x => rd_err (rr_dup_var x)
    | None =>
        match infer names written None (req_lhs e) with
        | rd_err w => rd_err w
        | rd_ok [] => rd_err (no_side_reason names (req_lhs e) None)
        | rd_ok lhs =>
            let exp := match lhs with [y] => Some (snd y) | _ => None end in
            match infer names written exp (req_rhs e) with
            | rd_err w => rd_err w
            | rd_ok [] => rd_err (no_side_reason names (req_rhs e) exp)
            | rd_ok rhs =>
                match pair_typings names written exp lhs rhs with
                | [] => rd_err (rr_no_pair e)
                | [(c, t1, t2, _)] => rd_ok (Build_ts_eq c t1 t2)
                | _ => rd_err (rr_not_unique e)
                end
            end
        end
    end.

  (* Read the equations in order, stopping at the first refused one. *)
  Fixpoint read_eqs (es : list (req N))
    : list (ts_eq N N csym Obj) + (req N * read_reason N) :=
    match es with
    | [] => inl []
    | e :: es' =>
        match read_eq e with
        | rd_err w => inr (e, w)
        | rd_ok q =>
            match read_eqs es' with
            | inl qs => inl (q :: qs)
            | inr bad => inr bad
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* What the answers mean.                                            *)
  (* ---------------------------------------------------------------- *)

  (* The typings of a raw term, said without running anything (the
     rules of RawTerm.infer_good, case by case). `names` are the
     context's variables, `written` their written sorts. *)
  Inductive typed (names : list N) (written : asg)
    : option N -> rterm N -> typing -> Prop :=
  (* a variable, with a sort expected: it gets that sort, if that
     agrees with the sort written for it *)
  | ty_var_exp : forall x s,
      In x names ->
      agreeb (asg_single names x s) written = true ->
      typed names written (Some s) (r_app x [])
            (t_var x, asg_single names x s, s)
  (* a variable, with no sort expected: every type is a typing, whatever
     sort is written for it (RawTerm.java:216-220) *)
  | ty_var_free : forall x ty,
      In x names ->
      In ty (sig_sorts S) ->
      typed names written None (r_app x [])
            (t_var x, asg_single names x ty, ty)
  (* h(args), through a symbol named h: no more arguments than the
     symbol's argument types, each argument typed at its argument type,
     the arguments' variable sorts put together (merge_args, arg_heads),
     the symbol's result sort expected if a sort is expected, and the
     variable sorts agreeing with the written ones. A bare name that is a
     variable is read only as the variable. *)
  | ty_sym : forall exp h args ss dom cod outs a0,
      ~ (In h names /\ args = []) ->
      In (ss, (dom, cod)) (sig_syms S) ->
      fst ss = h ->
      length args <= length dom ->
      Forall2 (fun ad y => typed names written (Some (snd ad)) (fst ad) y
                           /\ snd y = snd ad)
              (combine args dom) outs ->
      merge_args names written (map (fun y => snd (fst y)) outs) = Some a0 ->
      exp_ok exp cod = true ->
      agreeb (arg_heads names args dom a0) written = true ->
      typed names written exp (r_app h args)
            (t_sym ss (map (fun y => fst (fst y)) outs),
             arg_heads names args dom a0, cod)
  (* text@ty: ty a type, text a value of ty *)
  | ty_ann : forall exp text ty o,
      In ty (sig_sorts S) ->
      parse ty text = Some o ->
      exp_ok exp ty = true ->
      typed names written exp (r_ann text ty)
            (t_obj o ty, asg_none names, ty)
  (* a bare name that is not a variable and that no symbol of the
     expected sort carries, read by the parser as a value of the
     expected sort *)
  | ty_prim : forall h s o,
      ~ In h names ->
      In s (sig_sorts S) ->
      (forall ss dom cod, In (ss, (dom, cod)) (sig_syms S) ->
                          fst ss = h -> cod <> s) ->
      parse s h = Some o ->
      typed names written (Some s) (r_app h [])
            (t_obj o s, asg_none names, s).

  (* r' is r or a term inside r. *)
  Inductive rsub : rterm N -> rterm N -> Prop :=
  | rsub_refl : forall r, rsub r r
  | rsub_arg : forall r' h args u,
      In u args -> rsub r' u -> rsub r' (r_app h args).

  (* The reasons infer may give, and what each says about r. *)
  Definition infer_reason_holds (r : rterm N) (w : read_reason N) : Prop :=
    match w with
    | rr_annot_not_type text ty =>
        rsub (r_ann text ty) r /\ ~ In ty (sig_sorts S)
    | rr_parse text ty =>
        rsub (r_ann text ty) r /\ In ty (sig_sorts S) /\ parse ty text = None
    | rr_too_many_args r' =>
        rsub r' r /\
        exists h args, r' = r_app h args /\
          exists ss dom cod, In (ss, (dom, cod)) (sig_syms S) /\
            fst ss = h /\ length dom < length args
    | _ => False
    end.

  (* The sort the right side is read at: the left side's sort when the
     left side has exactly one typing, else none. *)
  Definition lhs_exp (names : list N) (written : asg) (lhs : rterm N)
      (exp : option N) : Prop :=
    (exists y, (forall y', typed names written None lhs y' <-> y' = y)
               /\ exp = Some (snd y))
    \/ ((~ exists y, forall y', typed names written None lhs y' <-> y' = y)
        /\ exp = None).

  (* A typing of the equation e: its context c (every variable with a
     type), its two sides, their sort. *)
  Definition eq_read (e : req N) (x : eq_typing) : Prop :=
    let names := map fst (req_ctx e) in
    let written := map snd (req_ctx e) in
    match x with
    | (c, t1, t2, s) =>
        exists exp a1 a2,
          lhs_exp names written (req_lhs e) exp /\
          typed names written None (req_lhs e) (t1, a1, s) /\
          typed names written exp (req_rhs e) (t2, a2, s) /\
          agreeb a1 a2 = true /\ agreeb a1 written = true /\
          agreeb a2 written = true /\ exp_ok exp s = true /\
          asg_full names (put_all (put_all a1 a2) written) = Some c
    end.

  (* The reasons read_eq may give, and what each says about e. *)
  Definition reason_holds (e : req N) (w : read_reason N) : Prop :=
    let names := map fst (req_ctx e) in
    let written := map snd (req_ctx e) in
    match w with
    | rr_dup_var x =>
        exists c1 c2 c3 s1 s2,
          req_ctx e = c1 ++ (x, s1) :: c2 ++ (x, s2) :: c3
    | rr_annot_not_type _ _ | rr_parse _ _ | rr_too_many_args _ =>
        NoDup names /\
        (infer_reason_holds (req_lhs e) w \/ infer_reason_holds (req_rhs e) w)
    | rr_no_reading r exp =>
        NoDup names /\
        ((r = req_lhs e /\ exp = None)
         \/ (r = req_rhs e /\ lhs_exp names written (req_lhs e) exp)) /\
        (forall y, ~ typed names written exp r y)
    | rr_undefined r exp =>
        NoDup names /\
        ((r = req_lhs e /\ exp = None)
         \/ (r = req_rhs e /\ lhs_exp names written (req_lhs e) exp)) /\
        (forall y, ~ typed names written exp r y) /\
        (exists h args, r = r_app h args /\ ~ In h names /\
           forall ss dom cod, In (ss, (dom, cod)) (sig_syms S) -> fst ss <> h)
    | rr_no_pair e' =>
        e' = e /\ NoDup names /\ (forall x, ~ eq_read e x)
    | rr_not_unique e' =>
        e' = e /\ NoDup names /\
        exists x y, eq_read e x /\ eq_read e y /\ x <> y
    end.

End Read.


(* Read a typeside literal. *)
Definition ts_read {N Obj : Type}
    (N_eq_dec : forall x y : N, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (parse : N -> N -> option Obj) (lit : rlit N Obj) : lit_result N Obj :=
  match read_eqs N Obj N_eq_dec Obj_eq_dec parse (lit_sig lit) (rl_eqs lit) with
  | inl qs =>
      lit_ok (Build_typeside (lit_sig lit)
                (flat_map (fun T => ts_eqs T) (rl_imports lit) ++ qs))
  | inr (e, w) => lit_bad e w
  end.

(* ------------------------------------------------------------------ *)
(* Propositions (to be proved elsewhere).                              *)
(* ------------------------------------------------------------------ *)

(* When infer answers, its answer is exactly the typings of r. *)
Definition infer_ok_exact : Prop :=
  forall (N Obj : Type) N_eq_dec Obj_eq_dec (parse : N -> N -> option Obj)
         S names written exp r l,
    NoDup names ->
    length written = length names ->
    infer N Obj N_eq_dec Obj_eq_dec parse S names written exp r = rd_ok l ->
    forall y, In y l <-> typed N Obj N_eq_dec parse S names written exp r y.

(* When infer refuses, the reason holds of r. *)
Definition infer_err_holds : Prop :=
  forall (N Obj : Type) N_eq_dec Obj_eq_dec (parse : N -> N -> option Obj)
         S names written exp r w,
    infer N Obj N_eq_dec Obj_eq_dec parse S names written exp r = rd_err w ->
    infer_reason_holds N Obj parse S r w.

(* An accepted equation is the one typing of the raw equation; its
   context lists the written variables in order, with their written
   sorts where written. *)
Definition read_eq_ok_unique : Prop :=
  forall (N Obj : Type) N_eq_dec Obj_eq_dec (parse : N -> N -> option Obj)
         S e q,
    read_eq N Obj N_eq_dec Obj_eq_dec parse S e = rd_ok q ->
    exists s,
      eq_read N Obj N_eq_dec parse S e
        (ts_eq_ctx q, ts_eq_lhs q, ts_eq_rhs q, s) /\
      forall x, eq_read N Obj N_eq_dec parse S e x ->
                x = (ts_eq_ctx q, ts_eq_lhs q, ts_eq_rhs q, s).

Definition read_eq_ok_ctx : Prop :=
  forall (N Obj : Type) N_eq_dec Obj_eq_dec (parse : N -> N -> option Obj)
         S e q,
    read_eq N Obj N_eq_dec Obj_eq_dec parse S e = rd_ok q ->
    map fst (ts_eq_ctx q) = map fst (req_ctx e) /\
    Forall2 (fun p w => forall s, snd w = Some s -> snd p = s)
            (ts_eq_ctx q) (req_ctx e).

(* A refused equation is refused for the reason given. *)
Definition read_eq_err_holds : Prop :=
  forall (N Obj : Type) N_eq_dec Obj_eq_dec (parse : N -> N -> option Obj)
         S e w,
    read_eq N Obj N_eq_dec Obj_eq_dec parse S e = rd_err w ->
    reason_holds N Obj N_eq_dec parse S e w.

(* The whole literal: accepted, with the table lit_sig and the imported
   equations followed by every equation read; or refused at one of its
   equations, for that equation's reason. *)
Definition ts_read_ok : Prop :=
  forall (N Obj : Type) N_eq_dec Obj_eq_dec (parse : N -> N -> option Obj)
         (lit : rlit N Obj) T,
    ts_read N_eq_dec Obj_eq_dec parse lit = lit_ok T ->
    ts_sig T = lit_sig lit /\
    exists qs,
      ts_eqs T = flat_map (fun T' => ts_eqs T') (rl_imports lit) ++ qs /\
      Forall2 (fun e q =>
                 read_eq N Obj N_eq_dec Obj_eq_dec parse (lit_sig lit) e
                 = rd_ok q)
              (rl_eqs lit) qs.

Definition ts_read_bad : Prop :=
  forall (N Obj : Type) N_eq_dec Obj_eq_dec (parse : N -> N -> option Obj)
         (lit : rlit N Obj) e w,
    ts_read N_eq_dec Obj_eq_dec parse lit = lit_bad e w ->
    In e (rl_eqs lit) /\
    read_eq N Obj N_eq_dec Obj_eq_dec parse (lit_sig lit) e = rd_err w.
