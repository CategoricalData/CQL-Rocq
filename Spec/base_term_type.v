(* Piece base-term-type: the sort check of one term. Given a term and the
   declarations around it, compute the term's sort (a typeside type or an
   entity) or reject the term with a reason.
   The check of a whole typeside, schema or instance is not here.
   Sources: paper Def. 4.8 `def:term`,
   Lean `AlgDB.Syntax.Term`, CQL `Term.type` in `Term.java`, `Chc.java`,
   `Collage.java`.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term.

(* Coq warns that no "All" scheme is registered for a type nested in
   another. Nothing here uses such a scheme. *)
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
(* Finite maps written as lists of (key, value).                       *)
(* ------------------------------------------------------------------ *)

Section Assoc.

  Variables K X : Type.

  (* k has no entry in l. *)
  Definition no_key (l : list (K * X)) (k : K) : Prop :=
    forall v, ~ In (k, v) l.

  (* k has an entry in l. *)
  Definition has_key (l : list (K * X)) (k : K) : Prop :=
    exists v, In (k, v) l.

  (* "l maps k to v": the first entry of l for k holds v. When no key is
     written twice this is just "(k, v) is an entry of l". *)
  Definition maps_to (l : list (K * X)) (k : K) (v : X) : Prop :=
    exists l1 l2, l = l1 ++ (k, v) :: l2 /\ no_key l1 k.

  (* No key of l is given two different values. *)
  Definition keys_agree (l : list (K * X)) : Prop :=
    forall k v1 v2, In (k, v1) l -> In (k, v2) l -> v1 = v2.

  Variable K_eq_dec : forall x y : K, {x = y} + {x <> y}.

  (* The value of the first entry of l for k. None when k has none. *)
  Fixpoint assoc_lookup (k : K) (l : list (K * X)) : option X :=
    match l with
    | [] => None
    | (k', v) :: l' => if K_eq_dec k k' then Some v else assoc_lookup k l'
    end.

End Assoc.

Arguments no_key {K X} _ _.
Arguments has_key {K X} _ _.
Arguments maps_to {K X} _ _ _.
Arguments keys_agree {K X} _.
Arguments assoc_lookup {K X} _ _ _.

Section Mem.

  Variable X : Type.
  Variable X_eq_dec : forall x y : X, {x = y} + {x <> y}.

  (* Is x an element of l? *)
  Fixpoint mem_dec (x : X) (l : list X) : bool :=
    match l with
    | [] => false
    | y :: l' => if X_eq_dec x y then true else mem_dec x l'
    end.

End Mem.

Arguments mem_dec {X} _ _ _.

(* ------------------------------------------------------------------ *)
(* Sorts.                                                              *)
(* ------------------------------------------------------------------ *)

(* The sort of a term: a type of the typeside, or an entity of the
   schema.  CQL: Chc<Ty, En>, left = type, right = entity. A type and an
   entity are never the same sort. *)
Inductive sort (Ty En : Type) : Type :=
| s_ty (ty : Ty)
| s_en (en : En).

Arguments s_ty {Ty En} ty.
Arguments s_en {Ty En} en.

(* What the given test of an external value against a class can
   answer.  CQL: Util.load of the class name, then Class.isInstance. *)
Inductive obj_verdict : Type :=
| obj_ok             (* the value is an instance of the class *)
| obj_no_class       (* there is no such class *)
| obj_not_instance.  (* the class exists; the value is not an instance *)

Section BaseTermType.

  (* The eight types a term is built from (see base_term.v), and
       En   entities
       Cls  what a type is given as its class of external values
            (CQL: a String, the name of a Java class). LEFT OPEN: this
            file says nothing about what a class is. *)
  Variables V Ty En Sym Fk Att Gen Sk Obj Cls : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (sort Ty En).

  (* ---------------------------------------------------------------- *)
  (* The declarations a term is checked against.                       *)
  (* ---------------------------------------------------------------- *)

  (* Eight of the ten arguments of CQL's Term.type, the ones a Collage
     supplies:
       td_sig       tys and syms: the declared types, and each typeside
                    symbol with (argument types, result type)
       td_java_tys  java_tys: type |-> class of its external values
       td_ens       the declared entities
       td_atts      attribute   |-> (source entity, target type)
       td_fks       foreign key |-> (source entity, target entity)
       td_gens      generator   |-> entity
       td_sks       labelled null |-> type
     Each map is a list of (key, value) read with maps_to: the first
     entry of a key counts. *)
  Record term_decls : Type := Build_term_decls {
    td_sig      : base_sig Ty Sym;
    td_java_tys : list (Ty * Cls);
    td_ens      : list En;
    td_atts     : list (Att * (En * Ty));
    td_fks      : list (Fk * (En * En));
    td_gens     : list (Gen * En);
    td_sks      : list (Sk * Ty)
  }.

  (* Why a term is rejected. One case for each error CQL's Term.type
     throws. *)
  Inductive type_reason : Type :=
  | tr_var_collision (x : V)
      (* x is a variable of the type context and of the entity context *)
  | tr_var_unbound (x : V)
      (* x is in neither context *)
  | tr_obj_type_undeclared (o : Obj) (ty : Ty)
      (* the type given to the external value o has no class *)
  | tr_obj_no_class (o : Obj) (ty : Ty) (c : Cls)
      (* the class c of ty does not exist *)
  | tr_obj_not_instance (o : Obj) (ty : Ty) (c : Cls)
      (* o is not an instance of the class c of ty *)
  | tr_sym_undeclared (f : Sym)
      (* f is not a typeside symbol *)
  | tr_sym_arity (f : Sym) (given required : nat)
      (* f is given `given` arguments and requires `required` *)
  | tr_sym_arg_sort (f : Sym) (i : nat) (got : srt) (want : Ty)
      (* argument number i of f (from 0) has sort `got`, requires `want` *)
  | tr_att_undeclared (a : Att)
      (* a is not an attribute *)
  | tr_att_arg_sort (a : Att) (got : srt) (want : En)
      (* the argument of a has sort `got`, requires the entity `want` *)
  | tr_fk_arg_is_type (k : Fk) (got : Ty)
      (* the argument of k has the type `got`, which is not an entity *)
  | tr_fk_undeclared (k : Fk)
      (* k is not a foreign key *)
  | tr_fk_arg_sort (k : Fk) (got want : En)
      (* the argument of k has entity `got`, requires `want` *)
  | tr_gen_undeclared (g : Gen)
      (* the generator g has no entity *)
  | tr_sk_undeclared (s : Sk)
      (* the labelled null s has no type *)
  | tr_result_type_undeclared (ty : Ty)
      (* the sort found is the type ty, which is not a declared type *)
  | tr_result_entity_undeclared (en : En).
      (* the sort found is the entity en, which is not a declared entity *)

  (* The answer of the check: a sort, or a rejection. A rejection says
     at which subterm the check stopped (CQL: the term printed after
     "In " at the start of the error text) and why. *)
  Inductive type_result : Type :=
  | type_ok  (s : srt)
  | type_bad (at_term : tm) (why : type_reason).

  (* The test of an external value against a class. Given as a
     hypothesis, not defined here. *)
  Variable obj_test : Cls -> Obj -> obj_verdict.

  (* The declarations, and the other two arguments of CQL's Term.type:
     the two contexts. *)
  Variable D : term_decls.
  Variable ctxt : list (V * Ty).   (* variables that stand for a type *)
  Variable ctxe : list (V * En).   (* variables that stand for an entity *)

  (* s is a declared type, or a declared entity. *)
  Definition sort_declared (s : srt) : Prop :=
    match s with
    | s_ty ty => sig_has_sort (td_sig D) ty
    | s_en en => In en (td_ens D)
    end.

  (* ---------------------------------------------------------------- *)
  (* "t has sort s", stated without computing anything.                *)
  (* ---------------------------------------------------------------- *)

  (* One rule for each way to build a term. In every rule the sort given
     must be a declared one.
     hs_var_ty, hs_var_en and hs_sym are the paper's two rules, with the
     context in two parts; a variable must be in exactly one part. *)
  Inductive has_sort : tm -> srt -> Prop :=
  | hs_var_ty x ty :
      maps_to ctxt x ty -> no_key ctxe x ->
      sort_declared (s_ty ty) ->
      has_sort (t_var x) (s_ty ty)
  | hs_var_en x en :
      maps_to ctxe x en -> no_key ctxt x ->
      sort_declared (s_en en) ->
      has_sort (t_var x) (s_en en)
  | hs_obj o ty c :
      maps_to (td_java_tys D) ty c -> obj_test c o = obj_ok ->
      sort_declared (s_ty ty) ->
      has_sort (t_obj o ty) (s_ty ty)
  | hs_sym f args dom cod :
      (* f: (s1,...,sn) -> s' and each argument t_i has sort s_i *)
      maps_to (sig_syms (td_sig D)) f (dom, cod) ->
      Forall2 (fun u d => has_sort u (s_ty d)) args dom ->
      sort_declared (s_ty cod) ->
      has_sort (t_sym f args) (s_ty cod)
  | hs_att a arg en ty :
      maps_to (td_atts D) a (en, ty) ->
      has_sort arg (s_en en) ->
      sort_declared (s_ty ty) ->
      has_sort (t_att a arg) (s_ty ty)
  | hs_fk k arg en1 en2 :
      maps_to (td_fks D) k (en1, en2) ->
      has_sort arg (s_en en1) ->
      sort_declared (s_en en2) ->
      has_sort (t_fk k arg) (s_en en2)
  | hs_gen g en :
      maps_to (td_gens D) g en ->
      sort_declared (s_en en) ->
      has_sort (t_gen g) (s_en en)
  | hs_sk s ty :
      maps_to (td_sks D) s ty ->
      sort_declared (s_ty ty) ->
      has_sort (t_sk s) (s_ty ty).

  (* ---------------------------------------------------------------- *)
  (* Which rejection, stated without computing anything.               *)
  (* ---------------------------------------------------------------- *)

  (* first_fault t w r: the check of t stops at the subterm w for the
     reason r. The rules follow the order in which CQL's Term.type makes
     its tests:
     - variable: in both contexts; else in neither; else the sort found
       is not declared.
     - external value: its type has no class; the class test; the type
       is not declared.
     - typeside symbol: not declared; wrong number of arguments; then
       the arguments from left to right, each one first checked itself
       (its own rejection is passed on unchanged) and then compared with
       the required type; then the result type is not declared.
     - attribute: not declared; then the argument checked; then compared
       with the source entity; then the target type is not declared.
     - foreign key: the argument is checked first; then it must not have
       a type as its sort; then the foreign key must be declared; then
       the argument's entity is compared with the source entity; then
       the target entity is not declared.
     - generator, labelled null: not declared; the sort is not declared. *)
  Inductive first_fault : tm -> tm -> type_reason -> Prop :=
  (* variable *)
  | ff_var_collision x :
      has_key ctxt x -> has_key ctxe x ->
      first_fault (t_var x) (t_var x) (tr_var_collision x)
  | ff_var_unbound x :
      no_key ctxt x -> no_key ctxe x ->
      first_fault (t_var x) (t_var x) (tr_var_unbound x)
  | ff_var_ty_result x ty :
      maps_to ctxt x ty -> no_key ctxe x ->
      ~ sort_declared (s_ty ty) ->
      first_fault (t_var x) (t_var x) (tr_result_type_undeclared ty)
  | ff_var_en_result x en :
      maps_to ctxe x en -> no_key ctxt x ->
      ~ sort_declared (s_en en) ->
      first_fault (t_var x) (t_var x) (tr_result_entity_undeclared en)
  (* external value *)
  | ff_obj_type_undeclared o ty :
      no_key (td_java_tys D) ty ->
      first_fault (t_obj o ty) (t_obj o ty) (tr_obj_type_undeclared o ty)
  | ff_obj_no_class o ty c :
      maps_to (td_java_tys D) ty c -> obj_test c o = obj_no_class ->
      first_fault (t_obj o ty) (t_obj o ty) (tr_obj_no_class o ty c)
  | ff_obj_not_instance o ty c :
      maps_to (td_java_tys D) ty c -> obj_test c o = obj_not_instance ->
      first_fault (t_obj o ty) (t_obj o ty) (tr_obj_not_instance o ty c)
  | ff_obj_result o ty c :
      maps_to (td_java_tys D) ty c -> obj_test c o = obj_ok ->
      ~ sort_declared (s_ty ty) ->
      first_fault (t_obj o ty) (t_obj o ty) (tr_result_type_undeclared ty)
  (* typeside symbol *)
  | ff_sym_undeclared f args :
      no_key (sig_syms (td_sig D)) f ->
      first_fault (t_sym f args) (t_sym f args) (tr_sym_undeclared f)
  | ff_sym_arity f args dom cod :
      maps_to (sig_syms (td_sig D)) f (dom, cod) ->
      length dom <> length args ->
      first_fault (t_sym f args) (t_sym f args)
                  (tr_sym_arity f (length args) (length dom))
  | ff_sym_arg_fault f a1 u a2 d1 d d2 cod w r :
      (* the arguments before u are fine; u itself is rejected *)
      maps_to (sig_syms (td_sig D)) f (d1 ++ d :: d2, cod) ->
      length (d1 ++ d :: d2) = length (a1 ++ u :: a2) ->
      Forall2 (fun v e => has_sort v (s_ty e)) a1 d1 ->
      first_fault u w r ->
      first_fault (t_sym f (a1 ++ u :: a2)) w r
  | ff_sym_arg_sort f a1 u a2 d1 d d2 cod s :
      (* the arguments before u are fine; u has a sort, the wrong one *)
      maps_to (sig_syms (td_sig D)) f (d1 ++ d :: d2, cod) ->
      length (d1 ++ d :: d2) = length (a1 ++ u :: a2) ->
      Forall2 (fun v e => has_sort v (s_ty e)) a1 d1 ->
      has_sort u s -> s <> s_ty d ->
      first_fault (t_sym f (a1 ++ u :: a2)) (t_sym f (a1 ++ u :: a2))
                  (tr_sym_arg_sort f (length a1) s d)
  | ff_sym_result f args dom cod :
      maps_to (sig_syms (td_sig D)) f (dom, cod) ->
      Forall2 (fun v e => has_sort v (s_ty e)) args dom ->
      ~ sort_declared (s_ty cod) ->
      first_fault (t_sym f args) (t_sym f args)
                  (tr_result_type_undeclared cod)
  (* attribute *)
  | ff_att_undeclared a arg :
      no_key (td_atts D) a ->
      first_fault (t_att a arg) (t_att a arg) (tr_att_undeclared a)
  | ff_att_arg_fault a arg en ty w r :
      maps_to (td_atts D) a (en, ty) ->
      first_fault arg w r ->
      first_fault (t_att a arg) w r
  | ff_att_arg_sort a arg en ty s :
      maps_to (td_atts D) a (en, ty) ->
      has_sort arg s -> s <> s_en en ->
      first_fault (t_att a arg) (t_att a arg) (tr_att_arg_sort a s en)
  | ff_att_result a arg en ty :
      maps_to (td_atts D) a (en, ty) ->
      has_sort arg (s_en en) ->
      ~ sort_declared (s_ty ty) ->
      first_fault (t_att a arg) (t_att a arg) (tr_result_type_undeclared ty)
  (* foreign key *)
  | ff_fk_arg_fault k arg w r :
      first_fault arg w r ->
      first_fault (t_fk k arg) w r
  | ff_fk_arg_is_type k arg ty :
      has_sort arg (s_ty ty) ->
      first_fault (t_fk k arg) (t_fk k arg) (tr_fk_arg_is_type k ty)
  | ff_fk_undeclared k arg en :
      has_sort arg (s_en en) ->
      no_key (td_fks D) k ->
      first_fault (t_fk k arg) (t_fk k arg) (tr_fk_undeclared k)
  | ff_fk_arg_sort k arg en en1 en2 :
      has_sort arg (s_en en) ->
      maps_to (td_fks D) k (en1, en2) ->
      en <> en1 ->
      first_fault (t_fk k arg) (t_fk k arg) (tr_fk_arg_sort k en en1)
  | ff_fk_result k arg en1 en2 :
      has_sort arg (s_en en1) ->
      maps_to (td_fks D) k (en1, en2) ->
      ~ sort_declared (s_en en2) ->
      first_fault (t_fk k arg) (t_fk k arg) (tr_result_entity_undeclared en2)
  (* generator *)
  | ff_gen_undeclared g :
      no_key (td_gens D) g ->
      first_fault (t_gen g) (t_gen g) (tr_gen_undeclared g)
  | ff_gen_result g en :
      maps_to (td_gens D) g en ->
      ~ sort_declared (s_en en) ->
      first_fault (t_gen g) (t_gen g) (tr_result_entity_undeclared en)
  (* labelled null *)
  | ff_sk_undeclared s :
      no_key (td_sks D) s ->
      first_fault (t_sk s) (t_sk s) (tr_sk_undeclared s)
  | ff_sk_result s ty :
      maps_to (td_sks D) s ty ->
      ~ sort_declared (s_ty ty) ->
      first_fault (t_sk s) (t_sk s) (tr_result_type_undeclared ty).

  (* ---------------------------------------------------------------- *)
  (* The function. It needs to compare the things a term holds and the *)
  (* entities, and the given test of external values; nothing else.   *)
  (* ---------------------------------------------------------------- *)

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.

  (* Are two sorts the same sort?  CQL: Chc.equals. *)
  Definition sort_eqb (s1 s2 : srt) : bool :=
    match s1, s2 with
    | s_ty a, s_ty b => if Ty_eq_dec a b then true else false
    | s_en a, s_en b => if En_eq_dec a b then true else false
    | _, _ => false
    end.

  (* The last step of every case: the sort found for the term t must be
     a declared type or a declared entity. *)
  Definition check_declared (t : tm) (s : srt) : type_result :=
    match s with
    | s_ty ty =>
        if mem_dec Ty_eq_dec ty (sig_sorts (td_sig D)) then type_ok s
        else type_bad t (tr_result_type_undeclared ty)
    | s_en en =>
        if mem_dec En_eq_dec en (td_ens D) then type_ok s
        else type_bad t (tr_result_entity_undeclared en)
    end.

  (* The sort check.  CQL: Term.type. It goes down the term once, so it
     always ends; there is no step limit. *)
  Fixpoint term_type (t : tm) {struct t} : type_result :=
    match t with
    | t_var x =>
        match assoc_lookup V_eq_dec x ctxt, assoc_lookup V_eq_dec x ctxe with
        | Some _, Some _ => type_bad t (tr_var_collision x)
        | _, Some en => check_declared t (s_en en)
        | Some ty, None => check_declared t (s_ty ty)
        | None, None => type_bad t (tr_var_unbound x)
        end
    | t_obj o ty =>
        match assoc_lookup Ty_eq_dec ty (td_java_tys D) with
        | None => type_bad t (tr_obj_type_undeclared o ty)
        | Some c =>
            match obj_test c o with
            | obj_ok => check_declared t (s_ty ty)
            | obj_no_class => type_bad t (tr_obj_no_class o ty c)
            | obj_not_instance => type_bad t (tr_obj_not_instance o ty c)
            end
        end
    | t_sym f args =>
        match sig_lookup Sym_eq_dec (td_sig D) f with
        | None => type_bad t (tr_sym_undeclared f)
        | Some (dom, cod) =>
            if Nat.eqb (length dom) (length args) then
              (* arguments from left to right; i counts from 0 *)
              (fix check_args (i : nat) (us : list tm) (ds : list Ty)
                   {struct us} : type_result :=
                 match us, ds with
                 | u :: us', d :: ds' =>
                     match term_type u with
                     | type_bad w r => type_bad w r
                     | type_ok s =>
                         if sort_eqb s (s_ty d) then check_args (S i) us' ds'
                         else type_bad t (tr_sym_arg_sort f i s d)
                     end
                 | _, _ => check_declared t (s_ty cod)
                 end) 0 args dom
            else type_bad t (tr_sym_arity f (length args) (length dom))
        end
    | t_att a arg =>
        match assoc_lookup Att_eq_dec a (td_atts D) with
        | None => type_bad t (tr_att_undeclared a)
        | Some (en, ty) =>
            match term_type arg with
            | type_bad w r => type_bad w r
            | type_ok s =>
                if sort_eqb s (s_en en) then check_declared t (s_ty ty)
                else type_bad t (tr_att_arg_sort a s en)
            end
        end
    | t_fk k arg =>
        match term_type arg with
        | type_bad w r => type_bad w r
        | type_ok (s_ty ty) => type_bad t (tr_fk_arg_is_type k ty)
        | type_ok (s_en en) =>
            match assoc_lookup Fk_eq_dec k (td_fks D) with
            | None => type_bad t (tr_fk_undeclared k)
            | Some (en1, en2) =>
                if En_eq_dec en en1 then check_declared t (s_en en2)
                else type_bad t (tr_fk_arg_sort k en en1)
            end
        end
    | t_gen g =>
        match assoc_lookup Gen_eq_dec g (td_gens D) with
        | None => type_bad t (tr_gen_undeclared g)
        | Some en => check_declared t (s_en en)
        end
    | t_sk s =>
        match assoc_lookup Sk_eq_dec s (td_sks D) with
        | None => type_bad t (tr_sk_undeclared s)
        | Some ty => check_declared t (s_ty ty)
        end
    end.

End BaseTermType.

Arguments Build_term_decls {Ty En Sym Fk Att Gen Sk Cls} _ _ _ _ _ _ _.
Arguments td_sig {Ty En Sym Fk Att Gen Sk Cls} _.
Arguments td_java_tys {Ty En Sym Fk Att Gen Sk Cls} _.
Arguments td_ens {Ty En Sym Fk Att Gen Sk Cls} _.
Arguments td_atts {Ty En Sym Fk Att Gen Sk Cls} _.
Arguments td_fks {Ty En Sym Fk Att Gen Sk Cls} _.
Arguments td_gens {Ty En Sym Fk Att Gen Sk Cls} _.
Arguments td_sks {Ty En Sym Fk Att Gen Sk Cls} _.
Arguments tr_var_collision {V Ty En Sym Fk Att Gen Sk Obj Cls} x.
Arguments tr_var_unbound {V Ty En Sym Fk Att Gen Sk Obj Cls} x.
Arguments tr_obj_type_undeclared {V Ty En Sym Fk Att Gen Sk Obj Cls} o ty.
Arguments tr_obj_no_class {V Ty En Sym Fk Att Gen Sk Obj Cls} o ty c.
Arguments tr_obj_not_instance {V Ty En Sym Fk Att Gen Sk Obj Cls} o ty c.
Arguments tr_sym_undeclared {V Ty En Sym Fk Att Gen Sk Obj Cls} f.
Arguments tr_sym_arity {V Ty En Sym Fk Att Gen Sk Obj Cls} f given required.
Arguments tr_sym_arg_sort {V Ty En Sym Fk Att Gen Sk Obj Cls} f i got want.
Arguments tr_att_undeclared {V Ty En Sym Fk Att Gen Sk Obj Cls} a.
Arguments tr_att_arg_sort {V Ty En Sym Fk Att Gen Sk Obj Cls} a got want.
Arguments tr_fk_arg_is_type {V Ty En Sym Fk Att Gen Sk Obj Cls} k got.
Arguments tr_fk_undeclared {V Ty En Sym Fk Att Gen Sk Obj Cls} k.
Arguments tr_fk_arg_sort {V Ty En Sym Fk Att Gen Sk Obj Cls} k got want.
Arguments tr_gen_undeclared {V Ty En Sym Fk Att Gen Sk Obj Cls} g.
Arguments tr_sk_undeclared {V Ty En Sym Fk Att Gen Sk Obj Cls} s.
Arguments tr_result_type_undeclared {V Ty En Sym Fk Att Gen Sk Obj Cls} ty.
Arguments tr_result_entity_undeclared {V Ty En Sym Fk Att Gen Sk Obj Cls} en.
Arguments type_ok {V Ty En Sym Fk Att Gen Sk Obj Cls} s.
Arguments type_bad {V Ty En Sym Fk Att Gen Sk Obj Cls} at_term why.
Arguments sort_declared {Ty En Sym Fk Att Gen Sk Cls} D s.
Arguments has_sort {V Ty En Sym Fk Att Gen Sk Obj Cls} obj_test D ctxt ctxe _ _.
Arguments first_fault {V Ty En Sym Fk Att Gen Sk Obj Cls}
  obj_test D ctxt ctxe _ _ _.
Arguments sort_eqb {Ty En} Ty_eq_dec En_eq_dec s1 s2.
Arguments check_declared {V Ty En Sym Fk Att Gen Sk Obj Cls}
  D Ty_eq_dec En_eq_dec t s.
Arguments term_type {V Ty En Sym Fk Att Gen Sk Obj Cls}
  obj_test D ctxt ctxe
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec t.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_term_type.v). Statements only.        *)
(* ------------------------------------------------------------------ *)

(* Lookup returns exactly what the list maps the key to. *)
Definition assoc_lookup_correct : Prop :=
  forall (K X : Type) (K_eq_dec : forall x y : K, {x = y} + {x <> y})
         (l : list (K * X)) (k : K) (v : X),
    assoc_lookup K_eq_dec k l = Some v <-> maps_to l k v.

(* When no key is given two values, "maps k to v" is "(k, v) is an
   entry". *)
Definition maps_to_iff_in : Prop :=
  forall (K X : Type) (K_eq_dec : forall x y : K, {x = y} + {x <> y})
         (l : list (K * X)) (k : K) (v : X),
    keys_agree l -> (maps_to l k v <-> In (k, v) l).

(* A term has at most one sort. *)
Definition has_sort_unique : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (obj_test : Cls -> Obj -> obj_verdict)
         (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
         (ctxt : list (V * Ty)) (ctxe : list (V * En))
         (t : term V Ty Sym Fk Att Gen Sk Obj) (s1 s2 : sort Ty En),
    has_sort obj_test D ctxt ctxe t s1 ->
    has_sort obj_test D ctxt ctxe t s2 ->
    s1 = s2.

(* The check answers the sort s exactly when the term has sort s. *)
Definition term_type_correct : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (obj_test : Cls -> Obj -> obj_verdict)
         (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
         (ctxt : list (V * Ty)) (ctxe : list (V * En))
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (t : term V Ty Sym Fk Att Gen Sk Obj) (s : sort Ty En),
    term_type obj_test D ctxt ctxe V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec t = type_ok s
    <-> has_sort obj_test D ctxt ctxe t s.

(* Which rejection: the check rejects t at w for the reason r exactly
   when that is the first fault of t. *)
Definition term_type_first_fault : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (obj_test : Cls -> Obj -> obj_verdict)
         (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
         (ctxt : list (V * Ty)) (ctxe : list (V * En))
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (t w : term V Ty Sym Fk Att Gen Sk Obj)
         (r : type_reason V Ty En Sym Fk Att Gen Sk Obj Cls),
    term_type obj_test D ctxt ctxe V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec t = type_bad w r
    <-> first_fault obj_test D ctxt ctxe t w r.
