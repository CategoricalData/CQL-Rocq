(* Piece base-translate: translate a term along a mapping.
   Given a mapping M from a source schema to a target schema, a term
   over the source (which may also hold variables, generators, labelled
   nulls and external values) becomes a term over the target:
     - a foreign key goes to its path, applied first to last, on the
       translated argument;
     - an attribute goes to its image term, with the translated argument
       put in for the image's one variable;
     - a typeside function symbol is kept, its arguments translated;
     - a variable, an external value, a generator, a labelled null are
       kept as they are.
   When a foreign key or attribute of the term has no image in M, the
   answer is the error value `tr_err`, naming that key; no term is made
   up. CQL fails with an exception there.
   Also here: single-variable substitution (`term_subst1`) and the
   passage of a schema term to a term with any generators and labelled
   nulls (`sch_term_lift`), both needed by the attribute case.
   Not here: whether the result is well sorted, translating equations
   or schemas, the shape check of a mapping, Sigma.
   Sources: CQL `Mapping.trans`, `Term.subst`, `Term.convert`,
   `MappingTest` Translation tests; paper Defs. substitution and ASig*;
   Lean `Term.translate`, `translateV`.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_typeside
  Spec.base_term_type Spec.base_schema Spec.base_mapping.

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
(* Single-variable substitution.                                       *)
(* ------------------------------------------------------------------ *)

Section Subst1.

  Variables V Ty Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  (* t[x:= u]: every occurrence of the variable x in t replaced by u.
     CQL: t.subst(Collections.singletonMap(x, u)).
       - the variable x gives u, which is not substituted again;
       - any other variable is kept;
       - a function symbol, attribute or foreign key is rebuilt with
         its substituted arguments;
       - a generator, a labelled null, an external value is kept. *)
  Fixpoint term_subst1 (x : V) (u : tm) (t : tm) {struct t} : tm :=
    match t with
    | t_var y => if V_eq_dec x y then u else t_var y
    | t_sym f args => t_sym f (map (term_subst1 x u) args)
    | t_att a arg => t_att a (term_subst1 x u arg)
    | t_fk k arg => t_fk k (term_subst1 x u arg)
    | t_gen g => t_gen g
    | t_sk s => t_sk s
    | t_obj o ty => t_obj o ty
    end.

End Subst1.

Arguments term_subst1 {V Ty Sym Fk Att Gen Sk Obj} _ _ _ _.

(* ------------------------------------------------------------------ *)
(* A schema term as a term with any generators and labelled nulls.     *)
(* ------------------------------------------------------------------ *)

Section Lift.

  Variables V Ty Sym Fk Att Gen Sk Obj : Type.

  (* The same term, read with generator type Gen and labelled-null type
     Sk. A schema term has neither (its types for them are Empty_set),
     so those two cases cannot occur.  CQL: convert(), an unchecked
     cast from Term<..., Void, Void>. *)
  Fixpoint sch_term_lift (t : sch_term V Ty Sym Fk Att Obj) {struct t}
    : term V Ty Sym Fk Att Gen Sk Obj :=
    match t with
    | t_var y => t_var y
    | t_sym f args => t_sym f (map sch_term_lift args)
    | t_att a arg => t_att a (sch_term_lift arg)
    | t_fk k arg => t_fk k (sch_term_lift arg)
    | t_gen g => match g with end
    | t_sk s => match s with end
    | t_obj o ty => t_obj o ty
    end.

End Lift.

Arguments sch_term_lift {V Ty Sym Fk Att Gen Sk Obj} _.

(* ------------------------------------------------------------------ *)
(* The foreign keys and attributes occurring in a term.                *)
(* ------------------------------------------------------------------ *)

Section Occurs.

  Variables V Ty Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  (* Every foreign key occurring in t, one entry per occurrence, in the
     order the translation meets them (argument before the key that
     holds it, a symbol's arguments left to right). *)
  Fixpoint term_fks (t : tm) {struct t} : list Fk :=
    match t with
    | t_var _ => []
    | t_sym _ args => flat_map term_fks args
    | t_att _ arg => term_fks arg
    | t_fk k arg => term_fks arg ++ [k]
    | t_gen _ => []
    | t_sk _ => []
    | t_obj _ _ => []
    end.

  (* Every attribute occurring in t, in the same order. *)
  Fixpoint term_atts (t : tm) {struct t} : list Att :=
    match t with
    | t_var _ => []
    | t_sym _ args => flat_map term_atts args
    | t_att a arg => term_atts arg ++ [a]
    | t_fk _ arg => term_atts arg
    | t_gen _ => []
    | t_sk _ => []
    | t_obj _ _ => []
    end.

End Occurs.

Arguments term_fks {V Ty Sym Fk Att Gen Sk Obj} _.
Arguments term_atts {V Ty Sym Fk Att Gen Sk Obj} _.

(* ------------------------------------------------------------------ *)
(* Translation.                                                        *)
(* ------------------------------------------------------------------ *)

Section Translate.

  (* V, Ty, Sym, En1, Fk1, Att1, En2, Fk2, Att2, Obj as in
     base_mapping.v; Gen, Sk the generators and labelled nulls the term
     may hold, kept unchanged. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).

  (* Why there is no translated term. *)
  Inductive trans_error : Type :=
  | te_no_fk_image (k : Fk1)
      (* the foreign key k occurs in the term and has no entry in
         map_fks (CQL: fks.get(k) is null) *)
  | te_no_att_image (a : Att1).
      (* the attribute a occurs in the term and has no entry in
         map_atts (CQL: atts.get(a) is null) *)

  (* The answer of the translation. *)
  Inductive trans_result : Type :=
  | tr_ok (t : tm2)
  | tr_err (e : trans_error).

  (* A path applied to a term, first foreign key innermost:
     apply_path [k1;...; kn] t = kn(...(k1(t))).
     CQL: for (Fk2 fk: path) ret = Term.Fk(fk, ret). *)
  Definition apply_path (path : list Fk2) (t : tm2) : tm2 :=
    fold_left (fun r k => t_fk k r) path t.

  (* Translate t along M.  CQL: Mapping.trans(Term).
     The argument of a foreign key or attribute is translated before
     the key is looked up, and the arguments of a function symbol are
     translated left to right; the first missing image met in that
     order is the one reported. *)
  Fixpoint map_trans_term (M : mp) (t : tm1) {struct t} : trans_result :=
    match t with
    | t_var x => tr_ok (t_var x)
    | t_obj o ty => tr_ok (t_obj o ty)
    | t_gen g => tr_ok (t_gen g)
    | t_sk s => tr_ok (t_sk s)
    | t_fk k arg =>
        match map_trans_term M arg with
        | tr_err e => tr_err e
        | tr_ok r =>
            match map_fk_img Fk1_eq_dec M k with
            | None => tr_err (te_no_fk_image k)
            | Some (_, path) => tr_ok (apply_path path r)
            end
        end
    | t_att a arg =>
        match map_trans_term M arg with
        | tr_err e => tr_err e
        | tr_ok r =>
            match map_att_img Att1_eq_dec M a with
            | None => tr_err (te_no_att_image a)
            | Some img =>
                tr_ok (term_subst1 V_eq_dec (ai_var img) r
                         (sch_term_lift (ai_term img)))
            end
        end
    | t_sym f args =>
        match (fix trans_args (l : list tm1) {struct l}
                 : sum (list tm2) trans_error :=
                 match l with
                 | [] => inl []
                 | x :: l' =>
                     match map_trans_term M x with
                     | tr_err e => inr e
                     | tr_ok r =>
                         match trans_args l' with
                         | inr e => inr e
                         | inl rs => inl (r :: rs)
                         end
                     end
                 end) args with
        | inr e => tr_err e
        | inl rs => tr_ok (t_sym f rs)
        end
    end.

End Translate.

Arguments te_no_fk_image {Fk1 Att1} k.
Arguments te_no_att_image {Fk1 Att1} a.
Arguments tr_ok {V Ty Sym Fk1 Att1 Fk2 Att2 Gen Sk Obj} t.
Arguments tr_err {V Ty Sym Fk1 Att1 Fk2 Att2 Gen Sk Obj} e.
Arguments apply_path {V Ty Sym Fk2 Att2 Gen Sk Obj} _ _.
Arguments map_trans_term
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _ _ _.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_translate.v). Statements only.        *)
(* ------------------------------------------------------------------ *)

(* An error is reported only for a key that really has no image. *)
Definition map_trans_term_error_true : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : term V Ty Sym Fk1 Att1 Gen Sk Obj)
         (e : trans_error Fk1 Att1),
    map_trans_term (Gen := Gen) (Sk := Sk)
      V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_err e ->
    match e with
    | te_no_fk_image k => map_fk_img Fk1_eq_dec M k = None
    | te_no_att_image a => map_att_img Att1_eq_dec M a = None
    end.

(* When every foreign key and every attribute occurring in t has an
   image in M, the translation gives a term. *)
Definition map_trans_term_ok_if_images : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : term V Ty Sym Fk1 Att1 Gen Sk Obj),
    (forall k, In k (term_fks t) ->
       exists img, map_fk_img Fk1_eq_dec M k = Some img) ->
    (forall a, In a (term_atts t) ->
       exists img, map_att_img Att1_eq_dec M a = Some img) ->
    exists t',
      map_trans_term (Gen := Gen) (Sk := Sk)
        V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok t'.

(* When some foreign key or some attribute occurring in t has no image
   in M, the translation gives an error, not a term. *)
Definition map_trans_term_err_if_missing : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : term V Ty Sym Fk1 Att1 Gen Sk Obj),
    ((exists k, In k (term_fks t) /\ map_fk_img Fk1_eq_dec M k = None) \/
     (exists a, In a (term_atts t) /\ map_att_img Att1_eq_dec M a = None)) ->
    exists e,
      map_trans_term (Gen := Gen) (Sk := Sk)
        V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_err e.
