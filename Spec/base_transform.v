(* Piece base-transform: the data of a transform between two instance
   presentations (CQL: a literal transform).
   A transform from a source instance to a target instance gives
     - for each source generator, a term of the target instance;
     - for each source labelled null, a term of the target instance.
   The arrow is written source -> target, as in CQL. The paper and the
   Lean write the same data as a context morphism from the target's
   context to the source's context ("note the direction!"): one target
   term for each source variable.
   This file is the data, the reading of one image, and the replacing
   of generators and labelled nulls in a source term by their images
   (CQL: Transform.trans). Checking that the data has the right shape
   (same schema, every generator and null has an image of the right
   sort), checking that the source equations hold after translation,
   the identity transform and composition, imports, options, and the
   transforms CQL computes (sigma, delta,...) are other pieces.
   Sources: paper Def. `inst_collage`,
   `def:presented_algebra`, `def:context_morphism`, Example
   `ex:presented_transform`; Lean `AlgPresentation.Hom`, `CtxHom`; CQL
   `TransExpRaw` (parser, fields, `eval0`), `Transform`,
   `LiteralTransform`, `Transform.trans`.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_instance.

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

Section BaseTransform.

  (* What a transform is built from. Any eleven types.
       V    names of variables                   (CQL: String)
       Ty   types of the typeside, shared         (CQL: Ty)
       En   entities, shared                      (CQL: En)
       Sym  typeside function symbols, shared     (CQL: Sym)
       Fk   foreign keys, shared                  (CQL: Fk)
       Att  attributes, shared                    (CQL: Att)
       Gen1, Sk1   source generators, labelled nulls  (CQL: Gen1, Sk1)
       Gen2, Sk2   target generators, labelled nulls  (CQL: Gen2, Sk2)
       Obj  external values. LEFT OPEN, as in base_term.v and
            base_instance.v. *)
  Variables V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type.

  (* A term of the source instance, and one of the target instance. *)
  Let src_term : Type := inst_term V Ty Sym Fk Att Gen1 Sk1 Obj.
  Let dst_term : Type := inst_term V Ty Sym Fk Att Gen2 Sk2 Obj.

  (* A transform.
       tf_src   the source instance presentation.        CQL: src
       tf_dst   the target instance presentation.        CQL: dst
       tf_gens  source generator |-> its image, a term
                of the target instance.                  CQL: gens
       tf_sks   source labelled null |-> its image, a
                term of the target instance.             CQL: sks
     tf_gens and tf_sks are lists of (key, value) read with maps_to /
     assoc_lookup of base_term_type.v: the first entry of a key counts. *)
  Record transform : Type := Build_transform {
    tf_src  : inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj;
    tf_dst  : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj;
    tf_gens : list (Gen1 * dst_term);
    tf_sks  : list (Sk1 * dst_term)
  }.

  (* ---------------------------------------------------------------- *)
  (* Reading the images. None when the key has no entry.               *)
  (* ---------------------------------------------------------------- *)

  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.

  (* The image of a source generator.  CQL: gens().apply(g, en). *)
  Definition tf_gen_img (T : transform) (g : Gen1) : option dst_term :=
    assoc_lookup Gen1_eq_dec g (tf_gens T).

  (* The image of a source labelled null.  CQL: sks().apply(s, ty). *)
  Definition tf_sk_img (T : transform) (s : Sk1) : option dst_term :=
    assoc_lookup Sk1_eq_dec s (tf_sks T).

  (* ---------------------------------------------------------------- *)
  (* Applying a transform to a source term.  CQL: Transform.trans.     *)
  (* ---------------------------------------------------------------- *)

  (* Why applying a transform can fail: a generator or labelled null of
     the term has no image. CQL's `gens().apply` returns null there. *)
  Inductive tf_missing : Type :=
  | tfm_gen (g : Gen1)    (* this source generator has no image *)
  | tfm_sk  (s : Sk1).    (* this source labelled null has no image *)

  (* Replace every generator and labelled null of a source term by its
     image; keep every other part of the term. A variable and an
     external value are kept as they are; a function symbol, an
     attribute and a foreign key are kept and applied to the translated
     arguments. inl: the translated term. inr: the first generator or
     labelled null without an image, reading the term from left to
     right (arguments of a function symbol in order). *)
  Fixpoint tf_apply (T : transform) (t : src_term) {struct t}
    : dst_term + tf_missing :=
    match t with
    | t_var x => inl (t_var x)
    | t_obj o ty => inl (t_obj o ty)
    | t_fk k arg =>
        match tf_apply T arg with
        | inl a => inl (t_fk k a)
        | inr e => inr e
        end
    | t_att a arg =>
        match tf_apply T arg with
        | inl b => inl (t_att a b)
        | inr e => inr e
        end
    | t_sym f args =>
        match (fix go (xs : list src_term) {struct xs}
                 : list dst_term + tf_missing :=
                 match xs with
                 | [] => inl []
                 | x :: xs' =>
                     match tf_apply T x with
                     | inr e => inr e
                     | inl y =>
                         match go xs' with
                         | inl ys => inl (y :: ys)
                         | inr e => inr e
                         end
                     end
                 end) args with
        | inl ys => inl (t_sym f ys)
        | inr e => inr e
        end
    | t_gen g =>
        match tf_gen_img T g with
        | Some u => inl u
        | None => inr (tfm_gen g)
        end
    | t_sk s =>
        match tf_sk_img T s with
        | Some u => inl u
        | None => inr (tfm_sk s)
        end
    end.

End BaseTransform.

Arguments transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : clear implicits.
Arguments Build_transform {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _ _ _ _.
Arguments tf_src {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments tf_dst {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments tf_gens {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments tf_sks {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments tf_gen_img {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _ _ _.
Arguments tf_sk_img {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _ _ _.
Arguments tf_missing Gen1 Sk1 : clear implicits.
Arguments tfm_gen {Gen1 Sk1} g.
Arguments tfm_sk {Gen1 Sk1} s.
Arguments tf_apply {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _ _ _ _.
