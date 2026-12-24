(* Piece base-typeside-ext: the external values of a typeside, computed
   by Coq, standing in for CQL's external (Java/JavaScript) types.
   base_term.v and base_typeside.v leave the external values open as a
   type Obj with a decidable equality Obj_eq_dec passed in. This file
   says what such values are in this slice: a "value side", that is a
   Coq type of values, each value with its type, a boolean equality that
   is exactly equality, a printer, and, per type, an optional finite list
   of all values of that type.
   In this slice there are no external functions and no parsers: an
   external function symbol, if declared, is an ordinary typeside symbol
   with no meaning attached. Functions can be added later as further fields of the
   record, without changing the fields below.
   Sources: CQL Term.java/Head.java value equality and printing;
   CQL TypeSide.enumerate.*)

From Stdlib Require Import List String.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.

#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* The value side.                                                     *)
(* ------------------------------------------------------------------ *)

(* A value side over the types Ty of a typeside.
     val           the external values (CQL: the Java objects held by
                   Term.Obj).
     val_eqb       equality of two values, as a boolean.
     val_eqb_spec  val_eqb answers true exactly on equal values
                   (reflect is Corelib's Datatypes.reflect, in Set, so a
                   case on it computes).
     val_sort      the type a value belongs to.
     val_show      how a value is printed (CQL: obj().toString()).
     val_enum      for a type, Some l when l lists the values of that
                   type, None when they are not listed (for example
                   because there are infinitely many). *)
Record ValueSide (Ty : Type) : Type := Build_ValueSide {
  val : Type;
  val_eqb : val -> val -> bool;
  val_eqb_spec : forall a b : val, reflect (a = b) (val_eqb a b);
  val_sort : val -> Ty;
  val_show : val -> string;
  val_enum : Ty -> option (list val)
}.

Arguments Build_ValueSide {Ty} val val_eqb val_eqb_spec val_sort val_show val_enum.
Arguments val {Ty} v.
Arguments val_eqb {Ty} v _ _.
Arguments val_eqb_spec {Ty} v _ _.
Arguments val_sort {Ty} v _.
Arguments val_show {Ty} v _.
Arguments val_enum {Ty} v _.

(* Decidable equality of values. This is what is passed to base_term.v's
   term_eqb as Obj_eq_dec (with Obj:= val vs). It branches on the
   boolean val_eqb vs a b and uses val_eqb_spec only for the proof
   parts, so it computes to left or right whenever val_eqb computes,
   even when val_eqb_spec is an opaque (Qed) proof. *)
Definition val_eq_dec {Ty : Type} (vs : ValueSide Ty)
  : forall a b : val vs, {a = b} + {a <> b} :=
  fun a b =>
    (if val_eqb vs a b as c
        return (val_eqb vs a b = c -> {a = b} + {a <> b})
     then fun H : val_eqb vs a b = true =>
       left
         (match val_eqb_spec vs a b in reflect _ c
                return (c = true -> a = b) with
          | ReflectT _ p => fun _ => p
          | ReflectF _ _ => fun e : false = true =>
              False_ind (a = b)
                (match e in (_ = c) return (if c then False else True) with
                 | eq_refl => I
                 end)
          end H)
     else fun H : val_eqb vs a b = false =>
       right
         (match val_eqb_spec vs a b in reflect _ c
                return (c = false -> a <> b) with
          | ReflectT _ _ => fun e : true = false =>
              False_ind (a <> b)
                (match e in (_ = c) return (if c then True else False) with
                 | eq_refl => I
                 end)
          | ReflectF _ n => fun _ => n
          end H))
    eq_refl.

(* What val_enum promises when it gives a list: for that type, a value
   is in the list exactly when it has that type. None promises nothing.
   A condition on a value side, not a theorem: a value side used for an
   enumeration must meet it. *)
Definition val_enum_ok {Ty : Type} (vs : ValueSide Ty) : Prop :=
  forall (ty : Ty) (l : list (val vs)),
    val_enum vs ty = Some l ->
    forall v : val vs, In v l <-> val_sort vs v = ty.

(* Printing a value held in a term together with a type: the value,
   "@", the type, with no quoting. This is the unquoted form of CQL's
   Head.toString (Head.java:164-165, `obj() + "@" + ty()`). It is not
   CQL's quoting form: Term.toString with quote prints
   `Util.maybeQuote(obj().toString()) + "@" + ty()` (Term.java:757-758),
   which may put quotes around the value, and Util.maybeQuote is not
   followed here. The printer for types is passed in. *)
Definition val_show_at {Ty : Type} (vs : ValueSide Ty) (show_ty : Ty -> string)
    (v : val vs) (ty : Ty) : string :=
  String.append (val_show vs v) (String.append "@"%string (show_ty ty)).

(* The value side with no values at all, for a typeside with no
   external types (CQL: a CqlJs whose java_tys is empty). Every type is
   listed, as empty. *)
Definition vs_none (Ty : Type) : ValueSide Ty :=
  Build_ValueSide
    Empty_set
    (fun a _ => match a with end)
    (fun a _ => match a with end)
    (fun a => match a with end)
    (fun a => match a with end)
    (fun _ => Some []).

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_typeside_ext.v). Statements only.     *)
(* ------------------------------------------------------------------ *)

(* Two distinct values are never equal: val_eqb says false on them, and
   true on a value and itself. *)
Definition val_eqb_distinct : Prop :=
  forall (Ty : Type) (vs : ValueSide Ty) (a b : val vs),
    (a <> b -> val_eqb vs a b = false) /\ val_eqb vs a a = true.

(* Two value terms are the same term exactly when they hold the same
   value and the same type (CQL Term.equals2 on values, Term.java:1380-
   1381: same ty and obj().equals), when base_term.v's term_eqb is given
   val_eq_dec as its equality of values. In particular two terms holding
   distinct values are never the same term. *)
Definition val_term_eqb_iff : Prop :=
  forall (V Ty Sym Fk Att Gen Sk : Type) (vs : ValueSide Ty)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (o p : val vs) (ty ty' : Ty),
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec (val_eq_dec vs)
             (@t_obj V Ty Sym Fk Att Gen Sk (val vs) o ty)
             (@t_obj V Ty Sym Fk Att Gen Sk (val vs) p ty') = true
    <-> (o = p /\ ty = ty').

(* The value side with no values meets val_enum_ok. *)
Definition vs_none_enum_ok : Prop :=
  forall Ty : Type, val_enum_ok (vs_none Ty).
