(* Shared helpers for the examples of piece base-schema. Not an example
   by itself; the other base_schema_*.v files import it.
   Nothing here is used by the spec; nothing here is trusted by it.

   Contents
   1. Builders for schema terms over string names (variables, types,
      entities, symbols and external values are strings; the foreign key
      and attribute types Fk, Att are left open, so that both CQL's
      per-entity names (En * name) and plain global names can be used).
   2. sch_decls: the declarations a schema hands to term_type of
      Spec/base_term_type.v, built straight from its five fields, and
      eq_sorts: the sort of each side of each schema equation, each in
      the one-variable entity context (sch_eq_var, sch_eq_en). This is
      NOT the check of a schema (that is piece base-schema-check); it
      only shows the data can be fed to the term check as it is, and
      lets the examples say which equations are path equations (entity
      sort) and which observation equations (type sort).
   3. no_gen_sk: a schema term holds no generator and no labelled null.
      Proved true of every schema term.
   4. Counts of the five fields. *)

From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* Equality test on the empty type. *)
Definition empty_dec : forall x y : Empty_set, {x = y} + {x <> y}.
Proof. intros []. Defined.

(* Equality test on (entity, name) pairs: CQL's Fk and Att keys. *)
Definition pair_dec : forall x y : string * string, {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.

(* A stand-in for the Java class test: only java.lang.String and
   java.lang.Integer exist; every value is an instance. *)
Definition jtest (c : string) (o : string) : obj_verdict :=
  if string_dec c "java.lang.String" then obj_ok
  else if string_dec c "java.lang.Integer" then obj_ok
  else obj_no_class.

(* A typeside over strings with plain string symbols. *)
Abbreviation TS := (typeside string string string string).

Definition mk_ts (tys : list string)
           (syms : list (string * (list string * string)))
           (eqs : list (ts_eq string string string string)) : TS :=
  Build_typeside (Build_base_sig tys syms) eqs.

Section Kit.
  Variables Fk Att : Type.
  Variable Fk_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_dec : forall x y : Att, {x = y} + {x <> y}.

  Local Abbreviation SCH := (schema string string string string Fk Att string).
  Local Abbreviation ST := (sch_term string string string Fk Att string).
  Local Abbreviation EQ := (sch_eq string string string string Fk Att string).
  Local Abbreviation RES :=
    (type_result string string string string Fk Att Empty_set Empty_set
                 string string).

  (* 1. Builders. *)
  Definition sv (x : string) : ST := t_var _ _ _ _ _ _ _ _ x.
  Definition sap (f : string) (args : list ST) : ST := t_sym _ _ _ _ _ _ _ _ f args.
  Definition sc (f : string) : ST := sap f [].
  Definition sfk (k : Fk) (t : ST) : ST := t_fk _ _ _ _ _ _ _ _ k t.
  Definition satt (a : Att) (t : ST) : ST := t_att _ _ _ _ _ _ _ _ a t.
  Definition sob (o ty : string) : ST := t_obj _ _ _ _ _ _ _ _ o ty.

  (* forall (x: en). lhs = rhs *)
  Definition mkeq (x en : string) (l r : ST) : EQ := Build_sch_eq x en l r.

  (* A path equation written CQL's way, "En.k1.k2 = En.k3": the variable
     is "v" (the name SchExpRaw.eval0 gives it) and the path is folded
     onto it from the left. *)
  Definition path (ks : list Fk) : ST :=
    fold_left (fun t k => sfk k t) ks (sv "v").
  Definition peq (en : string) (l r : list Fk) : EQ := mkeq "v" en (path l) (path r).

  (* 2. The declarations of a schema, and the sorts of its equations. *)
  Definition sch_decls (S : SCH) (java : list (string * string))
    : term_decls string string string Fk Att Empty_set Empty_set string :=
    Build_term_decls (ts_sig (sch_ts S)) java (sch_ens S) (sch_atts S)
                     (sch_fks S) [] [].

  Definition eq_side (S : SCH) (java : list (string * string)) (e : EQ)
             (t : ST) : RES :=
    term_type jtest (sch_decls S java) [] [(sch_eq_var e, sch_eq_en e)]
              string_dec string_dec string_dec string_dec Fk_dec Att_dec
              empty_dec empty_dec t.

  Definition eq_sorts (S : SCH) (java : list (string * string))
    : list (RES * RES) :=
    map (fun e => (eq_side S java e (sch_eq_lhs e),
                   eq_side S java e (sch_eq_rhs e)))
        (sch_eqs S).

  (* What kind of equation the two sides make: the common sort of the
     two sides (for a path equation, the entity the paths END at, not
     the entity of the variable). *)
  Inductive kind : Type :=
  | k_path (en : string)  (* both sides have this entity sort *)
  | k_obs (ty : string)   (* both sides have this type sort *)
  | k_other.              (* a side has no sort, or the two differ *)

  Definition kind_of (r : RES * RES) : kind :=
    match r with
    | (type_ok (s_en a), type_ok (s_en b)) =>
        if string_dec a b then k_path a else k_other
    | (type_ok (s_ty a), type_ok (s_ty b)) =>
        if string_dec a b then k_obs a else k_other
    | _ => k_other
    end.

  Definition kinds (S : SCH) (java : list (string * string)) : list kind :=
    map kind_of (eq_sorts S java).

  (* 4. Sizes, in CQL's Schema.size() order: ens, atts, fks, eqs. *)
  Definition counts (S : SCH) : nat * nat * nat * nat :=
    (List.length (sch_ens S), List.length (sch_atts S), List.length (sch_fks S),
     List.length (sch_eqs S)).

  (* Lookups with the first-entry reading of maps_to. *)
  Definition fk_lookup (S : SCH) (k : Fk) := assoc_lookup Fk_dec k (sch_fks S).
  Definition att_lookup (S : SCH) (a : Att) := assoc_lookup Att_dec a (sch_atts S).
End Kit.

Arguments sv {Fk Att} x.
Arguments sap {Fk Att} f args.
Arguments sc {Fk Att} f.
Arguments sfk {Fk Att} k t.
Arguments satt {Fk Att} a t.
Arguments sob {Fk Att} o ty.
Arguments mkeq {Fk Att} x en l r.
Arguments path {Fk Att} ks.
Arguments peq {Fk Att} en l r.
Arguments sch_decls {Fk Att} S java.
Arguments eq_side {Fk Att} Fk_dec Att_dec S java e t.
Arguments eq_sorts {Fk Att} Fk_dec Att_dec S java.
Arguments kind_of {Fk Att} r.
Arguments kinds {Fk Att} Fk_dec Att_dec S java.
Arguments counts {Fk Att} S.
Arguments fk_lookup {Fk Att} Fk_dec S k.
Arguments att_lookup {Fk Att} Att_dec S a.

(* ------------------------------------------------------------------ *)
(* 3. A schema term holds no generator and no labelled null.           *)
(* ------------------------------------------------------------------ *)

Fixpoint no_gen_sk {V Ty Sym Fk Att Gen Sk Obj : Type}
         (t : term V Ty Sym Fk Att Gen Sk Obj) : bool :=
  match t with
  | t_var _ _ _ _ _ _ _ _ _ => true
  | t_obj _ _ _ _ _ _ _ _ _ _ => true
  | t_att _ _ _ _ _ _ _ _ _ a => no_gen_sk a
  | t_fk _ _ _ _ _ _ _ _ _ a => no_gen_sk a
  | t_sym _ _ _ _ _ _ _ _ _ args =>
      (fix go (l : list (term V Ty Sym Fk Att Gen Sk Obj)) : bool :=
         match l with
         | [] => true
         | a :: l' => no_gen_sk a && go l'
         end) args
  | t_gen _ _ _ _ _ _ _ _ _ | t_sk _ _ _ _ _ _ _ _ _ => false
  end.

Lemma sch_term_no_gen_sk :
  forall (V Ty Sym Fk Att Obj : Type) (t : sch_term V Ty Sym Fk Att Obj),
    no_gen_sk t = true.
Proof.
  intros V Ty Sym Fk Att Obj. unfold sch_term.
  fix F 1. intros t.
  destruct t as [x | f args | a arg | k arg | g | s | o ty]; simpl.
  - reflexivity.
  - revert args. fix G 1. intros [| a l]; simpl.
    + reflexivity.
    + rewrite (F a). apply G.
  - apply F.
  - apply F.
  - destruct g.
  - destruct s.
  - reflexivity.
Qed.
