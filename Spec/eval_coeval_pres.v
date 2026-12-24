(* Piece eval-coeval-pres: co-eval, the presentation.
   Given a query Q: S -> T (rel_query.v) and an instance J on T, given
   as its schema JS, its saturated tables JT (base_saturate.v) and its
   type algebra JA (base_talg.v), build the presentation over S of
   coeval Q J the way CQL's CoEvalInstance constructor builds the
   collage it hands to saturation:
     - generators: for each entity t of J's schema, each row j of J at
       t, each entity-sorted FROM variable v: s of t's block, the
       generator (v, j, t) of entity s (one copy of the block per row);
     - labelled nulls: J's type-algebra generators y (tagged inr y),
       then for each t, j, each type-sorted FROM variable v: ty of t's
       block, the null inl (v, j, t) of type ty;
     - equations, in CQL's order: each equation of J's type algebra
       (nulls tagged inr); then for each t, each row j: the block's
       WHERE equations copied to (_, j, t); for each foreign key
       fk: t -> tt of J's schema and each FROM variable v0 of tt's
       block, v0 at the row fk(j) equals Q's image of v0 under fk copied
       to (_, j, t); for each attribute att of t, J's value of att at j
       equals Q's return term for att copied to (_, j, t).
     An equation whose two sides are the same term is left out (CQL:
     isRefl).
   The presentation is over Q's source schema (CQL: schema() = Q.src).
   Every lookup that can fail (a block, a foreign-key transform, an
   image, a return term, a foreign key or attribute value of J) gives
   an error value naming it, never a made-up answer. Nothing here loops:
   no step limit.
   Not here: the wrong-schema refusals (eval-coeval-check); saturating
   the presentation into tables, validating it, consistency
   (eval-coeval); the checks that make every block, clause and return
   term present (eval-query-check); display names (printGen, printSk);
   options; the aggregation refusal ("Cannot co-eval with aggregation"),
   since rel_query holds no aggregates.
   Sources: CQL CoEvalInstance
   constructor, lines 57-294; Query, Frozen, LiteralTransform, Algebra,
   TAlg, Term.mapGenSk, Term.upTalg; paper Lambda_M, 8-double_cat.tex
   and 2-equipments.tex; Lean Bimodule.Lambda.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_instance
  Spec.base_transform Spec.base_saturate Spec.base_talg Spec.rel_query.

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
(* Generators and labelled nulls of the result.                        *)
(* ------------------------------------------------------------------ *)

(* A generator of coeval Q J: a FROM variable v, a row j of J, a target
   entity t, written (v, j, t).  CQL: Triple<String, X, En2> (first =
   v, second = j, third = t), X being J's row ids (here the row ids of
   base_saturate.v). Equal when all three parts are (Triple.equals). *)
Definition ce_gen (V En2 : Type) : Type := (V * nat * En2)%type.

(* A labelled null of coeval Q J: inl (v, j, t), the copy at row j of
   the type-sorted FROM variable v of t's block; or inr y, a generator y
   of J's type algebra (base_talg.v talg_gen: one of J's labelled nulls
   or a value x.att).  CQL: Chc<Triple<String, X, En2>, Y>, inLeft /
   inRight; equal when on the same side with equal contents
   (Chc.equals). *)
Definition ce_sk (V En2 Sk Att2 : Type) : Type :=
  (ce_gen V En2 + talg_gen Sk Att2)%type.

Definition ce_gen_eq_dec {V En2 : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (x y : ce_gen V En2) : {x = y} + {x <> y}.
Proof.
  unfold ce_gen.
  decide equality; first [ apply En2_eq_dec | decide equality;
    first [ apply PeanoNat.Nat.eq_dec | apply V_eq_dec ] ].
Defined.

Definition ce_sk_eq_dec {V En2 Sk Att2 : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (x y : ce_sk V En2 Sk Att2) : {x = y} + {x <> y}.
Proof.
  unfold ce_sk.
  decide equality;
    first [ apply (ce_gen_eq_dec V_eq_dec En2_eq_dec)
          | apply (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) ].
Defined.

(* ------------------------------------------------------------------ *)
(* Renaming the parts of a term.  CQL: Term.map (tyf and symf the      *)
(* identity), and its special case Term.mapGenSk.                      *)
(* ------------------------------------------------------------------ *)

(* Replace every foreign key, attribute, generator and labelled null of
   t by its image under ff, fa, fg, fs; keep variables, typeside
   symbols (applied to the renamed arguments, in order) and external
   values.  CQL: Term.map(identity, identity, fkf, attf, genf, skf). *)
Fixpoint ce_term_map {V Ty Sym Fk Att Gen Sk Fk' Att' Gen' Sk' Obj : Type}
    (ff : Fk -> Fk') (fa : Att -> Att') (fg : Gen -> Gen') (fs : Sk -> Sk')
    (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t}
    : term V Ty Sym Fk' Att' Gen' Sk' Obj :=
  match t with
  | t_var x => t_var x
  | t_sym f args =>
      t_sym f ((fix go (l : list (term V Ty Sym Fk Att Gen Sk Obj))
                 : list (term V Ty Sym Fk' Att' Gen' Sk' Obj) :=
                 match l with
                 | [] => []
                 | u :: l' => ce_term_map ff fa fg fs u :: go l'
                 end) args)
  | t_att a arg => t_att (fa a) (ce_term_map ff fa fg fs arg)
  | t_fk k arg => t_fk (ff k) (ce_term_map ff fa fg fs arg)
  | t_gen g => t_gen (fg g)
  | t_sk s => t_sk (fs s)
  | t_obj o ty => t_obj o ty
  end.

(* The image of an entity-sorted FROM variable under a foreign key's
   clause, with each generator renamed by fg.  CQL's type for this image
   is Term<Void, En1, Void, Fk1, Void, String, Void>: it holds only
   variables, foreign keys and generators, and CoEvalInstance maps it
   with Util::abort on labelled nulls. A term with any other part (a
   labelled null, an attribute, a typeside symbol, an external value)
   is not such an image: None. *)
Fixpoint ce_ent_image {V Ty Sym Fk Att Gen Sk Gen' Sk' Obj : Type}
    (fg : Gen -> Gen') (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t}
    : option (term V Ty Sym Fk Att Gen' Sk' Obj) :=
  match t with
  | t_var x => Some (t_var x)
  | t_gen g => Some (t_gen (fg g))
  | t_fk k arg =>
      match ce_ent_image fg arg with
      | Some a => Some (t_fk k a)
      | None => None
      end
  | _ => None
  end.

(* ------------------------------------------------------------------ *)
(* Why there is no presentation.                                       *)
(* ------------------------------------------------------------------ *)

(* ce_no_block t            the target entity t, at which J has a row,
                            has no block in Q (CQL: Q.ens.get(t) is
                            null)
   ce_fk_missing fk m       the transform of the foreign key fk cannot
                            be built: rel_query.q_fk_transform's reason
                            (CQL: Q.fks.get(fk) is null)
   ce_fk_no_gen_image fk v  the entity-sorted FROM variable v of the
                            block fk comes from has no image in fk's
                            clause (CQL: fk0.gens().apply(v0, k) is
                            null)
   ce_fk_gen_image_shape fk v u
                            v's image u holds a part other than
                            variables, foreign keys and generators
                            (CQL's type for the image has none)
   ce_fk_no_sk_image fk v   the type-sorted FROM variable v has no
                            image in fk's clause (CQL:
                            fk0.sks().apply(v0, k) is null)
   ce_no_fk_row fk j        J's tables give no row for fk at row j
                            (CQL: J.algebra().fk(fk, j))
   ce_no_return att         the attribute att has no return term in Q
                            (CQL: Q.atts.get(att) is null)
   ce_no_att_value j att    j.att is not a generator of J's type
                            algebra (CQL: J.algebra().att(att, j)) *)
Inductive coeval_error (V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type) : Type :=
| ce_no_block (t : En2)
| ce_fk_missing (fk : Fk2) (m : q_missing En2 Fk2)
| ce_fk_no_gen_image (fk : Fk2) (v : V)
| ce_fk_gen_image_shape (fk : Fk2) (v : V) (u : q_term V Ty Sym Fk1 Att1 Obj)
| ce_fk_no_sk_image (fk : Fk2) (v : V)
| ce_no_fk_row (fk : Fk2) (j : nat)
| ce_no_return (att : Att2)
| ce_no_att_value (j : nat) (att : Att2).

Arguments ce_no_block {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj} t.
Arguments ce_fk_missing {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj} fk m.
Arguments ce_fk_no_gen_image {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj} fk v.
Arguments ce_fk_gen_image_shape {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj} fk v u.
Arguments ce_fk_no_sk_image {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj} fk v.
Arguments ce_no_fk_row {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj} fk j.
Arguments ce_no_return {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj} att.
Arguments ce_no_att_value {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj} j att.

(* The answer: the presentation over S, or the first lookup that
   failed. *)
Inductive coeval_result (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Sk Obj : Type)
  : Type :=
| ce_ok (P : inst_pres V Ty En1 Sym Fk1 Att1 (ce_gen V En2)
                       (ce_sk V En2 Sk Att2) Obj)
| ce_err (e : coeval_error V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj).

Arguments ce_ok {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Sk Obj} P.
Arguments ce_err {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Sk Obj} e.

(* Apply f to each element in order and join the answers; the first
   error is passed on. *)
Fixpoint ce_all {A B E : Type} (f : A -> list B + E) (l : list A)
    : list B + E :=
  match l with
  | [] => inl []
  | a :: l' =>
      match f a with
      | inr e => inr e
      | inl bs =>
          match ce_all f l' with
          | inr e => inr e
          | inl cs => inl (bs ++ cs)
          end
      end
  end.

(* ------------------------------------------------------------------ *)
(* Co-eval.                                                            *)
(* ------------------------------------------------------------------ *)

Section CoEval.

  (* V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S (Q's source);
     En2, Fk2, Att2 those of T (Q's target, J's schema); Gen, Sk the
     generators and labelled nulls of J's presentation. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  (* CQL compares all of these with equals (map keys, Term.equals). *)
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation QRY := (query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation BLK := (q_block V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation qtm := (q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation SCH2 := (schema V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation tables := (sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att2 Obj).
  Local Abbreviation G := (ce_gen V En2).
  Local Abbreviation K := (ce_sk V En2 Sk Att2).
  Local Abbreviation rtm := (term V Ty Sym Fk1 Att1 G K Obj).
  Local Abbreviation req := (inst_eq V Ty Sym Fk1 Att1 G K Obj).
  Local Abbreviation err := (coeval_error V Ty Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation res := (coeval_result V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Sk Obj).

  (* ---------------------------------------------------------------- *)
  (* The renamings CoEvalInstance uses.                                *)
  (* ---------------------------------------------------------------- *)

  (* A term of t's block copied to row j: generator x becomes (x, j, t),
     labelled null x becomes inl (x, j, t).  CQL: mapGenSk(x -> new
     Triple<>(x, j, t), x -> Chc.inLeft(new Triple<>(x, j, t))). *)
  Definition ce_copy (j : nat) (t : En2) (u : qtm) : rtm :=
    ce_term_map (fun k => k) (fun a => a)
      (fun x => (x, j, t) : G) (fun x => inl (x, j, t) : K) u.

  (* A term of J's type algebra as a term of the result: generator y
     becomes the labelled null inr y.  CQL: Term.upTalg(eq.mapGenSk(
     Util.voidFn(), Chc::inRight)), and the same for J.algebra().att
     (map with Chc::inRight on labelled nulls). *)
  Definition ce_up (y : ttm) : rtm :=
    ce_term_map (fun e : Empty_set => match e with end)
      (fun e : Empty_set => match e with end)
      (fun e : Empty_set => match e with end)
      (fun s => inr s : K) y.

  (* Are two terms of the result the same term?  CQL: lhs.equals(rhs)
     (isRefl). *)
  Definition ce_term_eqb (l r : rtm) : bool :=
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec)
      Obj_eq_dec l r.

  (* CQL: `if (!isRefl(a)) col.eqs().add(a);` *)
  Definition ce_eq_if (l r : rtm) : list req :=
    if ce_term_eqb l r then [] else [Build_inst_eq l r].

  (* The block of the target entity t.  CQL: Q.ens.get(t). *)
  Definition ce_block (Q : QRY) (t : En2) : BLK + err :=
    match q_block_of En2_eq_dec Q t with
    | Some b => inl b
    | None => inr (ce_no_block t)
    end.

  (* For each entity t of J's schema in order and each row j of J at t
     (J's order), f t j; answers joined in that order.  CQL: `for (En2 t
: J.schema().ens) for (X j: J.algebra().en(t))`. *)
  Definition ce_per_row {B : Type} (JS : SCH2) (JT : tables)
      (f : En2 -> nat -> list B + err) : list B + err :=
    ce_all (fun t => ce_all (fun j => f t j) (sat_en En2_eq_dec JT t))
           (sch_ens JS).

  (* ---------------------------------------------------------------- *)
  (* Generators and labelled nulls (CQL lines 78-97).                  *)
  (* ---------------------------------------------------------------- *)

  (* Family 2, generators: (v, j, t) of entity s for each entity-sorted
     FROM variable v: s of t's block.  CQL lines 88-91. *)
  Definition ce_row_gens (Q : QRY) (t : En2) (j : nat)
      : list (G * En1) + err :=
    match ce_block Q t with
    | inr e => inr e
    | inl b => inl (map (fun p => ((fst p, j, t) : G, snd p))
                        (qb_gens_of (qb_from b)))
    end.

  (* Family 2, labelled nulls: inl (v, j, t) of type ty for each
     type-sorted FROM variable v: ty of t's block.  CQL lines 92-95. *)
  Definition ce_row_sks (Q : QRY) (t : En2) (j : nat)
      : list (K * Ty) + err :=
    match ce_block Q t with
    | inr e => inr e
    | inl b => inl (map (fun p => (inl (fst p, j, t) : K, snd p))
                        (qb_sks_of (qb_from b)))
    end.

  (* Family 1: J's type-algebra generators y, tagged inr y, with their
     types.  CQL lines 81-85. *)
  Definition ce_talg_sks (JA : ta) : list (K * Ty) :=
    map (fun p => (inr (fst p) : K, snd p)) (talg_sks JA).

  (* ---------------------------------------------------------------- *)
  (* Equations (CQL lines 98-259).                                     *)
  (* ---------------------------------------------------------------- *)

  (* Family 3: each equation of J's type algebra, nulls tagged inr.
     CQL lines 99-112. *)
  Definition ce_talg_eqs (JA : ta) : list req :=
    flat_map (fun e => ce_eq_if (ce_up (fst e)) (ce_up (snd e))) (talg_eqs JA).

  (* Family 4: the WHERE equations of t's block b, copied to row j.
     CQL lines 118-133. *)
  Definition ce_where_eqs (b : BLK) (t : En2) (j : nat) : list req :=
    flat_map (fun w => ce_eq_if (ce_copy j t (ieq_lhs w)) (ce_copy j t (ieq_rhs w)))
             (qb_where b).

  (* Family 5: the foreign key fk: t -> tt of J's schema, at row j.
     With T the transform of fk (from tt's block to t's block):
       for each entity-sorted FROM variable v0 of tt's block,
         (v0, fk(j), tt) = (v0's image, copied to (_, j, t));
       then for each type-sorted FROM variable v0 of tt's block,
         inl (v0, fk(j), tt) = (v0's image, copied to (_, j, t)).
     Within one variable the image is read before J's row fk(j), as in
     CQL (rhs before lhs).  CQL lines 137-227. *)
  Definition ce_fk_eqs (JT : tables) (Q : QRY) (t : En2) (j : nat)
      (fk : Fk2) (tt : En2) : list req + err :=
    match q_fk_transform En2_eq_dec Fk2_eq_dec Q fk with
    | inr m => inr (ce_fk_missing fk m)
    | inl T =>
        let gen_eq (p : V * En1) : list req + err :=
          let v0 := fst p in
          match tf_gen_img V_eq_dec T v0 with
          | None => inr (ce_fk_no_gen_image fk v0)
          | Some u =>
              match ce_ent_image (Sk' := K) (fun x => (x, j, t) : G) u with
              | None => inr (ce_fk_gen_image_shape fk v0 u)
              | Some rhs =>
                  match sat_fk Fk2_eq_dec JT fk j with
                  | None => inr (ce_no_fk_row fk j)
                  | Some j' => inl (ce_eq_if (t_gen ((v0, j', tt) : G)) rhs)
                  end
              end
          end in
        let sk_eq (p : V * Ty) : list req + err :=
          let v0 := fst p in
          match tf_sk_img V_eq_dec T v0 with
          | None => inr (ce_fk_no_sk_image fk v0)
          | Some u =>
              match sat_fk Fk2_eq_dec JT fk j with
              | None => inr (ce_no_fk_row fk j)
              | Some j' =>
                  inl (ce_eq_if (t_sk (inl (v0, j', tt) : K)) (ce_copy j t u))
              end
          end in
        match ce_all gen_eq (inst_gens (tf_src T)) with
        | inr e => inr e
        | inl gs =>
            match ce_all sk_eq (inst_sks (tf_src T)) with
            | inr e => inr e
            | inl ss => inl (gs ++ ss)
            end
        end
    end.

  (* Family 6: the attribute att of t, at row j:
       J's value of att at j (nulls tagged inr)
         = Q's return term for att, copied to (_, j, t).
     The return term is looked up before J's value, as in CQL.
     CQL lines 228-255. *)
  Definition ce_att_eqs (JA : ta) (Q : QRY) (t : En2) (j : nat) (att : Att2)
      : list req + err :=
    match q_att_of Att2_eq_dec Q att with
    | None => inr (ce_no_return att)
    | Some r =>
        match talg_att_value Att2_eq_dec Sk_eq_dec JA j att with
        | None => inr (ce_no_att_value j att)
        | Some y => inl (ce_eq_if (ce_up y) (ce_copy j t r))
        end
    end.

  (* Families 4, 5, 6 at row j of t, in that order: the WHERE equations;
     each foreign key leaving t (in the order of J's schema); each
     attribute leaving t (in the order of J's schema).  CQL lines
     117-255, the body of `for (X j: J.algebra().en(t))`. *)
  Definition ce_row_eqs (JS : SCH2) (JT : tables) (JA : ta) (Q : QRY)
      (t : En2) (j : nat) : list req + err :=
    match ce_block Q t with
    | inr e => inr e
    | inl b =>
        match ce_all (fun p => ce_fk_eqs JT Q t j (fst p) (snd p))
                     (fks_from En2_eq_dec Fk2_eq_dec JS t) with
        | inr e => inr e
        | inl fes =>
            match ce_all (fun p => ce_att_eqs JA Q t j (fst p))
                         (atts_from En2_eq_dec Att2_eq_dec JS t) with
            | inr e => inr e
            | inl aes => inl (ce_where_eqs b t j ++ fes ++ aes)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The presentation.                                                 *)
  (* ---------------------------------------------------------------- *)

  (* coeval Q J as a presentation over Q's source schema, J being given
     by its schema JS, its tables JT and its type algebra JA.
     Steps in CQL's order, the first failure reported:
       1. generators and the copied labelled nulls, row by row
          (lines 86-97);
       2. labelled nulls: J's type-algebra generators first (lines
          81-85), then the copies;
       3. equations: J's type-algebra equations (lines 99-112), then
          row by row the WHERE, foreign-key and attribute equations
          (lines 114-259). *)
  Definition coeval_pres (JS : SCH2) (JT : tables) (JA : ta) (Q : QRY) : res :=
    match ce_per_row JS JT (ce_row_gens Q) with
    | inr e => ce_err e
    | inl gs =>
    match ce_per_row JS JT (ce_row_sks Q) with
    | inr e => ce_err e
    | inl ss =>
    match ce_per_row JS JT (ce_row_eqs JS JT JA Q) with
    | inr e => ce_err e
    | inl es =>
        ce_ok (Build_inst_pres (q_src Q) gs (ce_talg_sks JA ++ ss)
                 (ce_talg_eqs JA ++ es))
    end end end.

End CoEval.

(* Outside the section every type and decision procedure is an explicit
   argument, in the order of the Variables above (those a definition
   uses). *)
