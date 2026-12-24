(* Piece delta-inst: Delta on instances.
   Given a mapping M from a schema S to a schema T, and an instance J on
   T given as the tables entity-side saturation made for it
   (base_saturate.v) and its type algebra (base_talg.v), compute the
   instance delta_M(J) on S the way CQL's DeltaInstance / DeltaAlgebra
   does:
     - rows: for each entity en of S, one row (en, x) for each row x of
       J at M(en), in J's order (CQL: DeltaAlgebra.en, Pair<En1, X>);
     - foreign keys: fk: en -> en' of S sends (en, x) to (en', y), y
       the row J reaches from x along M's path for fk
       (DeltaAlgebra.fk);
     - attributes: att of S at (en, x) is M's term for att evaluated
       at x in J, then turned into a term over J and read back by J's
       algebra (DeltaAlgebra.att, attY, attX; Algebra.reprT, intoY);
     - the type algebra: J's, unchanged (DeltaAlgebra.talg0), and its
       generators are the result's labelled nulls (SaturatedInstance
       sks);
     - the presentation of the result over S: generators = the rows,
       labelled nulls = the type algebra's generators, equations as
       CQL's Instance.eqs derives them from the algebra;
     - the result's decider: a question over S is translated into a
       question over T and put to J's decider (DeltaInstance.eq,
       DeltaAlgebra.translate).
   Every lookup that can fail (an entity, foreign key or attribute with
   no image under M, a row with no foreign key value or no
   representative, a term of a shape CQL throws on) gives an error
   value, never a made-up answer. Nothing here loops: no step limit.
   Not here: refusing J on the wrong schema (delta-inst-check); the
   checks CQL runs while building the result (validate, validateMore,
   checkSatisfaction, require_consistency); the proof that the result
   is an instance and is the paper's I o F (delta-inst-valid);
   transforms (delta-trans); the law that the type algebra is unchanged
   (delta-types); external (Java) functions (js.reduce); the
   simplified type algebra (talg_reduction > 0); printing.
   Sources: paper Def. `Deltadef`, Example
   `Deltaexample`; Lean `delta`; CQL InstExpDelta, DeltaInstance,
   DeltaAlgebra, SaturatedInstance, Instance, Algebra, Mapping.*)

From Stdlib Require Import List String PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg.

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
(* Rows of the result.                                                 *)
(* ------------------------------------------------------------------ *)

(* A row of delta_M(J): an entity of S and a row of J.
   CQL: Pair<En1, X>, X being the input's row ids (here the row ids of
   base_saturate.v). Two rows are equal when both parts are
   (Pair.equals). *)
Definition delta_row (En1 : Type) : Type := (En1 * nat)%type.

Definition delta_row_eq_dec {En1 : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (r s : delta_row En1) : {r = s} + {r <> s}.
Proof.
  unfold delta_row. decide equality; first [ apply Nat.eq_dec | apply En1_eq_dec ].
Defined.

(* ------------------------------------------------------------------ *)
(* Why there is no answer.                                             *)
(* ------------------------------------------------------------------ *)

(* ds_no_en_img en      the entity en of S has no image under M
                        (CQL: F.ens.get(en) is null)
   ds_no_fk_img fk      the foreign key fk of S has no image under M
                        (CQL: F.fks.get(fk1) is null)
   ds_no_fk_src fk      fk is not a foreign key of S, so its target
                        entity is unknown (CQL: F.src.fks.get(fk1) is
                        null)
   ds_no_att_img att    the attribute att of S has no image under M
                        (CQL: F.atts.get(att) is null)
   ds_no_fk_row fk x    J's tables give no row for foreign key fk of T
                        at row x (CQL: J.algebra().fk(fk, x))
   ds_no_repr x         row x of J has no representative (CQL:
                        J.algebra().repr(en, x))
   ds_no_row_of t       J's tables give no row for the entity term t
                        (CQL: intoX / nf throws)
   ds_no_att_value x a  x.a is not a generator of J's type algebra
                        (CQL: J.algebra().att(a, x))
   ds_no_sk_value s     the labelled null s is not a generator of J's
                        type algebra (CQL: J.algebra().sk(s))
   ds_bad_att_term t    M's term for an attribute has a part attY or
                        attX does not handle (CQL: "Anomaly: please
                        report")
   ds_bad_value y       a type-algebra term with a variable reached
                        reprT (CQL: "Please report, reprT on...")
   ds_bad_term t        a term over T of a shape intoY does not handle
                        (CQL: "Anomaly: please report") *)
Inductive delta_stop (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| ds_no_en_img (en : En1)
| ds_no_fk_img (fk : Fk1)
| ds_no_fk_src (fk : Fk1)
| ds_no_att_img (att : Att1)
| ds_no_fk_row (fk : Fk2) (x : nat)
| ds_no_repr (x : nat)
| ds_no_row_of (t : term V Ty Sym Fk2 Att2 Gen Sk Obj)
| ds_no_att_value (x : nat) (a : Att2)
| ds_no_sk_value (s : Sk)
| ds_bad_att_term (t : sch_term V Ty Sym Fk2 Att2 Obj)
| ds_bad_value (y : talg_term V Ty Sym Sk Att2 Obj)
| ds_bad_term (t : term V Ty Sym Fk2 Att2 Gen Sk Obj).

(* A computation that gives an A or stops with a reason. *)
Inductive delta_run (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A : Type)
  : Type :=
| dl_ok (a : A)
| dl_stop (why : delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Arguments ds_no_en_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} en.
Arguments ds_no_fk_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} fk.
Arguments ds_no_fk_src {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} fk.
Arguments ds_no_att_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} att.
Arguments ds_no_fk_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} fk x.
Arguments ds_no_repr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} x.
Arguments ds_no_row_of {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} t.
Arguments ds_no_att_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} x a.
Arguments ds_no_sk_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} s.
Arguments ds_bad_att_term {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} t.
Arguments ds_bad_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} y.
Arguments ds_bad_term {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} t.
Arguments dl_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} a.
Arguments dl_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} why.

(* Go on with the value, or pass the reason on unchanged. *)
Definition dl_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (r : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
    (f : A -> delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B :=
  match r with
  | dl_ok a => f a
  | dl_stop w => dl_stop w
  end.

(* A value that may be missing; when it is, stop with the reason w. *)
Definition dl_of_option {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A : Type}
    (o : option A) (w : delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A :=
  match o with
  | Some a => dl_ok a
  | None => dl_stop w
  end.

(* Apply f to each element in order; the first stop is passed on. *)
Fixpoint dl_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A)
    : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (list B) :=
  match l with
  | [] => dl_ok []
  | a :: l' =>
      match f a with
      | dl_stop w => dl_stop w
      | dl_ok b =>
          match dl_map f l' with
          | dl_stop w => dl_stop w
          | dl_ok bs => dl_ok (b :: bs)
          end
      end
  end.

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* dlo_rows   every row of the result with its entity, entity by entity
              in the order of S's entities, and within an entity in
              J's row order.  CQL: DeltaInstance.gens() (SaturatedInstance
              gens, entrySet)
   dlo_fks    row |-> (foreign key of S out of the row's entity |-> row),
              the foreign keys in the order of S's foreign keys.
              CQL: DeltaAlgebra.fk
   dlo_atts   row |-> (attribute of S out of the row's entity |-> value
              in J's type algebra), in the order of S's attributes.
              CQL: DeltaAlgebra.att
   dlo_talg   the type algebra: J's.  CQL: DeltaAlgebra.talg0 =
              J.algebra().talg()
   dlo_pres   the presentation over S.  CQL: gens(), sks(), eqs() *)
Record delta_out (V Ty Sym En1 Fk1 Att1 Sk Att2 Obj : Type) : Type :=
  mk_delta_out {
  dlo_rows : list (delta_row En1 * En1);
  dlo_fks  : list (delta_row En1 * list (Fk1 * delta_row En1));
  dlo_atts : list (delta_row En1 * list (Att1 * talg_term V Ty Sym Sk Att2 Obj));
  dlo_talg : talg V Ty Sym Sk Att2 Obj;
  dlo_pres : inst_pres V Ty En1 Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj
}.

Arguments mk_delta_out {V Ty Sym En1 Fk1 Att1 Sk Att2 Obj} _ _ _ _ _.
Arguments dlo_rows {V Ty Sym En1 Fk1 Att1 Sk Att2 Obj} _.
Arguments dlo_fks {V Ty Sym En1 Fk1 Att1 Sk Att2 Obj} _.
Arguments dlo_atts {V Ty Sym En1 Fk1 Att1 Sk Att2 Obj} _.
Arguments dlo_talg {V Ty Sym En1 Fk1 Att1 Sk Att2 Obj} _.
Arguments dlo_pres {V Ty Sym En1 Fk1 Att1 Sk Att2 Obj} _.

(* ------------------------------------------------------------------ *)
(* Delta.                                                              *)
(* ------------------------------------------------------------------ *)

Section Delta.

  (* V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S (M's source);
     En2, Fk2, Att2 those of T (M's target); Gen, Sk the generators and
     labelled nulls of J's presentation. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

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
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation run A :=
    (delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A).
  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tables := (sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att2 Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation stm2 := (sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation row := (delta_row En1).
  Local Abbreviation ygen := (talg_gen Sk Att2).
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation ieq1 := (inst_eq V Ty Sym Fk1 Att1 row ygen Obj).

  (* ---------------------------------------------------------------- *)
  (* The algebra of the result, one question at a time.                *)
  (* CQL: the methods of DeltaAlgebra.                                 *)
  (* ---------------------------------------------------------------- *)

  (* The rows of the source entity en: (en, x) for each row x of J at
     M(en), in J's order.  CQL: DeltaAlgebra.en:
     `for (X x: J.algebra().en(F.ens.get(en))) ret.add(new Pair<>(en, x))`. *)
  Definition delta_en (M : mp) (J : tables) (en : En1) : run (list row) :=
    match map_en_img En1_eq_dec M en with
    | None => dl_stop (ds_no_en_img en)
    | Some en2 => dl_ok (map (fun x => (en, x)) (sat_en En2_eq_dec J en2))
    end.

  (* Follow J's foreign keys along a path, first to last, from row x.
     CQL: `for (Fk2 fk2:...) x = J.algebra().fk(fk2, x);`. *)
  Fixpoint delta_path (J : tables) (p : list Fk2) (x : nat) : run nat :=
    match p with
    | [] => dl_ok x
    | k :: p' =>
        match sat_fk Fk2_eq_dec J k x with
        | None => dl_stop (ds_no_fk_row k x)
        | Some y => delta_path J p' y
        end
    end.

  (* The row the source foreign key fk sends the row r to.
     CQL: DeltaAlgebra.fk: follow F.trans([fk1]) (= M's path for fk)
     from the J-row of r, then pair the result with the target entity
     of fk in S (F.src.fks.get(fk1).second). The entity part of r is not
     looked at. *)
  Definition delta_fk (M : mp) (J : tables) (fk : Fk1) (r : row) : run row :=
    match map_fk_img Fk1_eq_dec M fk with
    | None => dl_stop (ds_no_fk_img fk)
    | Some (_, p) =>
        dl_bind (delta_path J p (snd r)) (fun y =>
          match key_lookup Fk1_eq_dec fk (sch_fks (map_src M)) with
          | None => dl_stop (ds_no_fk_src fk)
          | Some (_, en') => dl_ok (en', y)
          end)
    end.

  (* CQL: DeltaAlgebra.attX, on the argument of an attribute in M's
     term: a variable (any variable) is the row x itself; a foreign key
     is J's foreign key applied to the row of its argument. A schema
     term has no generators (CQL's gen case cannot arise). Anything
     else: CQL throws. *)
  Fixpoint delta_att_x (J : tables) (t : stm2) (x : nat) : run nat :=
    match t with
    | t_var _ => dl_ok x
    | t_fk k arg =>
        dl_bind (delta_att_x J arg x) (fun y =>
          dl_of_option (sat_fk Fk2_eq_dec J k y) (ds_no_fk_row k y))
    | t_gen g => match g with end
    | _ => dl_stop (ds_bad_att_term t)
    end.

  (* CQL: DeltaAlgebra.attY: M's term for an attribute, evaluated at row
     x of J, as a term of J's type algebra. An external value stays; an
     attribute a of T is J's value of a at the row attX gives (base_talg:
     the generator x.a); a typeside symbol is kept, its arguments done
     left to right. Anything else: CQL throws. *)
  Fixpoint delta_att_y (A : ta) (J : tables) (t : stm2) (x : nat)
      {struct t} : run ttm :=
    match t with
    | t_obj o ty => dl_ok (t_obj o ty)
    | t_att a arg =>
        dl_bind (delta_att_x J arg x) (fun y =>
          dl_of_option (talg_att_value Att2_eq_dec Sk_eq_dec A y a)
                       (ds_no_att_value y a))
    | t_sym f args =>
        let fix go (ts : list stm2) : run (list ttm) :=
          match ts with
          | [] => dl_ok []
          | u :: us =>
              dl_bind (delta_att_y A J u x) (fun u' =>
                dl_bind (go us) (fun us' => dl_ok (u' :: us')))
          end in
        dl_bind (go args) (fun args' => dl_ok (t_sym f args'))
    | _ => dl_stop (ds_bad_att_term t)
    end.

  (* CQL: J.reprT (Algebra.reprT) on a term of J's type algebra: a
     generator inl s is the labelled null s; a generator inr (x, a) is
     the term a(repr x); a typeside symbol is kept, its arguments done
     left to right; an external value stays. A variable: CQL throws.
     (js.reduce, used only with Java types, is not here.) *)
  Fixpoint delta_reprT (J : tables) (y : ttm) {struct y} : run tm2 :=
    match y with
    | t_sk (inl s) => dl_ok (t_sk s)
    | t_sk (inr (x, a)) =>
        dl_bind (dl_of_option (sat_repr J x) (ds_no_repr x)) (fun r =>
          dl_ok (t_att a r))
    | t_sym f args =>
        let fix go (ts : list ttm) : run (list tm2) :=
          match ts with
          | [] => dl_ok []
          | u :: us =>
              dl_bind (delta_reprT J u) (fun u' =>
                dl_bind (go us) (fun us' => dl_ok (u' :: us')))
          end in
        dl_bind (go args) (fun args' => dl_ok (t_sym f args'))
    | t_obj o ty => dl_ok (t_obj o ty)
    | t_var _ => dl_stop (ds_bad_value y)
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    end.

  (* CQL: J.algebra().intoY (Algebra.intoY) on a term over T of type
     sort: an external value stays; a typeside symbol is kept, its
     arguments done left to right; a labelled null s is J's value of s
     (base_talg: the generator inl s); an attribute a of an entity term
     is J's value of a at the row of that term (intoX, which is J's nf:
     base_talg.talg_nf); a variable stays. A generator or a foreign key:
     CQL throws. *)
  Fixpoint delta_intoY (A : ta) (J : tables) (t : tm2) {struct t} : run ttm :=
    match t with
    | t_obj o ty => dl_ok (t_obj o ty)
    | t_sym f args =>
        let fix go (ts : list tm2) : run (list ttm) :=
          match ts with
          | [] => dl_ok []
          | u :: us =>
              dl_bind (delta_intoY A J u) (fun u' =>
                dl_bind (go us) (fun us' => dl_ok (u' :: us')))
          end in
        dl_bind (go args) (fun args' => dl_ok (t_sym f args'))
    | t_sk s =>
        dl_of_option (talg_sk_value Att2_eq_dec Sk_eq_dec A s) (ds_no_sk_value s)
    | t_att a arg =>
        dl_bind (dl_of_option (talg_nf Fk2_eq_dec Gen_eq_dec J arg)
                              (ds_no_row_of arg)) (fun x =>
          dl_of_option (talg_att_value Att2_eq_dec Sk_eq_dec A x a)
                       (ds_no_att_value x a))
    | t_var v => dl_ok (t_var v)
    | t_gen _ | t_fk _ _ => dl_stop (ds_bad_term t)
    end.

  (* The value of the source attribute att at row r, in J's type
     algebra.  CQL: DeltaAlgebra.att:
     `ret = attY(F.atts.get(att).third, e); return J.algebra().intoY(J.reprT(ret));`
     Only the J-row of r is looked at. *)
  Definition delta_att (M : mp) (J : tables) (A : ta) (att : Att1) (r : row)
      : run ttm :=
    dl_bind (dl_of_option (map_att_img Att1_eq_dec M att) (ds_no_att_img att))
      (fun img =>
         dl_bind (delta_att_y A J (ai_term img) (snd r)) (fun ret =>
           dl_bind (delta_reprT J ret) (fun t => delta_intoY A J t))).

  (* ---------------------------------------------------------------- *)
  (* The result's presentation.  CQL: gens(), sks() and the inherited  *)
  (* Instance.eqs, with DeltaAlgebra's gen = identity, repr(en, x) =   *)
  (* Term.Gen(x), sk(y) = Term.Sk(y), and reprT_prot(y) = inLeft(y).   *)
  (* ---------------------------------------------------------------- *)

  (* Algebra.reprT for the result: a term of J's type algebra as a term
     over S whose labelled nulls are the type algebra's generators
     (reprT_prot = inLeft: the generator y is the null y). A variable:
     CQL throws. *)
  Fixpoint delta_embed (y : ttm) {struct y} : run tm1 :=
    match y with
    | t_sk g => dl_ok (t_sk g)
    | t_sym f args =>
        let fix go (ts : list ttm) : run (list tm1) :=
          match ts with
          | [] => dl_ok []
          | u :: us =>
              dl_bind (delta_embed u) (fun u' =>
                dl_bind (go us) (fun us' => dl_ok (u' :: us')))
          end in
        dl_bind (go args) (fun args' => dl_ok (t_sym f args'))
    | t_obj o ty => dl_ok (t_obj o ty)
    | t_var _ => dl_stop (ds_bad_value y)
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    end.

  (* Are two terms over S the same term?  CQL: Term.equals. *)
  Definition delta_term_eqb (l r : tm1) : bool :=
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec l r.

  (* CQL: `if (!lhs.equals(rhs)) f.accept(lhs, rhs);` *)
  Definition delta_eq_if (l r : tm1) : list ieq1 :=
    if delta_term_eqb l r then [] else [Build_inst_eq l r].

  (* All rows with their entities: for each entity en of S in order, the
     rows of en.  CQL: the iteration of SaturatedInstance.gens
     (`for (En en: alg.schema().ens) for (X y: alg.en(en))`). *)
  Definition delta_rows (M : mp) (J : tables) : run (list (row * En1)) :=
    dl_bind
      (dl_map (fun en => dl_bind (delta_en M J en) (fun rs =>
                           dl_ok (map (fun r => (r, en)) rs)))
              (sch_ens (map_src M)))
      (fun ls => dl_ok (List.concat ls)).

  (* One row r of entity en: its foreign keys (in fksFrom order), its
     attributes (in attsFrom order), and the equations Instance.eqs
     makes for it:  fk(r) = (row fk sends r to)  for each foreign key,
     then  att(r) = reprT(value)  for each attribute. *)
  Definition delta_row_data (M : mp) (J : tables) (A : ta) (r : row) (en : En1)
      : run (list (Fk1 * row) * list (Att1 * ttm) * list ieq1) :=
    dl_bind
      (dl_map (fun p => dl_bind (delta_fk M J (fst p) r) (fun y =>
                          dl_ok (fst p, y)))
              (fks_from En1_eq_dec Fk1_eq_dec (map_src M) en))
      (fun fks =>
         dl_bind
           (dl_map (fun p => dl_bind (delta_att M J A (fst p) r) (fun v =>
                               dl_bind (delta_embed v) (fun e =>
                                 dl_ok ((fst p, v), e))))
                   (atts_from En1_eq_dec Att1_eq_dec (map_src M) en))
           (fun atts =>
              let fk_eqs :=
                flat_map (fun p => delta_eq_if (t_fk (fst p) (t_gen r))
                                               (t_gen (snd p))) fks in
              let att_eqs :=
                flat_map (fun p => delta_eq_if (t_att (fst (fst p)) (t_gen r))
                                               (snd p)) atts in
              dl_ok (fks, map fst atts, fk_eqs ++ att_eqs))).

  (* Delta along M of J (its tables J and type algebra A).
     Order, as CQL's Instance.eqs: the generator equations
     repr(en, gen(r)) = r (always the same term, so none), then for each
     row its foreign key and attribute equations, then each equation
     (a, b) of the type algebra as reprT(a) = reprT(b), then for each
     labelled null y, reprT(sk(y)) = y (always the same term, so none).
     The first lookup that fails is reported. *)
  Definition delta_inst (M : mp) (J : tables) (A : ta)
      : run (delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) :=
    dl_bind (delta_rows M J) (fun rows =>
    dl_bind (dl_map (fun p => delta_row_data M J A (fst p) (snd p)) rows)
      (fun data =>
    dl_bind (dl_map (fun e => dl_bind (delta_embed (fst e)) (fun a =>
                                dl_bind (delta_embed (snd e)) (fun b =>
                                  dl_ok (delta_eq_if a b))))
                    (talg_eqs A))
      (fun talg_eqs1 =>
    dl_bind (dl_map (fun p => dl_bind (delta_embed (t_sk (fst p))) (fun a =>
                                dl_ok (delta_eq_if a (t_sk (fst p)))))
                    (talg_sks A))
      (fun sk_eqs =>
       let gen_eqs := flat_map (fun p => delta_eq_if (t_gen (fst p))
                                                     (t_gen (fst p))) rows in
       let row_eqs := flat_map (fun d => snd d) data in
       dl_ok (mk_delta_out
                rows
                (combine (map fst rows) (map (fun d => fst (fst d)) data))
                (combine (map fst rows) (map (fun d => snd (fst d)) data))
                A
                (Build_inst_pres (map_src M) rows (talg_sks A)
                   (gen_eqs ++ row_eqs ++ List.concat talg_eqs1 ++ List.concat sk_eqs))))))).

  (* ---------------------------------------------------------------- *)
  (* The result's decider.  CQL: DeltaInstance.eq =                    *)
  (* I.dp().eq(null, alg.translate(lhs), alg.translate(rhs)).          *)
  (* ---------------------------------------------------------------- *)

  (* CQL: DeltaAlgebra.translate, a term over S into a term over T. A
     variable and an external value stay; a row (en, x) is J's
     representative of x; fk(t) is M's path for fk applied to the
     translation of t, first foreign key innermost (Schema.fold); att(t)
     is M's term for att with its variable replaced by the translation
     of t (Term.subst with a one-entry map); a typeside symbol is kept;
     a labelled null y is J.reprT(y). *)
  Fixpoint delta_translate (M : mp) (J : tables) (t : tm1) {struct t}
      : run tm2 :=
    match t with
    | t_var v => dl_ok (t_var v)
    | t_obj o ty => dl_ok (t_obj o ty)
    | t_gen r => dl_of_option (sat_repr J (snd r)) (ds_no_repr (snd r))
    | t_fk fk arg =>
        dl_bind (dl_of_option (map_fk_img Fk1_eq_dec M fk) (ds_no_fk_img fk))
          (fun img =>
             dl_bind (delta_translate M J arg) (fun a =>
               dl_ok (fold_left (fun h k => t_fk k h) (snd img) a)))
    | t_att att arg =>
        dl_bind (dl_of_option (map_att_img Att1_eq_dec M att) (ds_no_att_img att))
          (fun img =>
             dl_bind (delta_translate M J arg) (fun a =>
               dl_ok (subst1 V_eq_dec (ai_var img) a
                             (col_sch_lift (ai_term img)))))
    | t_sym f args =>
        let fix go (ts : list tm1) : run (list tm2) :=
          match ts with
          | [] => dl_ok []
          | u :: us =>
              dl_bind (delta_translate M J u) (fun u' =>
                dl_bind (go us) (fun us' => dl_ok (u' :: us')))
          end in
        dl_bind (go args) (fun args' => dl_ok (t_sym f args'))
    | t_sk y => delta_reprT J (t_sk y)
    end.

  (* The result's question: translate both sides (left first) and ask
     J's decider q in the empty context (CQL passes null). A side that
     cannot be translated is "did not decide" (CQL throws inside eq),
     never "not equal". The context of the question over S is not
     passed on, as in CQL. *)
  Definition delta_question (M : mp) (J : tables)
      (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      : question_fn V Ty En1 Sym Fk1 Att1 row ygen Obj :=
    fun _ l r =>
      match delta_translate M J l with
      | dl_stop _ => d_undecided (dr_cannot "delta: cannot translate the left side"%string)
      | dl_ok l' =>
          match delta_translate M J r with
          | dl_stop _ => d_undecided (dr_cannot "delta: cannot translate the right side"%string)
          | dl_ok r' => q [] l' r'
          end
      end.

End Delta.
