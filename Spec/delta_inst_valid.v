(* Piece delta-inst-valid: the result of Delta is an instance of S, and
   it is the paper's I o F~ (Def. `Deltadef`), up to the table encoding.
   The paper defines Delta_F(I):= I o F~, a functor on the collage of S
   (an instance: Def. `inst_collage`). CQL (and delta_inst.v) builds
   tables instead: rows (en, x) for x a row of J at F(en), foreign keys
   followed along F's paths, attributes by F's terms, J's type algebra.
   Here, for runs of delta_inst that finish:
     - delta_inst_rows       the rows of en are J's rows at F(en),
                             each tagged with en           (I o F~ on objects);
     - delta_inst_fks        a foreign key fk sends (en, x) to J's row
                             reached from x along F(fk)     (I o F~ on fks);
     - delta_inst_atts       an attribute att at (en, x) has the value of
                             F(att) evaluated at x in J     (I o F~ on atts);
     - delta_inst_terms      every term over S evaluated in the result
                             at (en, x) has the value of its translation
                             along F evaluated in J at x     (I o F~ on all
                             arrows of the collage);
     - delta_inst_fks_land   each foreign key value is a row of the
                             result at the foreign key's target entity;
     - delta_inst_total      every term over S that is well sorted at en
                             has a value at every row of en;
     - delta_inst_sat_eqs    S's equations hold in the result when M
                             respects them as the paper's morphisms of
                             presentations do (provable in T).
   And, for J saturated over T and M a schema mapping:
     - delta_inst_finishes   delta_inst does not stop (Delta_F is
                             defined on every instance of T).
   Not here: the definition of Delta (delta-inst); that the type algebra
   is J's (delta-types); CQL's check that mappings respect schema
   equations (base-mapping-eqs); refusing J on the wrong schema
   (delta-inst-check); CQL's row-by-row check of the result's equations
   with the result's decider (checkSatisfaction, delta_inst
.delta_question): see statement.md.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_translate Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_mapping_eqs Spec.delta_inst Spec.base_instance
  Spec.base_decide_sound Spec.base_saturate_correct.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Reading J as the functor I of the paper.                            *)
(* ------------------------------------------------------------------ *)

(* I applied to a path of foreign keys of T, first to last, from row x:
   None when some foreign key has no value at the row reached. *)
Fixpoint tables_path {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (p : list Fk) (x : nat) : option nat :=
  match p with
  | [] => Some x
  | k :: p' =>
      match Spec.base_saturate.sat_fk Fk_eq_dec J k x with
      | Some y => tables_path Fk_eq_dec J p' y
      | None => None
      end
  end.

(* I applied to a term t over T in one variable, at row x: the value is
   a row of J (inl) when t is entity-sorted, a term of J's type algebra
   A (inr) when t is type-sorted. Every variable stands for the row x.
   A foreign key is J's foreign key; an attribute a is J's value of a
   (the generator x.a of A, base_talg.talg_att_value); a typeside symbol
   is kept on the values of its arguments; an external value stays.
   None when a value is missing or the term mixes sorts (a foreign key
   or attribute on a type value, a symbol on a row). *)
Fixpoint tables_eval {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att Obj)
    (t : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) (x : nat)
    {struct t}
    : option (nat + Spec.base_talg.talg_term V Ty Sym Sk Att Obj) :=
  match t with
  | t_var _ => Some (inl x)
  | t_fk k arg =>
      match tables_eval Fk_eq_dec Att_eq_dec Sk_eq_dec J A arg x with
      | Some (inl y) =>
          option_map inl (Spec.base_saturate.sat_fk Fk_eq_dec J k y)
      | _ => None
      end
  | t_att a arg =>
      match tables_eval Fk_eq_dec Att_eq_dec Sk_eq_dec J A arg x with
      | Some (inl y) =>
          option_map inr (Spec.base_talg.talg_att_value Att_eq_dec Sk_eq_dec A y a)
      | _ => None
      end
  | t_sym f args =>
      let fix go (ts : list (Spec.base_schema.sch_term V Ty Sym Fk Att Obj))
          : option (list (Spec.base_talg.talg_term V Ty Sym Sk Att Obj)) :=
        match ts with
        | [] => Some []
        | u :: us =>
            match tables_eval Fk_eq_dec Att_eq_dec Sk_eq_dec J A u x with
            | Some (inr v) =>
                match go us with
                | Some vs => Some (v :: vs)
                | None => None
                end
            | _ => None
            end
        end in
      match go args with
      | Some vs => Some (inr (t_sym f vs))
      | None => None
      end
  | t_obj o ty => Some (inr (t_obj o ty))
  | t_gen g => match g with end
  | t_sk s => match s with end
  end.

(* ------------------------------------------------------------------ *)
(* Reading the result's tables as a functor on the collage of S.       *)
(* ------------------------------------------------------------------ *)

(* A term t over S in one variable, evaluated in the result out at the
   row r: every variable stands for r; a foreign key is read from
   dlo_fks, an attribute from dlo_atts (the first entry of the row, then
   of the key); a typeside symbol is kept on the values of its
   arguments; an external value stays. None when the tables hold no
   entry (the foreign key or attribute does not leave the row's entity)
   or the term mixes sorts. *)
Fixpoint out_eval {V Ty Sym En1 Fk1 Att1 Sk Att2 Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
    (t : Spec.base_schema.sch_term V Ty Sym Fk1 Att1 Obj)
    (r : Spec.delta_inst.delta_row En1) {struct t}
    : option (Spec.delta_inst.delta_row En1
              + Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj) :=
  match t with
  | t_var _ => Some (inl r)
  | t_fk k arg =>
      match out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out arg r with
      | Some (inl r') =>
          match Spec.base_saturate.key_lookup
                  (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) r'
                  (Spec.delta_inst.dlo_fks out) with
          | Some fl => option_map inl (Spec.base_saturate.key_lookup Fk1_eq_dec k fl)
          | None => None
          end
      | _ => None
      end
  | t_att a arg =>
      match out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out arg r with
      | Some (inl r') =>
          match Spec.base_saturate.key_lookup
                  (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) r'
                  (Spec.delta_inst.dlo_atts out) with
          | Some al => option_map inr (Spec.base_saturate.key_lookup Att1_eq_dec a al)
          | None => None
          end
      | _ => None
      end
  | t_sym f args =>
      let fix go (ts : list (Spec.base_schema.sch_term V Ty Sym Fk1 Att1 Obj))
          : option (list (Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj)) :=
        match ts with
        | [] => Some []
        | u :: us =>
            match out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out u r with
            | Some (inr v) =>
                match go us with
                | Some vs => Some (v :: vs)
                | None => None
                end
            | _ => None
            end
        end in
      match go args with
      | Some vs => Some (inr (t_sym f vs))
      | None => None
      end
  | t_obj o ty => Some (inr (t_obj o ty))
  | t_gen g => match g with end
  | t_sk s => match s with end
  end.

(* A value of the result, with the S-entity tag of a row dropped: the
   J-row it was built from.  CQL: DeltaAlgebra.translate sends the row
   (en, x) to J's representative of x, forgetting en. *)
Definition val_strip {En1 X : Type}
    (v : Spec.delta_inst.delta_row En1 + X) : nat + X :=
  match v with
  | inl r => inl (snd r)
  | inr y => inr y
  end.

(* ------------------------------------------------------------------ *)
(* Sorts, on the entity side.                                          *)
(* ------------------------------------------------------------------ *)

(* The sort of a term t over the schema S in one variable of entity en:
   Some (Some e) when t is a row of entity e, Some None when t is a
   value of some type, None when t is not well sorted: a foreign key or
   attribute applied to an argument of another entity (or to a value),
   a foreign key or attribute not in S, or a typeside symbol applied to
   a row. The type of a value is not computed (see statement.md). *)
Fixpoint ent_sort {V Ty En Sym Fk Att Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (en : En)
    (t : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) {struct t}
    : option (option En) :=
  match t with
  | t_var _ => Some (Some en)
  | t_fk k arg =>
      match ent_sort En_eq_dec Fk_eq_dec Att_eq_dec S en arg with
      | Some (Some e) =>
          match Spec.base_saturate.key_lookup Fk_eq_dec k
                  (Spec.base_schema.sch_fks S) with
          | Some (e0, e1) => if En_eq_dec e0 e then Some (Some e1) else None
          | None => None
          end
      | _ => None
      end
  | t_att a arg =>
      match ent_sort En_eq_dec Fk_eq_dec Att_eq_dec S en arg with
      | Some (Some e) =>
          match Spec.base_saturate.key_lookup Att_eq_dec a
                  (Spec.base_schema.sch_atts S) with
          | Some (e0, _) => if En_eq_dec e0 e then Some None else None
          | None => None
          end
      | _ => None
      end
  | t_sym f args =>
      if forallb (fun u => match ent_sort En_eq_dec Fk_eq_dec Att_eq_dec S en u with
                           | Some None => true
                           | _ => false
                           end) args
      then Some None else None
  | t_obj _ _ => Some None
  | t_gen g => match g with end
  | t_sk s => match s with end
  end.

(* The entity a path of foreign keys of T leads to from entity e:
   None when a foreign key is not in T or does not leave the entity
   reached. *)
Fixpoint path_end {V Ty En Sym Fk Att Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (T : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (e : En) (p : list Fk) : option En :=
  match p with
  | [] => Some e
  | k :: p' =>
      match Spec.base_saturate.key_lookup Fk_eq_dec k (Spec.base_schema.sch_fks T) with
      | Some (e0, e1) =>
          if En_eq_dec e0 e then path_end En_eq_dec Fk_eq_dec T e1 p' else None
      | None => None
      end
  end.

(* Does the term use no variable other than v? *)
Fixpoint only_var {V Ty Sym Fk Att Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) (v : V)
    (t : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) {struct t} : bool :=
  match t with
  | t_var y => if V_eq_dec y v then true else false
  | t_fk _ arg => only_var V_eq_dec v arg
  | t_att _ arg => only_var V_eq_dec v arg
  | t_sym _ args => forallb (only_var V_eq_dec v) args
  | t_obj _ _ => true
  | t_gen g => match g with end
  | t_sk s => match s with end
  end.

(* Are all variables of t declared in the context c? (A term "in the
   context Gamma", paper Def. 4.16 / Lean `Term S Γ s`.) *)
Fixpoint term_vars_in {V Ty Sym Fk Att Gen Sk Obj X : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (c : list (V * X))
    (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) {struct t} : bool :=
  match t with
  | t_var y => existsb (fun p => if V_eq_dec (fst p) y then true else false) c
  | t_fk _ arg => term_vars_in V_eq_dec c arg
  | t_att _ arg => term_vars_in V_eq_dec c arg
  | t_sym _ args => forallb (term_vars_in V_eq_dec c) args
  | t_gen _ | t_sk _ | t_obj _ _ => true
  end.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/delta_inst_valid.v). Statements only.      *)
(* ------------------------------------------------------------------ *)

(* Objects. When delta_inst finishes with out, the rows of out with
   entity en are exactly the pairs (en, x) for en an entity of S and x a
   row of J at M(en).  Paper: Delta_F(I)(ent c) = I(F~(ent c)) =
   I(ent F(c)); CQL: DeltaAlgebra.en. Any tables J, any type algebra A. *)
Definition delta_inst_rows : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (r : Spec.delta_inst.delta_row En1) (en : En1),
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A
    = Spec.delta_inst.dl_ok out ->
    (In (r, en) (Spec.delta_inst.dlo_rows out)
     <-> In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))
         /\ exists en2 x,
              Spec.base_mapping.map_en_img En1_eq_dec M en = Some en2
              /\ In x (Spec.base_saturate.sat_en En2_eq_dec J en2)
              /\ r = (en, x)).

(* Foreign keys. For each row (r, en) of out and each foreign key
   fk: en -> e2 of S, out's table holds for (r, fk) the row (e2, y),
   y the row of J reached from r's J-row along M's path for fk.
   Paper: Delta_F(I)(f) = I(F~(f)); CQL: DeltaAlgebra.fk. Any J, A. *)
Definition delta_inst_fks : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (r : Spec.delta_inst.delta_row En1) (en e2 : En1) (fk : Fk1),
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A
    = Spec.delta_inst.dl_ok out ->
    In (r, en) (Spec.delta_inst.dlo_rows out) ->
    In (fk, e2) (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                   (Spec.base_mapping.map_src M) en) ->
    exists q p y fl,
      Spec.base_mapping.map_fk_img Fk1_eq_dec M fk = Some (q, p)
      /\ tables_path Fk2_eq_dec J p (snd r) = Some y
      /\ Spec.base_saturate.key_lookup
           (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) r
           (Spec.delta_inst.dlo_fks out) = Some fl
      /\ Spec.base_saturate.key_lookup Fk1_eq_dec fk fl = Some (e2, y).

(* Attributes. J is the saturation of a presentation (schema sc,
   collage C) that finished within the step count, and A is the type
   algebra built from it (base_talg.talg_of). For each row (r, en) of
   out and each attribute att: en -> ty of S, out's table holds for
   (r, att) the value of M's term for att evaluated in J at r's J-row.
   Paper: Delta_F(I)(att) = I(F~(att)); CQL: DeltaAlgebra.att, whose
   round trip intoY(reprT(...)) changes nothing. *)
Definition delta_inst_atts : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (sc : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (C : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (r : Spec.delta_inst.delta_row En1) (en : En1) (att : Att1) (ty : Ty),
    Spec.base_saturate.saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel sc C
    = Spec.base_saturate.run_ok J ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C J
    = Spec.base_talg.ta_ok A ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A
    = Spec.delta_inst.dl_ok out ->
    In (r, en) (Spec.delta_inst.dlo_rows out) ->
    In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                    (Spec.base_mapping.map_src M) en) ->
    exists img v al,
      Spec.base_mapping.map_att_img Att1_eq_dec M att = Some img
      /\ tables_eval Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A
           (Spec.base_mapping.ai_term img) (snd r) = Some (inr v)
      /\ Spec.base_saturate.key_lookup
           (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) r
           (Spec.delta_inst.dlo_atts out) = Some al
      /\ Spec.base_saturate.key_lookup Att1_eq_dec att al = Some v.

(* All terms. J and A as in delta_inst_atts, and M's term for each
   attribute uses no variable but its own. For each row (r, en) of out
   and each term t over S: if t has a value v in out at r, then t
   translates along M (base_mapping_eqs.trans_sch) to a term t2 over T,
   and t2 evaluated in J at r's J-row has the value v (a row's tag
   dropped).  Paper: Delta_F(I) = I o F~ on every arrow of the collage
   of S, F~ acting on terms by translation; CQL: DeltaInstance.eq puts
   questions to J through DeltaAlgebra.translate. *)
Definition delta_inst_terms : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (sc : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (C : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (r : Spec.delta_inst.delta_row En1) (en : En1)
         (t : Spec.base_schema.sch_term V Ty Sym Fk1 Att1 Obj)
         (v : Spec.delta_inst.delta_row En1
              + Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj),
    Spec.base_saturate.saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel sc C
    = Spec.base_saturate.run_ok J ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C J
    = Spec.base_talg.ta_ok A ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A
    = Spec.delta_inst.dl_ok out ->
    (forall a img,
       Spec.base_mapping.map_att_img Att1_eq_dec M a = Some img ->
       only_var V_eq_dec (Spec.base_mapping.ai_var img)
                (Spec.base_mapping.ai_term img) = true) ->
    In (r, en) (Spec.delta_inst.dlo_rows out) ->
    out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out t r = Some v ->
    exists t2,
      Spec.base_mapping_eqs.trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M t
      = Spec.base_translate.tr_ok t2
      /\ tables_eval Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A t2 (snd r)
         = Some (val_strip v).

(* Foreign keys land. J and A as in delta_inst_atts, J's presentation
   is over T (sc = map_dst M), every foreign key fk: e -> e' of S has
   e' among S's entities, and M sends it to a path of T from M(e) to
   M(e') (M is a functor on the entity side). Then for each row (r, en)
   of out and each foreign key fk: en -> e2 of S, out's table holds
   for (r, fk) a row r' of out with entity e2.  Paper: Delta_F(I)(f)
   is a function Delta_F(I)(c) -> Delta_F(I)(d). *)
Definition delta_inst_fks_land : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (C : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (r : Spec.delta_inst.delta_row En1) (en e2 : En1) (fk : Fk1),
    Spec.base_saturate.saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel
      (Spec.base_mapping.map_dst M) C
    = Spec.base_saturate.run_ok J ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M) C J
    = Spec.base_talg.ta_ok A ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A
    = Spec.delta_inst.dl_ok out ->
    (forall k e e',
       In (k, (e, e')) (Spec.base_saturate.first_keys Fk1_eq_dec
                          (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
       In e' (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))) ->
    (forall k e e',
       In (k, (e, e')) (Spec.base_saturate.first_keys Fk1_eq_dec
                          (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
       exists f f' q p,
         Spec.base_mapping.map_en_img En1_eq_dec M e = Some f
         /\ Spec.base_mapping.map_en_img En1_eq_dec M e' = Some f'
         /\ Spec.base_mapping.map_fk_img Fk1_eq_dec M k = Some (q, p)
         /\ path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) f p
            = Some f') ->
    In (r, en) (Spec.delta_inst.dlo_rows out) ->
    In (fk, e2) (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                   (Spec.base_mapping.map_src M) en) ->
    exists fl r',
      Spec.base_saturate.key_lookup
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) r
        (Spec.delta_inst.dlo_fks out) = Some fl
      /\ Spec.base_saturate.key_lookup Fk1_eq_dec fk fl = Some r'
      /\ In (r', e2) (Spec.delta_inst.dlo_rows out).

(* Every well-sorted term has a value. Hypotheses of
   delta_inst_fks_land. For each row (r, en) of out and each term t
   over S well sorted at en (ent_sort), t has a value in out at r: a
   row of out with t's entity when t is entity-sorted, a type-algebra
   term when t is type-sorted.  Paper: Delta_F(I) is a functor on the
   whole collage of S. *)
Definition delta_inst_total : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (C : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (r : Spec.delta_inst.delta_row En1) (en : En1)
         (t : Spec.base_schema.sch_term V Ty Sym Fk1 Att1 Obj)
         (s : option En1),
    Spec.base_saturate.saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel
      (Spec.base_mapping.map_dst M) C
    = Spec.base_saturate.run_ok J ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M) C J
    = Spec.base_talg.ta_ok A ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A
    = Spec.delta_inst.dl_ok out ->
    (forall k e e',
       In (k, (e, e')) (Spec.base_saturate.first_keys Fk1_eq_dec
                          (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
       In e' (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))) ->
    (forall k e e',
       In (k, (e, e')) (Spec.base_saturate.first_keys Fk1_eq_dec
                          (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
       exists f f' q p,
         Spec.base_mapping.map_en_img En1_eq_dec M e = Some f
         /\ Spec.base_mapping.map_en_img En1_eq_dec M e' = Some f'
         /\ Spec.base_mapping.map_fk_img Fk1_eq_dec M k = Some (q, p)
         /\ path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) f p
            = Some f') ->
    In (r, en) (Spec.delta_inst.dlo_rows out) ->
    ent_sort En1_eq_dec Fk1_eq_dec Att1_eq_dec (Spec.base_mapping.map_src M) en t
    = Some s ->
    exists v,
      out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out t r = Some v
      /\ match s, v with
         | Some e, inl r' => In (r', e) (Spec.delta_inst.dlo_rows out)
         | None, inr _ => True
         | _, _ => False
         end.


(* Delta finishes on valid input. J is the saturation of a presentation
   over T (schema map_dst M, collage C) that finished within the step
   count, and A its type algebra (base_talg.talg_of). Suppose:
     (W1) M sends every entity of S to an entity of T;
     (W2) every foreign key of T lands in an entity of T;
     (F)  M sends every foreign key fk: e -> e' of S to a path of T
          from M(e) to M(e');
     (A1) M sends every attribute att: e -> ty of S to a term over T
          of type sort at M(e) (ent_sort);
     (E1) every equation of C uses only variables of its context;
     (E2) every equation of T uses only its own variable.
   Then delta_inst gives a result (it does not stop).
   Paper: Delta_F(I):= I o F~ is defined for every instance I of T;
   Lean: delta: Instance T ⥤ Instance S. *)
Definition delta_inst_finishes : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (C : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj),
    Spec.base_saturate.saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel
      (Spec.base_mapping.map_dst M) C
    = Spec.base_saturate.run_ok J ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M) C J
    = Spec.base_talg.ta_ok A ->
    (* (W1) *)
    (forall en,
       In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
       exists en2,
         Spec.base_mapping.map_en_img En1_eq_dec M en = Some en2
         /\ In en2 (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M))) ->
    (* (W2) *)
    (forall k e e',
       In (k, (e, e')) (Spec.base_saturate.first_keys Fk2_eq_dec
                          (Spec.base_schema.sch_fks (Spec.base_mapping.map_dst M))) ->
       In e' (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M))) ->
    (* (F) *)
    (forall k e e',
       In (k, (e, e')) (Spec.base_saturate.first_keys Fk1_eq_dec
                          (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
       exists f f' q p,
         Spec.base_mapping.map_en_img En1_eq_dec M e = Some f
         /\ Spec.base_mapping.map_en_img En1_eq_dec M e' = Some f'
         /\ Spec.base_mapping.map_fk_img Fk1_eq_dec M k = Some (q, p)
         /\ path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) f p
            = Some f') ->
    (* (A1) *)
    (forall a e ty,
       In (a, (e, ty)) (Spec.base_saturate.first_keys Att1_eq_dec
                          (Spec.base_schema.sch_atts (Spec.base_mapping.map_src M))) ->
       exists f img,
         Spec.base_mapping.map_en_img En1_eq_dec M e = Some f
         /\ Spec.base_mapping.map_att_img Att1_eq_dec M a = Some img
         /\ ent_sort En2_eq_dec Fk2_eq_dec Att2_eq_dec
              (Spec.base_mapping.map_dst M) f (Spec.base_mapping.ai_term img)
            = Some None) ->
    (* (E1) *)
    (forall ce,
       In ce (Spec.base_collage.col_eqs C) ->
       term_vars_in V_eq_dec (Spec.base_collage.ceq_ctx ce)
                    (Spec.base_collage.ceq_lhs ce) = true
       /\ term_vars_in V_eq_dec (Spec.base_collage.ceq_ctx ce)
                       (Spec.base_collage.ceq_rhs ce) = true) ->
    (* (E2) *)
    (forall e,
       In e (Spec.base_schema.sch_eqs (Spec.base_mapping.map_dst M)) ->
       only_var V_eq_dec (Spec.base_schema.sch_eq_var e)
                (Spec.base_schema.sch_eq_lhs e) = true
       /\ only_var V_eq_dec (Spec.base_schema.sch_eq_var e)
                   (Spec.base_schema.sch_eq_rhs e) = true) ->
    exists out,
      Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        M J A
      = Spec.delta_inst.dl_ok out.

(* S's equations hold in the result. J is the saturation of an instance
   presentation I of T (inst_sch I = map_dst M), with a decider that
   answers rightly for the collage saturation asks it about (as in
   base_saturate_correct.saturate_correct), and A is I's type algebra.
   M's term for each attribute uses no variable but its own. M respects
   S's equations as the paper's morphisms of presentations do: for each
   equation  forall (x: en). l = r  of S, l and r translate along M to
   l2 and r2 with  x: M(en) |- l2 ~= r2  provable from T's equations
   (paper def:APr, Lean KHom.Resp; base_mapping_eqs.map_respects_eqs
   with base_decide_sound.provable on the theory of T's collage). Then
   for each equation of S whose two sides have the same sort, each row
   r of the result at its entity, and the values vl, vr of its two
   sides at r in the result: they are the same row (entity tag
   included) when entity-sorted; when type-sorted, both read back into
   terms over T (delta_inst.delta_reprT, a generator x.a becoming
   a(repr x)) that are provably equal in I (pres_provable: from all of
   I's collage equations, in the empty context). Existence of vl, vr:
   delta_inst_total.  Paper: Delta_F(I) is an S-instance, a functor on
   the collage of the presented schema S, where S's equations hold;
   presented instances identify provably equal terms (Def. 6.13). *)
Definition delta_inst_sat_eqs : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (I : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (Z : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (q : Spec.base_decide.question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (e : Spec.base_schema.sch_eq V Ty En1 Sym Fk1 Att1 Obj)
         (r : Spec.delta_inst.delta_row En1)
         (vl vr : Spec.delta_inst.delta_row En1
                  + Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj),
    Spec.base_instance.inst_sch I = Spec.base_mapping.map_dst M ->
    Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch I)
      (Spec.base_collage.inst_collage I)
    = Spec.base_saturate.run_ok Z ->
    d fuel Z = Spec.base_decide.built_ok q ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.base_saturate_correct.col_theory Z) q ->
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel I
    = Spec.base_saturate.run_ok J ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch I) (Spec.base_collage.inst_collage I) J
    = Spec.base_talg.ta_ok A ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A
    = Spec.delta_inst.dl_ok out ->
    (forall a img,
       Spec.base_mapping.map_att_img Att1_eq_dec M a = Some img ->
       only_var V_eq_dec (Spec.base_mapping.ai_var img)
                (Spec.base_mapping.ai_term img) = true) ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (Spec.base_collage.col_to_kb
              (Spec.base_collage.sch_collage (Spec.base_mapping.map_dst M)))
           c l2 r2)
      M ->
    In e (Spec.base_schema.sch_eqs (Spec.base_mapping.map_src M)) ->
    ent_sort En1_eq_dec Fk1_eq_dec Att1_eq_dec (Spec.base_mapping.map_src M)
      (Spec.base_schema.sch_eq_en e) (Spec.base_schema.sch_eq_lhs e)
    = ent_sort En1_eq_dec Fk1_eq_dec Att1_eq_dec (Spec.base_mapping.map_src M)
        (Spec.base_schema.sch_eq_en e) (Spec.base_schema.sch_eq_rhs e) ->
    In (r, Spec.base_schema.sch_eq_en e) (Spec.delta_inst.dlo_rows out) ->
    out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out (Spec.base_schema.sch_eq_lhs e) r
    = Some vl ->
    out_eval En1_eq_dec Fk1_eq_dec Att1_eq_dec out (Spec.base_schema.sch_eq_rhs e) r
    = Some vr ->
    match vl, vr with
    | inl rl, inl rr => rl = rr
    | inr ul, inr ur =>
        exists tl tr,
          Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
            J ul = Spec.delta_inst.dl_ok tl
          /\ Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
               J ur = Spec.delta_inst.dl_ok tr
          /\ Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
               Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
               En2_eq_dec I tl tr
    | _, _ => False
    end.
