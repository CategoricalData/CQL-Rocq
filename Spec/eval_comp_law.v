(* Piece eval-comp-law: eval and co-eval along a composite query.
   Two laws, stated over the computed functions eval_inst (eval_inst.v)
   and coeval_tables (eval_coeval.v), for Q1: S -> T and Q2: T -> U
   whose composite [Q1; Q2]: S -> U is the query query_comp computes
   (eval_query_comp.v; before any redundancy removal):
     - eval: for an instance I on S, eval of [Q1; Q2] on I is
       isomorphic to eval of Q2 on (eval of Q1 on I): for each entity
       of U a bijection of rows that commutes with every foreign key of
       U and preserves attribute values;
     - co-eval: for an instance J on U, co-eval of [Q1; Q2] on J is
       isomorphic to co-eval of Q1 on (co-eval of Q2 on J): for each
       entity of S a bijection of rows that commutes with every foreign
       key of S.
   Applying eval twice needs the output of the first eval read back as
   the tables, type algebra and decider the second eval takes. ecl_read
   does this from the output's own fields, with no saturation: each
   row gets a number (the place of the first equal row among eval's
   rows, in eval's order); its representative is the generator that is
   the row; its foreign keys are eval's, targets numbered; the type
   algebra is the first output's, its labelled nulls tagged inl. The
   decider is the output's own question, eval_inst.eval_question. A
   read-back that cannot be done gives an error value. Co-eval's output
   already has the shape co-eval takes (tables over the source schema
   and a type algebra), so it is passed on as it is.
   Scope: the empty typeside, so no attributes and no labelled nulls;
   entity-sorted FROM variables only; runs that finish, with one set of
   options, and deciders that answer rightly.
   Not here: the general typeside; type-sorted FROM variables;
   redundancy removal; what happens when one side runs and the other
   stops; eval and co-eval on transforms along a composite.*)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst.
From CqlCoq Require Spec.base_term_type Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_instance_check
  Spec.eval_query_check Spec.eval_query_comp Spec.eval_trans Spec.sd_natural
  Spec.base_diverge_guard Spec.sigma_check Spec.eval_coeval_pres
  Spec.eval_coeval.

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
(* Reading the output of eval back as the input of the next eval.      *)
(* ------------------------------------------------------------------ *)

(* Why an output cannot be read back.
     ere_no_fks r          eval's output has no foreign-key entry for
                           its row r
     ere_fk_target r k s   the foreign key k sends r to s, which is not
                           one of the output's rows *)
Inductive ecl_read_error (R Fk : Type) : Type :=
| ere_no_fks (r : R)
| ere_fk_target (r : R) (k : Fk) (s : R).

Arguments ere_no_fks {R Fk} r.
Arguments ere_fk_target {R Fk} r k s.

(* f on each element of l, in order; the first error stops it. *)
Fixpoint ecl_traverse {A B E : Type} (f : A -> B + E) (l : list A)
    : list B + E :=
  match l with
  | [] => inl []
  | a :: l' =>
      match f a with
      | inr e => inr e
      | inl b =>
          match ecl_traverse f l' with
          | inr e => inr e
          | inl bs => inl (b :: bs)
          end
      end
  end.

Section Read.

  (* The output o = eval_Q(I) of Q: S -> T on I. En1 Fk1 Att1 are S's,
     En2 Fk2 Att2 are T's, Gen Sk are I's generators and labelled
     nulls. o's rows are eval rows; its values are terms of I's type
     algebra. *)
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation out :=
    (eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ygen := (talg_gen Sk Att1).
  Local Abbreviation yterm := (talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation zterm := (talg_term V Ty Sym ygen Att2 Obj).
  Local Abbreviation rtm := (term V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation rtables :=
    (sat_tables V Ty En2 Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation rtalg := (talg V Ty Sym ygen Att2 Obj).
  Local Abbreviation err := (ecl_read_error row Fk2).

  (* Equality of eval rows, decided (eval_trans.v). *)
  Definition ecl_row_eq_dec : forall r s : row, {r = s} + {r <> s} :=
    Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec.

  (* eval's rows, target entity by target entity in the order of
     evo_ens, each entity's rows in eval's order. *)
  Definition ecl_rows (o : out) : list row :=
    List.concat (map (fun p => snd (snd p)) (evo_ens o)).

  (* The position, counted from i, of the first row of l equal to r. *)
  Fixpoint ecl_index (r : row) (l : list row) (i : nat) : option nat :=
    match l with
    | [] => None
    | s :: l' => if ecl_row_eq_dec r s then Some i else ecl_index r l' (S i)
    end.

  (* The number of row r: the position of the first of eval's rows equal
     to r. None when r is not one of them. *)
  Definition ecl_row_id (o : out) (r : row) : option nat :=
    ecl_index r (ecl_rows o) 0.

  (* The rows with their numbers, in eval's order: the row at position i
     is kept when i is its number (a row equal to an earlier one is not
     kept again). *)
  Fixpoint ecl_number (all : list row) (l : list row) (i : nat)
      : list (nat * row) :=
    match l with
    | [] => []
    | r :: l' =>
        match ecl_index r all 0 with
        | Some j => if Nat.eqb i j then (i, r) :: ecl_number all l' (S i)
                    else ecl_number all l' (S i)
        | None => ecl_number all l' (S i)
        end
    end.

  Definition ecl_numbered (o : out) : list (nat * row) :=
    ecl_number (ecl_rows o) (ecl_rows o) 0.

  (* One foreign-key entry (k, target row) of row r, the target given by
     its number. *)
  Definition ecl_fk_entry (o : out) (r : row) (p : Fk2 * row)
      : (Fk2 * nat) + err :=
    match ecl_row_id o (snd p) with
    | Some j => inl (fst p, j)
    | None => inr (ere_fk_target r (fst p) (snd p))
    end.

  (* sat_fks: for each numbered row, eval's foreign keys of it (the
     first entry of the row counts), targets numbered. A row with no
     entry is an error. *)
  Definition ecl_fks (o : out) : list (nat * list (Fk2 * nat)) + err :=
    ecl_traverse (fun p =>
      match key_lookup ecl_row_eq_dec (snd p) (evo_fks o) with
      | None => inr (ere_no_fks (snd p))
      | Some l =>
          match ecl_traverse (ecl_fk_entry o (snd p)) l with
          | inr e => inr e
          | inl l' => inl (fst p, l')
          end
      end) (ecl_numbered o).

  (* The read-back tables.
       sat_rows  number j of row r |-> (r's target entity, the
                 generator r)
       sat_fks   ecl_fks
       sat_nfs   the generator r |-> its number j *)
  Definition ecl_tables (o : out) : rtables + err :=
    match ecl_fks o with
    | inr e => inr e
    | inl fks =>
        inl (mk_sat_tables
               (map (fun p => (fst p, (er_en (snd p), (t_gen (snd p) : rtm))))
                    (ecl_numbered o))
               fks
               (map (fun p => ((t_gen (snd p) : rtm), fst p))
                    (ecl_numbered o)))
    end.

  (* A term of I's type algebra as a term of the read-back type algebra:
     the labelled null y of I's type algebra is the labelled null inl y. *)
  Fixpoint ecl_lift (t : yterm) {struct t} : zterm :=
    match t with
    | t_var x => t_var x
    | t_sym f args =>
        let fix go (ts : list yterm) : list zterm :=
          match ts with
          | [] => []
          | u :: us => ecl_lift u :: go us
          end in
        t_sym f (go args)
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    | t_sk y => t_sk (inl y)
    | t_obj o' ty => t_obj o' ty
    end.

  (* The read-back type algebra: o's, its labelled nulls tagged inl,
     its equations lifted. It has no labelled null inr (x, a). *)
  Definition ecl_talg (o : out) : rtalg :=
    mk_talg
      (map (fun p => ((inl (fst p) : talg_gen ygen Att2), snd p))
           (talg_sks (evo_talg o)))
      (map (fun e => (ecl_lift (fst e), ecl_lift (snd e)))
           (talg_eqs (evo_talg o))).

  (* The output o read back as the tables and the type algebra that
     eval_inst takes. *)
  Definition ecl_read (o : out) : (rtables * rtalg) + err :=
    match ecl_tables o with
    | inr e => inr e
    | inl T => inl (T, ecl_talg o)
    end.

  (* A value of the read-back type algebra as a value of I's: the null
     inl y is I's null y; inr (x, a) has no such value (None). *)
  Fixpoint ecl_unlift (t : zterm) {struct t} : option yterm :=
    match t with
    | t_var x => Some (t_var x)
    | t_sym f args =>
        let fix go (ts : list zterm) : option (list yterm) :=
          match ts with
          | [] => Some []
          | u :: us =>
              match ecl_unlift u with
              | None => None
              | Some u' =>
                  match go us with
                  | None => None
                  | Some us' => Some (u' :: us')
                  end
              end
          end in
        match go args with
        | None => None
        | Some args' => Some (t_sym f args')
        end
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    | t_sk (inl y) => Some (t_sk y)
    | t_sk (inr _) => None
    | t_obj o' ty => Some (t_obj o' ty)
    end.

End Read.

(* ------------------------------------------------------------------ *)
(* An instance as rows, foreign keys and attribute values.             *)
(* ------------------------------------------------------------------ *)

(* What the laws compare. R is the type of rows, Val that of values.
     vw_rows e    the rows of entity e
     vw_fk r k    the row foreign key k sends r to
     vw_att r a   the value of attribute a at r *)
Record ecl_view (En Fk Att R Val : Type) : Type := mk_ecl_view {
  vw_rows : En -> list R;
  vw_fk   : R -> Fk -> option R;
  vw_att  : R -> Att -> option Val
}.

Arguments mk_ecl_view {En Fk Att R Val} _ _ _.
Arguments vw_rows {En Fk Att R Val} _ _.
Arguments vw_fk {En Fk Att R Val} _ _ _.
Arguments vw_att {En Fk Att R Val} _ _ _.

(* An output of eval: the rows of e are those evo_ens lists for e (the
   first entry of e counts); foreign keys and values are read from
   evo_fks and evo_atts (the first entry of a row counts). *)
Definition ecl_out_view {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (o : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    : ecl_view En2 Fk2 Att2 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
               (talg_term V Ty Sym Sk Att1 Obj) :=
  let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
  mk_ecl_view
    (fun e => match key_lookup En2_eq_dec e (evo_ens o) with
              | Some p => snd p
              | None => []
              end)
    (fun r k => match key_lookup RD r (evo_fks o) with
                | Some l => key_lookup Fk2_eq_dec k l
                | None => None
                end)
    (fun r a => match key_lookup RD r (evo_atts o) with
                | Some l => key_lookup Att2_eq_dec a l
                | None => None
                end).

(* Saturated tables with their type algebra: rows sat_en, foreign keys
   sat_fk, values talg_att_value. *)
Definition ecl_tables_view {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (J : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    : ecl_view En Fk Att nat (talg_term V Ty Sym Sk Att Obj) :=
  mk_ecl_view
    (fun e => sat_en En_eq_dec J e)
    (fun x k => sat_fk Fk_eq_dec J k x)
    (fun x a => talg_att_value Att_eq_dec Sk_eq_dec A x a).

(* Two instances over the schema S, rows and foreign keys: f e is, for
   each entity e of S, a bijection from the rows of e in v1 onto the
   rows of e in v2 (it sends rows to rows, is one to one on them, and
   every row of v2 is the image of one), and for each foreign key
   k: e -> e' of S (the first entry of k counts) and each row r of e
   in v1, k has a value z at r in v1, z is a row of e' in v1, and k has
   the value f e' z at f e r in v2. Since f e' sends rows of e' to rows
   of e' and every row of v2 is hit, the foreign keys of v2 then also
   go from rows to rows. No order of rows is compared. *)
Definition ecl_iso_rows {V Ty En Sym Fk Att Obj R1 R2 Val1 Val2 : Type}
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (S : schema V Ty En Sym Fk Att Obj)
    (v1 : ecl_view En Fk Att R1 Val1) (v2 : ecl_view En Fk Att R2 Val2)
    (f : En -> R1 -> R2) : Prop :=
  (forall e r, In e (sch_ens S) -> In r (vw_rows v1 e) ->
     In (f e r) (vw_rows v2 e))
  /\ (forall e r s, In e (sch_ens S) ->
        In r (vw_rows v1 e) -> In s (vw_rows v1 e) -> f e r = f e s -> r = s)
  /\ (forall e s, In e (sch_ens S) -> In s (vw_rows v2 e) ->
        exists r, In r (vw_rows v1 e) /\ f e r = s)
  /\ (forall k e e' r,
        key_lookup Fk_eq_dec k (sch_fks S) = Some (e, e') ->
        In e (sch_ens S) ->
        In r (vw_rows v1 e) ->
        exists z, vw_fk v1 r k = Some z /\ In z (vw_rows v1 e')
                  /\ vw_fk v2 (f e r) k = Some (f e' z)).

(* Attribute values: for each attribute a: e -> ty of S (the first
   entry of a counts) and each row r of e in v1, a has a value u at r in
   v1 and a value w at f e r in v2, and w read as a value of v1 (g) is
   u. *)
Definition ecl_iso_atts {V Ty En Sym Fk Att Obj R1 R2 Val1 Val2 : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (S : schema V Ty En Sym Fk Att Obj)
    (v1 : ecl_view En Fk Att R1 Val1) (v2 : ecl_view En Fk Att R2 Val2)
    (f : En -> R1 -> R2) (g : Val2 -> option Val1) : Prop :=
  forall a e ty r,
    key_lookup Att_eq_dec a (sch_atts S) = Some (e, ty) ->
    In e (sch_ens S) ->
    In r (vw_rows v1 e) ->
    exists u w, vw_att v1 r a = Some u /\ vw_att v2 (f e r) a = Some w
                /\ g w = Some u.

(* ------------------------------------------------------------------ *)
(* The scope.                                                          *)
(* ------------------------------------------------------------------ *)

(* The schema S is over the empty typeside and has no attributes. *)
Definition ecl_empty_ts {V Ty En Sym Fk Att Obj : Type}
    (S : schema V Ty En Sym Fk Att Obj) : Prop :=
  sch_ts S = ts_empty /\ sch_atts S = [].

(* Q is a query from q_src Q to q_dst Q:
     - one typeside for source and target;
     - source and target schemas are well formed (sch_wf);
     - eval_query_check accepts Q (eqc_ok; query-level
       dont_validate_unsafe off), with deciders d_of that answer rightly
       on every collage they are built for;
     - every FROM variable is entity-sorted;
     - the FROM variables of each block are pairwise distinct. *)
Definition ecl_query_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d_of : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (collage V Ty En1 Sym Fk1 Att1 V V Obj))
    (qfuel : nat) (fk_dv : Fk2 -> bool)
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) : Prop :=
  sch_ts (q_src Q) = sch_ts (q_dst Q)
  /\ Spec.base_schema_check.sch_wf java_tys obj_test (q_src Q)
  /\ Spec.base_schema_check.sch_wf java_tys obj_test (q_dst Q)
  /\ (forall e, Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec
                  Obj_eq_dec En1_eq_dec (d_of e))
  /\ Spec.eval_query_check.eval_query_check java_tys java_tys obj_test
       V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel fk_dv false Q
     = Spec.eval_query_check.eqc_ok
  /\ (forall e b, q_block_of En2_eq_dec Q e = Some b ->
        qb_sks_of (qb_from b) = [])
  /\ (forall e b, q_block_of En2_eq_dec Q e = Some b ->
        NoDup (map fst (qb_from b))).

(* I is a well-formed instance presentation; T is its saturation with
   decider d (answering rightly on every collage it is built for) and
   step limit fuel; A is its type algebra built from T. *)
Definition ecl_inst_ok {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (d : decider V Ty En Sym Fk Att Gen Sk Obj
           (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat)
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj) : Prop :=
  Spec.base_instance_check.inst_wf java_tys obj_test I
  /\ Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec d
  /\ saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel I = run_ok T
  /\ talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
       Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch I) (inst_collage I) T
     = ta_ok A.

(* ------------------------------------------------------------------ *)
(* Propositions (to be proved in Proofs/eval_comp_law.v).              *)
(* ------------------------------------------------------------------ *)

(* Eval along a composite. Q1: S -> T and Q2: T -> U (q_src Q2 is
   q_dst Q1) compose to Q (query_comp, with fresh FROM names nm 0,
   nm 1,..., pairwise distinct). S, T and U are over the empty
   typeside with no attributes; I, on S, has no labelled nulls. I is
   saturated to T with type algebra A; q answers I's questions rightly.
   Eval of Q on I finishes with o; eval of Q1 on I finishes with o1; o1
   reads back as T2, A2; eval of Q2 on T2, A2 with o1's own question
   finishes with o12. Then o and o12 are isomorphic over U by some row
   bijection f, values of o12 read through ecl_unlift. *)
Definition eval_comp_iso : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    exists f : En3 -> eval_row V Ty En3 Sym Fk1 Att1 Gen Sk Obj
                   -> eval_row V Ty En3 Sym Fk2 Att2
                        (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                        (talg_gen Sk Att1) Obj,
      ecl_iso_rows Fk3_eq_dec (q_dst Q2)
        (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
           En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o)
        (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
           En3_eq_dec Fk3_eq_dec Att3_eq_dec RD YD Obj_eq_dec o12)
        f
      /\ ecl_iso_atts Att3_eq_dec (q_dst Q2)
        (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
           En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o)
        (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
           En3_eq_dec Fk3_eq_dec Att3_eq_dec RD YD Obj_eq_dec o12)
        f ecl_unlift.

(* Co-eval along a composite. Q1, Q2, Q and the scope of the queries as
   in eval_comp_iso. J, on U, is the presentation IJ saturated with
   decider dJ and step limit jfuel to the tables JT, with type algebra
   JA; IJ has no labelled nulls. The three co-eval runs use one set of
   options (o, fuel, reduction, require, fast) and deciders dc, d2, d1
   that answer rightly on every collage they are built for; each run
   has its own collage equation order and its own schema expressions.
   Co-eval of Q on J finishes with oc; co-eval of Q2 on J finishes with
   o2; co-eval of Q1 on o2's tables and type algebra, over o2's schema,
   finishes with o1. Then oc's tables and o1's tables are isomorphic
   over S by some row bijection f. S has no attributes, so there are no
   values to compare. *)
Definition coeval_comp_iso : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (jfuel : nat)
         (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att3 Obj)
         (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
         (reduction : Z) (require fast : bool)
         (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
         (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
         (orderc order2 order1 : list nat)
         (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
         (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
         (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj),
    let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec in
    let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec in
    let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks IJ = [] ->
    (* the instance J on U *)
    inst_sch IJ = q_dst Q2 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En3_eq_dec Sym_eq_dec
      Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dJ jfuel IJ JT JA ->
    (* the deciders of the three runs *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec En1_eq_dec dc ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec En2_eq_dec d2 ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec En1_eq_dec d1 ->
    (* the runs *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec
      Obj_eq_dec o dc fuel orderc reduction require fast XJc XQc
      (inst_sch IJ) JT JA Q
    = Spec.eval_coeval.cv_ok oc ->
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec
      Obj_eq_dec o d2 fuel order2 reduction require fast XJ2 XQ2
      (inst_sch IJ) JT JA Q2
    = Spec.eval_coeval.cv_ok o2 ->
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec K3D
      Obj_eq_dec o d1 fuel order1 reduction require fast XJ1 XQ1
      (inst_sch (Spec.eval_coeval.cv_out_pres o2))
      (Spec.eval_coeval.cv_out_tables o2) (Spec.eval_coeval.cv_out_talg o2) Q1
    = Spec.eval_coeval.cv_ok o1 ->
    exists f : En1 -> nat -> nat,
      ecl_iso_rows Fk1_eq_dec (q_src Q1)
        (ecl_tables_view En1_eq_dec Fk1_eq_dec Att1_eq_dec K3D
           (Spec.eval_coeval.cv_out_tables oc)
           (Spec.eval_coeval.cv_out_talg oc))
        (ecl_tables_view En1_eq_dec Fk1_eq_dec Att1_eq_dec K2D
           (Spec.eval_coeval.cv_out_tables o1)
           (Spec.eval_coeval.cv_out_talg o1))
        f.
