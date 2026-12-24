(* Piece pi-fk-path-comp: following a path of T in po_fks reaches the
   row that is alpha precomposed with Delta_M(y(path)).
   For a mapping M: S -> T and an instance I on S, pi_inst.v computes
   Pi_M(I) as tables. A row (t, j) is a transform
       alpha: Delta_M(y(t)) -> I.
   One foreign key fk: t -> t' acts on it by precomposition with
   Delta_M(y(fk)), followed by a search for the row of t' that agrees
   with the precomposition (pi_fk_one: same assignment of rows of I to
   the generators, free nulls the decider calls equal); po_fks records
   the row found. Following a path p = f1.....fn of T from t one
   foreign key at a time (pi_fk_sound.v's pfs_eval) is stated here to
   reach the row that pi_fk_one's reading of the precomposition of
   alpha with Delta_M(y(p)) describes:
     - its assignment is alpha's assignment precomposed with y(p);
     - each of its free nulls has a value provably equal in I to
       alpha's image of the null y(p) sends it to.

   How y(p) is written (no file defines it for a path): as
   pi_inst.v writes y(fk), on the tables of the representables. A row
   x' of y(t_n) goes to the row of y(t) of the term obtained from x''s
   representative by putting p(generator) for its generator, that is
   pi_inst.v's pi_shift once per foreign key of p (fold_right), and
   reading the row with talg_nf in the tables of y(t). For a path of
   one foreign key this is exactly pi_inst.v's pi_fk_row, and the
   assignment and wanted values below are exactly the `a` and `want`
   that pi_fk_one computes.
*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_inst Spec.pi_fk_sound Spec.pi_universal
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_saturate
  Spec.base_decide Spec.base_collage Spec.base_term_type Spec.base_talg
  Spec.base_transform Spec.delta_inst.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section PiFkPathComp.

  (* V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S (M's source);
     En2, Fk2, Att2 those of T (M's target); Gen, Sk the generators and
     labelled nulls of I (on S). *)
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

  Local Abbreviation tmT := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation tmY := (term V Ty Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation schT := (Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Empty_set Att2).
  Local Abbreviation part :=
    (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation elem :=
    (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).

  (* ---------------------------------------------------------------- *)
  (* A path of T.                                                      *)
  (* ---------------------------------------------------------------- *)

  (* The foreign keys of the path u in the variable x, first applied
     first: x gives [], fk(a) gives a's keys then fk. Anything else (a
     variable other than x, an attribute, a symbol, an external value)
     is no path: None. *)
  Fixpoint pfc_path_fks (x : V) (u : tmT) : option (list Fk2) :=
    match u with
    | t_var v => if V_eq_dec v x then Some [] else None
    | t_fk k a =>
        match pfc_path_fks x a with
        | Some ks => Some (ks ++ [k])
        | None => None
        end
    | _ => None
    end.

  (* The entity where the foreign keys ks, followed from t, end: each
     key's entry in T's foreign keys (the first entry of a key counts)
     must start where the path is. None when a key has no entry or
     starts elsewhere. *)
  Fixpoint pfc_path_end (sc : schT) (t : En2) (ks : list Fk2) : option En2 :=
    match ks with
    | [] => Some t
    | k :: ks' =>
        match Spec.base_saturate.key_lookup Fk2_eq_dec k
                (Spec.base_schema.sch_fks sc) with
        | Some (s, t') =>
            if En2_eq_dec s t then pfc_path_end sc t' ks' else None
        | None => None
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* y(p) on the tables of the representables.                         *)
  (* ---------------------------------------------------------------- *)

  (* y(p) on a term of y(t_n): its generator becomes
     p(generator of y(t)) = fn(...f1(generator)), by pi_inst.v's
     pi_shift once per key: pi_shift f1 (pi_shift f2 (... (pi_shift fn
     u))). For ks = [fk] this is pi_shift fk u. *)
  Definition pfc_shift (ks : list Fk2) (u : tmY) : tmY :=
    fold_right (Spec.pi_inst.pi_shift V Ty Sym Fk2 Att2 Obj) u ks.

  (* The row of y(t) (part P) that y(p) sends row xn of y(t_n) (part
     Pn) to: the row, in the tables of y(t), of xn's representative
     with p(generator) for its generator. For ks = [fk] this is
     pi_inst.v's pi_fk_row P Pn fk xn, with None for its two failures.
     None when xn has no representative or the term has no row. *)
  Definition pfc_path_row (P Pn : part) (ks : list Fk2) (xn : nat)
      : option nat :=
    match Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab Pn) xn with
    | None => None
    | Some rep =>
        Spec.base_talg.talg_nf Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
          (Spec.pi_inst.pp_ytab P) (pfc_shift ks rep)
    end.

  (* Apply f to each element in order; None as soon as one gives None. *)
  Fixpoint pfc_omap {A B : Type} (f : A -> option B) (l : list A)
      : option (list B) :=
    match l with
    | [] => Some []
    | a :: l' =>
        match f a with
        | None => None
        | Some b =>
            match pfc_omap f l' with
            | None => None
            | Some bs => Some (b :: bs)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* alpha precomposed with Delta_M(y(p)), read as pi_fk_one reads it. *)
  (* ---------------------------------------------------------------- *)

  (* The assignment: each generator (en, x') of Delta_M(y(t_n)), in
     its order, goes to alpha's row for (en, x), x the row of y(t) that
     y(p) sends x' to (pi_fk_one's `a`, with pfc_path_row for
     pi_fk_row). None when a row or an image is missing. *)
  Definition pfc_pre_assign (P Pn : part) (ks : list Fk2) (alpha : elem)
      : option (list (row * nat)) :=
    pfc_omap (fun gp =>
        let r' := fst gp in
        match pfc_path_row P Pn ks (snd r') with
        | None => None
        | Some x =>
            match Spec.base_saturate.key_lookup
                    (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (fst r', x)
                    (Spec.pi_inst.pe_assign alpha) with
            | None => None
            | Some i => Some (r', i)
            end
        end)
      (Spec.base_instance.inst_gens
         (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta Pn))).

  (* The wanted values of the free nulls: each free null x'.att of
     Delta_M(y(t_n)) (in the order of Pn's plan) with alpha's image of
     x.att, x the row of y(t) that y(p) sends x' to (pi_fk_one's
     `want`, with pfc_path_row for pi_fk_row). None when a row or an
     image is missing. *)
  Definition pfc_pre_want (P Pn : part) (ks : list Fk2) (alpha : elem)
      : option (list (ygen * tmI)) :=
    pfc_omap (fun g : ygen =>
        match g with
        | inl e => Empty_set_rect (fun _ => option (ygen * tmI)) e
        | inr (x', att) =>
            match pfc_path_row P Pn ks x' with
            | None => None
            | Some x =>
                match Spec.base_transform.tf_sk_img
                        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                        (Spec.pi_inst.pe_tf alpha) (inr (x, att)) with
                | None => None
                | Some v => Some (g, v)
                end
            end
        end)
      (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj
         (Spec.pi_inst.pp_plan Pn)).

End PiFkPathComp.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_fk_path_comp.v). Statement only.        *)
(* ------------------------------------------------------------------ *)

(* With every listable class of an external type listed completely
   (pu_enum_complete: whenever pi_inst declares external values to I's
   decider, every value the class test accepts is among them; the wide
   reading of literals), in pi_universal.v's setting (S, T and M well
   formed over one typeside, M respecting S's equations, I a
   well-formed instance on M's source schema, the deciders dI and dY
   answering rightly, and Pi_M(I) finished with answer o), with no
   entity listed twice in S:
   for every row (t, j) of Pi_M(I) (alpha) and every path u of T in the
   variable x whose foreign keys ks go from t to t', following u from
   (t, j) in po_fks reaches a row (t', j') (beta) such that
     - beta's assignment is alpha's precomposed with y(p);
     - each free null of beta's part has, under beta, a value provably
       equal in I to alpha's image of the null y(p) sends it to. *)
Definition pi_fk_path_comp : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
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
         (fk_var : V)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (t : En2) (j : nat)
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
         (x : V) (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj)
         (ks : list Fk2) (t' : En2),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY
      fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
    pfc_path_fks V_eq_dec x u = Some ks ->
    pfc_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t ks
      = Some t' ->
    exists (j' : nat)
           (beta : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
           (P P' : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                     Gen Sk Obj)
           (a : list (Spec.delta_inst.delta_row En1 * nat))
           (want : list (Spec.base_talg.talg_gen Empty_set Att2
                         * term V Ty Sym Fk1 Att1 Gen Sk Obj)),
      Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        o x (t, j) u
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j'))
      /\ Spec.pi_universal.pu_row En2_eq_dec o (t', j') = Some beta
      /\ Spec.pi_universal.pu_part En2_eq_dec o t = Some P
      /\ Spec.pi_universal.pu_part En2_eq_dec o t' = Some P'
      /\ pfc_pre_assign En1_eq_dec Fk2_eq_dec P P' ks alpha = Some a
      /\ Spec.pi_inst.pe_assign beta = a
      /\ pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' ks alpha = Some want
      /\ (forall g v,
            In (g, v) want ->
            exists w,
              Spec.base_transform.tf_sk_img
                (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                (Spec.pi_inst.pe_tf beta) g = Some w
              /\ Spec.pi_universal.pu_eqI java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                   Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o w v).
