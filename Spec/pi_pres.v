(* Piece pi-pres: a presentation of Pi_M(I) over T, and its tables and
   type algebra in the form delta_inst.v takes.
   Given a mapping M from a schema S to a schema T, I's tables IT and
   I's type algebra AI (I an instance over S), and a finished answer o
   of pi_inst.v for M and I:
     - the rows of o: for each part of o in order, the rows (t, j),
       j = 0.. (number of listed elements of the part) - 1, t the
       part's entity;
     - (a) the presentation over T: one generator (t, j) of entity t
       per row; as labelled nulls, AI's generators with their types
       (talg_gen Sk Att1); as equations, for each row in order, its
       foreign-key equations  fk((t, j)) = (t', j')  (from po_fks, in
       the order fks_from gives the foreign keys of T out of t), then
       its attribute equations  att((t, j)) = value  (from po_atts, in
       the order atts_from gives the attributes of T out of t, each
       value an I-term turned into a term of AI by trans_x on IT); then
       each equation (a, b) of AI as  a = b, dropped when a and b are
       the same term;
     - (b) the tables of (a), read off o: row n is the n-th row (t, j)
       of o, of entity t, its representative the generator (t, j); its
       foreign keys those of po_fks; the known rows are the generators;
     - the type algebra of (a) over the tables (b), as base_talg.v's
       talg_of computes it (generators: AI's generators, injected
       left, then x.att for each row x and attribute att leaving its
       entity; equations: those of (a) whose left side has a type, and
       T's equations whose left side has a type at each row,
       translated).
   Every step that can fail gives an error value, never a made-up
   answer: a part whose entity is not an entity of T, a row listed
   twice, a row with no foreign-key or attribute entry, a foreign key
   or attribute missing from an entry, a foreign key sending a row to
   a non-row or to a row of the wrong entity, a value trans_x cannot
   translate, a value holding a variable, a value holding a labelled
   null that is not a generator of AI, a type algebra talg_of cannot
   build; and, in pi_pres_of_inst, the saturation of I and I's type
   algebra.
   Not here: that saturating (a) gives the tables (b), that (a)
   presents Pi_M(I) up to isomorphism (later law rows); the counit
   (pi-counit); how Pi_M(I) is computed (pi-inst).
   Sources: paper PiDeltapreservetypes, the
   table presentations of Piexample/Deltaexample, Remark 6.15 and
   10-impl's canonical presentation of a saturated instance; CQL
   EvalInstance, SaturatedInstance, Instance.eqs.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_term_type Spec.base_typeside_check Spec.pi_inst.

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

(* ------------------------------------------------------------------ *)
(* Why there is no answer.                                             *)
(* ------------------------------------------------------------------ *)

(* Type arguments: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S
   (M's source); En2, Fk2, Att2 those of T (M's target); Gen, Sk the
   generators and labelled nulls of I. A row of o is a pair (t, j)
   (En2 * nat). The labelled nulls of (a) are AI's generators,
   talg_gen Sk Att1.

   pps_sat_I w            saturating I stopped (out of steps included)
   pps_talg_I w           I's type algebra could not be built
   pps_bad_entity t       a part of o has entity t, not an entity of T
   pps_dup_row r          the row r is listed twice (two parts of o
                          with the same entity)
   pps_no_fks r           po_fks has no entry for the row r
   pps_no_fk r fk         the entry of r in po_fks has no foreign key fk
                          (fk a foreign key of T out of r's entity)
   pps_fk_no_row r fk r'  the entry sends fk at r to r', not a row of o
   pps_fk_wrong_entity r fk r' t'   the entry sends fk at r to r', whose
                          entity is not t', fk's target in T
   pps_no_atts r          po_atts has no entry for the row r
   pps_no_att r att       the entry of r in po_atts has no attribute att
                          (att an attribute of T out of r's entity)
   pps_trans r att w      trans_x on IT could not translate the value
                          of att at r (base_talg.v's reason)
   pps_variable r att v   the translated value v holds a variable
   pps_unknown_null r att g   the translated value holds the labelled
                          null g, not a generator of AI
   pps_talg w             talg_of could not build the type algebra of
                          (a) over (b) (base_talg.v's reason) *)
Inductive pi_pres_stop
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type) : Type :=
| pps_sat_I (w : Spec.base_saturate.sat_stop V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
| pps_talg_I (w : Spec.base_talg.talg_stop V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
| pps_bad_entity (t : En2)
| pps_dup_row (r : En2 * nat)
| pps_no_fks (r : En2 * nat)
| pps_no_fk (r : En2 * nat) (fk : Fk2)
| pps_fk_no_row (r : En2 * nat) (fk : Fk2) (r' : En2 * nat)
| pps_fk_wrong_entity (r : En2 * nat) (fk : Fk2) (r' : En2 * nat) (t' : En2)
| pps_no_atts (r : En2 * nat)
| pps_no_att (r : En2 * nat) (att : Att2)
| pps_trans (r : En2 * nat) (att : Att2)
    (w : Spec.base_talg.talg_stop V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
| pps_variable (r : En2 * nat) (att : Att2)
    (v : Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj)
| pps_unknown_null (r : En2 * nat) (att : Att2)
    (g : Spec.base_talg.talg_gen Sk Att1)
| pps_talg (w : Spec.base_talg.talg_stop V Ty En2 Sym Fk2 Att2 (En2 * nat)
                  (Spec.base_talg.talg_gen Sk Att1) Obj).

(* An answer, or why there is none. *)
Inductive pi_pres_run
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A : Type) : Type :=
| ppr_ok (a : A)
| ppr_stop (why : pi_pres_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* ppo_ids      the rows of o, numbered: (n, (t, j)), n = 0, 1,... in
                the order of the rows; n is the row id in ppo_tables
   ppo_pres     (a), the presentation over T
   ppo_tables   (b), the tables of (a), read off o
   ppo_talg     the type algebra of (a) over (b) (talg_of); with
                ppo_tables, the input delta_inst.v takes *)
Record pi_pres_out (V Ty Sym En2 Fk2 Att2 Sk Att1 Obj : Type) : Type :=
  mk_pi_pres_out {
  ppo_ids : list (nat * (En2 * nat));
  ppo_pres : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 (En2 * nat)
               (Spec.base_talg.talg_gen Sk Att1) Obj;
  ppo_tables : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 (En2 * nat)
                 (Spec.base_talg.talg_gen Sk Att1) Obj;
  ppo_talg : Spec.base_talg.talg V Ty Sym (Spec.base_talg.talg_gen Sk Att1)
               Att2 Obj
}.

(* In this file only: the type arguments of the constructors and
   fields above are left for Coq to fill in. *)
#[local] Arguments pps_sat_I {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
#[local] Arguments pps_talg_I {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
#[local] Arguments pps_bad_entity {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} t.
#[local] Arguments pps_dup_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r.
#[local] Arguments pps_no_fks {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r.
#[local] Arguments pps_no_fk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r fk.
#[local] Arguments pps_fk_no_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r fk r'.
#[local] Arguments pps_fk_wrong_entity {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r fk r' t'.
#[local] Arguments pps_no_atts {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r.
#[local] Arguments pps_no_att {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r att.
#[local] Arguments pps_trans {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r att w.
#[local] Arguments pps_variable {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r att v.
#[local] Arguments pps_unknown_null {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r att g.
#[local] Arguments pps_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
#[local] Arguments ppr_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} a.
#[local] Arguments ppr_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} why.
#[local] Arguments mk_pi_pres_out {V Ty Sym En2 Fk2 Att2 Sk Att1 Obj} _ _ _ _.
#[local] Arguments ppo_ids {V Ty Sym En2 Fk2 Att2 Sk Att1 Obj} _.
#[local] Arguments ppo_pres {V Ty Sym En2 Fk2 Att2 Sk Att1 Obj} _.
#[local] Arguments ppo_tables {V Ty Sym En2 Fk2 Att2 Sk Att1 Obj} _.
#[local] Arguments ppo_talg {V Ty Sym En2 Fk2 Att2 Sk Att1 Obj} _.

(* Equality of rows (t, j) is decidable when equality of entities is. *)
Definition pi_pres_row_eq_dec {En2 : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (r s : En2 * nat) : {r = s} + {r <> s}.
Proof.
  decide equality; first [ apply Nat.eq_dec | apply En2_eq_dec ].
Defined.

Section PiPres.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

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
    (pi_pres_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation out :=
    (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation prow := (En2 * nat)%type.
  Local Abbreviation nul := (Spec.base_talg.talg_gen Sk Att1).
  Local Abbreviation presI :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tabI :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation taI := (Spec.base_talg.talg V Ty Sym Sk Att1 Obj).
  (* A term of AI. *)
  Local Abbreviation ttmI := (Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj).
  (* A term of I. *)
  Local Abbreviation tmI := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
  (* A term of (a). *)
  Local Abbreviation tmP := (Spec.base_term.term V Ty Sym Fk2 Att2 prow nul Obj).
  Local Abbreviation ieqP :=
    (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2 prow nul Obj).
  Local Abbreviation presP :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 prow nul Obj).
  Local Abbreviation tabP :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 prow nul Obj).
  Local Abbreviation decI :=
    (Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
       (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj)).

  Local Abbreviation prow_eq_dec := (pi_pres_row_eq_dec En2_eq_dec).
  Local Abbreviation nul_eq_dec :=
    (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec).

  (* ---------------------------------------------------------------- *)
  (* Plumbing.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* Go on with the value, or pass the reason on unchanged. *)
  Definition pp_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | ppr_ok a => f a
    | ppr_stop w => ppr_stop w
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint pp_map {A B : Type} (f : A -> run B) (l : list A) : run (list B) :=
    match l with
    | [] => ppr_ok []
    | a :: l' =>
        match f a with
        | ppr_stop w => ppr_stop w
        | ppr_ok b =>
            match pp_map f l' with
            | ppr_stop w => ppr_stop w
            | ppr_ok bs => ppr_ok (b :: bs)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The rows of o.                                                    *)
  (* ---------------------------------------------------------------- *)

  (* For each part of o in order, the rows (t, j), t the part's entity,
     j = 0.. (number of listed elements) - 1.  pi_inst.v: row (t, j)
     is the j-th listed element of the part at t. *)
  Definition pi_pres_rows (o : out) : list prow :=
    flat_map (fun p => map (fun j => (Spec.pi_inst.pp_en p, j))
                           (seq 0 (length (Spec.pi_inst.pp_elems p))))
             (Spec.pi_inst.po_parts o).

  (* The rows numbered 0, 1,... in order. *)
  Definition pi_pres_ids (rows : list prow) : list (nat * prow) :=
    combine (seq 0 (length rows)) rows.

  (* The number of row r, its first entry. None: r is not a row. *)
  Fixpoint pp_id_of (ids : list (nat * prow)) (r : prow) : option nat :=
    match ids with
    | [] => None
    | (n, s) :: ids' => if prow_eq_dec r s then Some n else pp_id_of ids' r
    end.

  (* Each row's entity is an entity of T, and no row is listed twice;
     else the first row in order that fails. seen: the rows before. *)
  Fixpoint pp_check_rows (M : mp) (seen : list prow) (rows : list prow)
      : run unit :=
    match rows with
    | [] => ppr_ok tt
    | r :: rows' =>
        if existsb (fun t => if En2_eq_dec t (fst r) then true else false)
                   (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M))
        then
          if existsb (fun s => if prow_eq_dec r s then true else false) seen
          then ppr_stop (pps_dup_row r)
          else pp_check_rows M (r :: seen) rows'
        else ppr_stop (pps_bad_entity (fst r))
    end.

  (* ---------------------------------------------------------------- *)
  (* Terms of AI as terms of (a).                                     *)
  (* ---------------------------------------------------------------- *)

  (* A term of AI read as a term of (a): a generator g of AI (a
     labelled null of (a)) stays the labelled null g; a variable, a
     typeside symbol, an external value stay. A term of AI has no
     attribute, foreign key or generator (their types are empty). *)
  Fixpoint pp_embed (t : ttmI) {struct t} : tmP :=
    match t with
    | Spec.base_term.t_var v => Spec.base_term.t_var v
    | Spec.base_term.t_sym f args =>
        let fix go (ts : list ttmI) : list tmP :=
          match ts with
          | [] => []
          | u :: us => pp_embed u :: go us
          end in
        Spec.base_term.t_sym f (go args)
    | Spec.base_term.t_att a _ => match a with end
    | Spec.base_term.t_fk k _ => match k with end
    | Spec.base_term.t_gen g => match g with end
    | Spec.base_term.t_sk s => Spec.base_term.t_sk s
    | Spec.base_term.t_obj o ty => Spec.base_term.t_obj o ty
    end.

  (* Does the term hold a variable? *)
  Fixpoint pp_has_var (t : ttmI) {struct t} : bool :=
    match t with
    | Spec.base_term.t_var _ => true
    | Spec.base_term.t_sym _ args =>
        let fix go (ts : list ttmI) : bool :=
          match ts with
          | [] => false
          | u :: us => orb (pp_has_var u) (go us)
          end in
        go args
    | _ => false
    end.

  (* The first labelled null of the term, left to right, that is not a
     generator of AI. None: every one is. *)
  Fixpoint pp_bad_null (AI : taI) (t : ttmI) {struct t} : option nul :=
    match t with
    | Spec.base_term.t_sk g =>
        if Spec.base_talg.talg_gen_mem Att1_eq_dec Sk_eq_dec g
             (Spec.base_talg.talg_sks AI)
        then None else Some g
    | Spec.base_term.t_sym _ args =>
        let fix go (ts : list ttmI) : option nul :=
          match ts with
          | [] => None
          | u :: us =>
              match pp_bad_null AI u with
              | Some g => Some g
              | None => go us
              end
          end in
        go args
    | _ => None
    end.

  (* ---------------------------------------------------------------- *)
  (* One row.                                                          *)
  (* ---------------------------------------------------------------- *)

  (* The value v (an I-term) of attribute att at row r, as a term of
     (a): translated by trans_x on I's tables, then read as a term of
     (a). It must hold no variable and only generators of AI as
     labelled nulls. *)
  Definition pp_value (IT : tabI) (AI : taI) (r : prow) (att : Att2) (v : tmI)
      : run tmP :=
    match Spec.base_talg.trans_x Fk1_eq_dec Gen_eq_dec IT v with
    | Spec.base_talg.ta_stop w => ppr_stop (pps_trans r att w)
    | Spec.base_talg.ta_ok y =>
        if pp_has_var y then ppr_stop (pps_variable r att y)
        else
          match pp_bad_null AI y with
          | Some g => ppr_stop (pps_unknown_null r att g)
          | None => ppr_ok (pp_embed y)
          end
    end.

  (* The foreign key fk (target t') at row r: the row number it sends r
     to, and the equation  fk(r) = r'. *)
  Definition pp_fk (o : out) (ids : list (nat * prow)) (r : prow)
      (fkl : list (Fk2 * prow)) (fk : Fk2) (t' : En2)
      : run ((Fk2 * nat) * ieqP) :=
    match Spec.base_saturate.key_lookup Fk2_eq_dec fk fkl with
    | None => ppr_stop (pps_no_fk r fk)
    | Some r' =>
        match pp_id_of ids r' with
        | None => ppr_stop (pps_fk_no_row r fk r')
        | Some n =>
            if En2_eq_dec (fst r') t' then
              ppr_ok ((fk, n),
                      Spec.base_instance.Build_inst_eq
                        (Spec.base_term.t_fk fk (Spec.base_term.t_gen r))
                        (Spec.base_term.t_gen r'))
            else ppr_stop (pps_fk_wrong_entity r fk r' t')
        end
    end.

  (* The attribute att at row r: the equation  att(r) = value. *)
  Definition pp_att (IT : tabI) (AI : taI) (r : prow)
      (attl : list (Att2 * tmI)) (att : Att2) : run ieqP :=
    match Spec.base_saturate.key_lookup Att2_eq_dec att attl with
    | None => ppr_stop (pps_no_att r att)
    | Some v =>
        pp_bind (pp_value IT AI r att v) (fun e =>
          ppr_ok (Spec.base_instance.Build_inst_eq
                    (Spec.base_term.t_att att (Spec.base_term.t_gen r)) e))
    end.

  (* Row r = (t, j): its foreign keys (in fks_from order), each with the
     row number it goes to; and its equations, the foreign-key ones (in
     fks_from order), then the attribute ones (in atts_from order). *)
  Definition pp_row (M : mp) (o : out) (ids : list (nat * prow))
      (IT : tabI) (AI : taI) (r : prow)
      : run (list (Fk2 * nat) * list ieqP) :=
    let T := Spec.base_mapping.map_dst M in
    match Spec.base_saturate.key_lookup prow_eq_dec r (Spec.pi_inst.po_fks o) with
    | None => ppr_stop (pps_no_fks r)
    | Some fkl =>
        match Spec.base_saturate.key_lookup prow_eq_dec r (Spec.pi_inst.po_atts o) with
        | None => ppr_stop (pps_no_atts r)
        | Some attl =>
            pp_bind
              (pp_map (fun p => pp_fk o ids r fkl (fst p) (snd p))
                      (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec T (fst r)))
              (fun fks =>
                 pp_bind
                   (pp_map (fun p => pp_att IT AI r attl (fst p))
                           (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec T (fst r)))
                   (fun att_eqs =>
                      ppr_ok (map fst fks, map snd fks ++ att_eqs)))
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The presentation, its tables and type algebras.                   *)
  (* ---------------------------------------------------------------- *)

  (* Each equation (a, b) of AI as  a = b  over (a), dropped when the
     two sides are the same term (CQL Instance.eqs: reprT(a) = reprT(b)
     is added only when the two differ). *)
  Definition pp_talg_eqs (AI : taI) : list ieqP :=
    flat_map (fun e =>
                let a := pp_embed (fst e) in
                let b := pp_embed (snd e) in
                if Spec.base_term.term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec
                     Fk2_eq_dec Att2_eq_dec prow_eq_dec nul_eq_dec Obj_eq_dec a b
                then [] else [Spec.base_instance.Build_inst_eq a b])
             (Spec.base_talg.talg_eqs AI).

  (* The presentation (a), the tables (b), and the type algebra of (a),
     from M, I's tables IT, I's type algebra AI and pi_inst.v's answer
     o. *)
  Definition pi_pres (M : mp) (IT : tabI) (AI : taI) (o : out)
      : run (pi_pres_out V Ty Sym En2 Fk2 Att2 Sk Att1 Obj) :=
    let rows := pi_pres_rows o in
    pp_bind (pp_check_rows M [] rows) (fun _ =>
    let ids := pi_pres_ids rows in
    pp_bind (pp_map (pp_row M o ids IT AI) rows) (fun data =>
    let P : presP :=
      Spec.base_instance.Build_inst_pres (Spec.base_mapping.map_dst M)
        (map (fun r => (r, fst r)) rows)
        (Spec.base_talg.talg_sks AI)
        (List.concat (map snd data) ++ pp_talg_eqs AI) in
    let TB : tabP :=
      Spec.base_saturate.mk_sat_tables
        (map (fun p => (fst p, (fst (snd p), Spec.base_term.t_gen (snd p)))) ids)
        (combine (map fst ids) (map fst data))
        (map (fun p => (Spec.base_term.t_gen (snd p), fst p)) ids) in
    match Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec prow_eq_dec nul_eq_dec Obj_eq_dec
            (Spec.base_mapping.map_dst M) (Spec.base_collage.inst_collage P) TB with
    | Spec.base_talg.ta_stop w => ppr_stop (pps_talg w)
    | Spec.base_talg.ta_ok A =>
        ppr_ok (mk_pi_pres_out ids P TB A)
    end)).

  (* The same, from I's presentation IP: I's tables are its saturation
     (decider dI, step limit fuel: those given to pi_inst.v for o), I's
     type algebra is talg_of of them. *)
  Definition pi_pres_of_inst (dI : decI) (fuel : nat) (M : mp) (IP : presI)
      (o : out) : run (pi_pres_out V Ty Sym En2 Fk2 Att2 Sk Att1 Obj) :=
    match Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec
            dI fuel IP with
    | Spec.base_saturate.run_stop w => ppr_stop (pps_sat_I w)
    | Spec.base_saturate.run_ok IT =>
        match Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                (Spec.base_instance.inst_sch IP)
                (Spec.base_collage.inst_collage IP) IT with
        | Spec.base_talg.ta_stop w => ppr_stop (pps_talg_I w)
        | Spec.base_talg.ta_ok AI => pi_pres M IT AI o
        end
    end.

End PiPres.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_pres.v). Statements only.               *)
(* ------------------------------------------------------------------ *)

(* On an answer, (a) is over T, its generators are the rows of o, each
   of its entity, in order, and its labelled nulls are AI's generators
   with their types. *)
Definition pi_pres_gens : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (out : pi_pres_out V Ty Sym En2 Fk2 Att2 Sk Att1 Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    pi_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M IT AI o = ppr_ok out ->
    Spec.base_instance.inst_sch (ppo_pres out) = Spec.base_mapping.map_dst M
    /\ Spec.base_instance.inst_gens (ppo_pres out)
       = map (fun r => (r, fst r))
             (pi_pres_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj o)
    /\ Spec.base_instance.inst_sks (ppo_pres out) = Spec.base_talg.talg_sks AI.

(* On an answer, row n of (b) is the n-th row (t, j) of o: of entity t,
   represented by the generator (t, j), which is known to be row n. *)
Definition pi_pres_tables_rows : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (out : pi_pres_out V Ty Sym En2 Fk2 Att2 Sk Att1 Obj)
         (n : nat) (r : En2 * nat),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    pi_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M IT AI o = ppr_ok out ->
    nth_error (pi_pres_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj o) n
      = Some r ->
    In n (Spec.base_saturate.sat_en En2_eq_dec (ppo_tables out) (fst r))
    /\ Spec.base_saturate.sat_repr (ppo_tables out) n
       = Some (Spec.base_term.t_gen r)
    /\ Spec.base_saturate.sat_gen Fk2_eq_dec
         (pi_pres_row_eq_dec En2_eq_dec) (ppo_tables out) r = Some n.
