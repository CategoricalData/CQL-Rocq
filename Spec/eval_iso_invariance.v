(* Piece eval-iso-invariance: eval and co-eval give isomorphic answers
   on isomorphic inputs.
   An isomorphism of inputs is a renaming: the second input is the
   first carried along a one-to-one map p on row ids (and, for co-eval,
   a one-to-one map sn on the input's labelled nulls). Everything the
   run reads is carried with it: the tables (rows, representatives,
   foreign keys, the term-to-row index), the type algebra, and the
   decider. Nothing else is assumed about the two inputs.
     - eval_iso_invariance    two runs of eval_inst (eval_inst.v) of
                              one query Q, on I and on I renamed by
                              p, that both finish: the second answer's
                              type algebra is the first's renamed, and
                              some f is an isomorphism (eil_iso of
                              eval_id_law.v) from the first answer to
                              the second under which each attribute
                              value is the first's value renamed;
     - coeval_iso_invariance  two runs of coeval_tables
                              (eval_coeval.v) of one query Q, on J and
                              on J renamed by p and sn, with deciders
                              that agree along the renaming, that both
                              finish: the second answer's presentation
                              is the first's renamed, and some f is an
                              isomorphism from the first answer's
                              tables to the second's under which each
                              attribute value a(r) is the first's
                              renamed.
   Nothing is claimed about runs that stop.*)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard.
(* Loaded without Import: their names are used qualified only. *)
From CqlCoq Require Spec.base_schema Spec.rel_query Spec.eval_inst
  Spec.eval_coeval_pres Spec.eval_coeval Spec.eval_id_law Spec.sigma_check.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Renaming an input.                                                  *)
(* ------------------------------------------------------------------ *)

(* f is one to one. *)
Definition eii_injective {A B : Type} (f : A -> B) : Prop :=
  forall x y, f x = f y -> x = y.

(* A generator of a type algebra (base_talg.v talg_gen) renamed: a
   labelled null s becomes sn s; the value x.a of attribute a at row x
   becomes (p x).a. *)
Definition eii_tgen_ren {Sk Att : Type} (p : nat -> nat) (sn : Sk -> Sk)
    (y : talg_gen Sk Att) : talg_gen Sk Att :=
  match y with
  | inl s => inl (sn s)
  | inr (x, a) => inr (p x, a)
  end.

(* A term of a type algebra with each generator renamed. *)
Definition eii_ttm_ren {V Ty Sym Sk Att Obj : Type} (p : nat -> nat)
    (sn : Sk -> Sk) (t : talg_term V Ty Sym Sk Att Obj)
    : talg_term V Ty Sym Sk Att Obj :=
  Spec.eval_coeval_pres.ce_term_map
    (fun e : Empty_set => e) (fun e : Empty_set => e)
    (fun e : Empty_set => e) (eii_tgen_ren p sn) t.

(* A type algebra renamed: each generator (with its type, in place) and
   each equation (both sides, in place). *)
Definition eii_talg_ren {V Ty Sym Sk Att Obj : Type} (p : nat -> nat)
    (sn : Sk -> Sk) (A : talg V Ty Sym Sk Att Obj) : talg V Ty Sym Sk Att Obj :=
  mk_talg
    (map (fun g => (eii_tgen_ren p sn (fst g), snd g)) (talg_sks A))
    (map (fun e => (eii_ttm_ren p sn (fst e), eii_ttm_ren p sn (snd e)))
         (talg_eqs A)).

(* A term of an instance with each labelled null renamed by sn
   (generators, foreign keys and attributes kept). *)
Definition eii_tm_ren {V Ty Sym Fk Att Gen Sk Obj : Type} (sn : Sk -> Sk)
    (t : term V Ty Sym Fk Att Gen Sk Obj) : term V Ty Sym Fk Att Gen Sk Obj :=
  Spec.eval_coeval_pres.ce_term_map (fun k : Fk => k) (fun a : Att => a)
    (fun g : Gen => g) sn t.

(* Saturated tables renamed: each row id x becomes p x (in sat_rows,
   in sat_fks as key and as target, in sat_nfs as value); each
   representative and each term of sat_nfs has its labelled nulls
   renamed by sn. The order of every list is kept. *)
Definition eii_tables_ren {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (p : nat -> nat) (sn : Sk -> Sk)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    : sat_tables V Ty En Sym Fk Att Gen Sk Obj :=
  mk_sat_tables
    (map (fun r => (p (fst r), (fst (snd r), eii_tm_ren sn (snd (snd r)))))
         (sat_rows T))
    (map (fun r => (p (fst r), map (fun kv => (fst kv, p (snd kv))) (snd r)))
         (sat_fks T))
    (map (fun r => (eii_tm_ren sn (fst r), p (snd r))) (sat_nfs T)).

(* ------------------------------------------------------------------ *)
(* The renaming that co-eval's answer inherits.                        *)
(* ------------------------------------------------------------------ *)

(* A generator (v, j, t) of co-eval's answer (eval_coeval_pres.v
   ce_gen; j a row of J) becomes (v, p j, t). *)
Definition eii_cgen_ren {V En2 : Type} (p : nat -> nat)
    (g : Spec.eval_coeval_pres.ce_gen V En2)
    : Spec.eval_coeval_pres.ce_gen V En2 :=
  match g with
  | (v, j, t) => (v, p j, t)
  end.

(* A labelled null of co-eval's answer (ce_sk): inl (v, j, t) becomes
   inl (v, p j, t); inr y, y a generator of J's type algebra, becomes
   inr y renamed (eii_tgen_ren). *)
Definition eii_csk_ren {V En2 Sk Att2 : Type} (p : nat -> nat) (sn : Sk -> Sk)
    (k : Spec.eval_coeval_pres.ce_sk V En2 Sk Att2)
    : Spec.eval_coeval_pres.ce_sk V En2 Sk Att2 :=
  match k with
  | inl g => inl (eii_cgen_ren p g)
  | inr y => inr (eii_tgen_ren p sn y)
  end.

(* A term over co-eval's generators and labelled nulls, renamed. *)
Definition eii_cterm_ren {V Ty Sym Fk Att En2 Sk Att2 Obj : Type}
    (p : nat -> nat) (sn : Sk -> Sk)
    (t : term V Ty Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En2)
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
    : term V Ty Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En2)
        (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj :=
  Spec.eval_coeval_pres.ce_term_map (fun k : Fk => k) (fun a : Att => a)
    (eii_cgen_ren p) (eii_csk_ren p sn) t.

(* A presentation over co-eval's generators and labelled nulls,
   renamed: the schema kept; each generator, labelled null and both
   sides of each equation renamed, in place. *)
Definition eii_pres_ren {V Ty En Sym Fk Att En2 Sk Att2 Obj : Type}
    (p : nat -> nat) (sn : Sk -> Sk)
    (P : inst_pres V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En2)
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
    : inst_pres V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En2)
        (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj :=
  Build_inst_pres (inst_sch P)
    (map (fun g => (eii_cgen_ren p (fst g), snd g)) (inst_gens P))
    (map (fun k => (eii_csk_ren p sn (fst k), snd k)) (inst_sks P))
    (map (fun e => Build_inst_eq (eii_cterm_ren p sn (ieq_lhs e))
                                 (eii_cterm_ren p sn (ieq_rhs e)))
         (inst_eqs P)).

(* A collage over co-eval's generators and labelled nulls, renamed:
   signature, entities, attributes and foreign keys kept; each
   generator, labelled null and both sides of each equation renamed, in
   place; contexts kept. *)
Definition eii_col_ren {V Ty En Sym Fk Att En2 Sk Att2 Obj : Type}
    (p : nat -> nat) (sn : Sk -> Sk)
    (C : collage V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En2)
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)
    : collage V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En2)
        (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj :=
  Build_collage (col_sig C) (col_ens C) (col_atts C) (col_fks C)
    (map (fun g => (eii_cgen_ren p (fst g), snd g)) (col_gens C))
    (map (fun k => (eii_csk_ren p sn (fst k), snd k)) (col_sks C))
    (map (fun e => Build_col_eq (ceq_ctx e) (eii_cterm_ren p sn (ceq_lhs e))
                                (eii_cterm_ren p sn (ceq_rhs e)))
         (col_eqs C)).

(* ------------------------------------------------------------------ *)
(* A decider carried along a renaming.                                 *)
(* ------------------------------------------------------------------ *)

(* b2 is b1 carried along the renaming rn of terms: both built, and the
   second answers on renamed terms what the first answers on the
   originals (any context); or both refused, for the same reason. *)
Definition eii_built_rel {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (rn : term V Ty Sym Fk Att Gen Sk Obj -> term V Ty Sym Fk Att Gen Sk Obj)
    (b1 b2 : built V Ty En Sym Fk Att Gen Sk Obj) : Prop :=
  match b1, b2 with
  | built_ok q1, built_ok q2 =>
      forall c l r, q2 c (rn l) (rn r) = q1 c l r
  | built_refused w1, built_refused w2 => w1 = w2
  | _, _ => False
  end.

(* d2 is d1 carried along the renaming: for every step limit n and every
   theory Z, d2 built at n on Z renamed (cr) is d1 built at n on Z,
   carried along rn. *)
Definition eii_dec_transported {V Ty En Sym Fk Att Gen Sk Obj Th : Type}
    (rn : term V Ty Sym Fk Att Gen Sk Obj -> term V Ty Sym Fk Att Gen Sk Obj)
    (cr : Th -> Th)
    (d1 d2 : decider V Ty En Sym Fk Att Gen Sk Obj Th) : Prop :=
  forall n Z, eii_built_rel rn (d1 n Z) (d2 n (cr Z)).

(* ------------------------------------------------------------------ *)
(* Eval's answer, read as an instance on Q's target.                   *)
(* ------------------------------------------------------------------ *)

(* As eil_eval_view of eval_id_law.v, for a query from S to any T: the
   rows of e are those of the first entry of e in evo_ens; the foreign
   keys and attributes of a row are those of its first entry in evo_fks
   and evo_atts (rows compared by eval_row_eqb), each key's first
   entry. *)
Definition eii_eval_view {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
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
    (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    : Spec.eval_id_law.eil_view En2 Fk2 Att2
        (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
        (talg_term V Ty Sym Sk Att1 Obj) :=
  let eqb := Spec.eval_inst.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
               Gen_eq_dec Sk_eq_dec Obj_eq_dec in
  Spec.eval_id_law.mk_eil_view
    (fun e =>
       match key_lookup En2_eq_dec e (Spec.eval_inst.evo_ens o) with
       | Some pr => Some (snd pr)
       | None => None
       end)
    (fun r k =>
       match Spec.eval_id_law.eil_row_lookup eqb r (Spec.eval_inst.evo_fks o) with
       | Some l => key_lookup Fk2_eq_dec k l
       | None => None
       end)
    (fun r a =>
       match Spec.eval_id_law.eil_row_lookup eqb r (Spec.eval_inst.evo_atts o) with
       | Some l => key_lookup Att2_eq_dec a l
       | None => None
       end).

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/eval_iso_invariance.v). Statements only.   *)
(* ------------------------------------------------------------------ *)

(* Eval. I is given by its tables T, type algebra A and decider q;
   I' is I renamed by a one-to-one p on row ids: tables
   eii_tables_ren p id T, type algebra eii_talg_ren p id A. The decider
   q asks about terms of I, which hold no row ids, so q carried along
   the renaming is q itself. When eval of Q on I finishes with o1 and
   on I' finishes with o2: o2's type algebra is o1's renamed, and some
   f is an isomorphism (eil_iso over Q's target) from o1 to o2 under
   which the value at f e r is the value at r renamed. *)
Definition eval_iso_invariance : Prop :=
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
         (p : nat -> nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o1 o2 : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen Sk Obj),
    let ids := fun s : Sk => s in
    eii_injective p ->
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
    = Spec.eval_inst.ev_ok o1 ->
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q
      (eii_tables_ren p ids T) (eii_talg_ren p ids A) q
    = Spec.eval_inst.ev_ok o2 ->
    Spec.eval_inst.evo_talg o2 = eii_talg_ren p ids (Spec.eval_inst.evo_talg o1)
    /\ exists f,
         Spec.eval_id_law.eil_iso Fk2_eq_dec Att2_eq_dec (Spec.rel_query.q_dst Q)
           (eii_eval_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)
           (eii_eval_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o2)
           (fun w1 w2 => w2 = eii_ttm_ren p ids w1)
           f.

(* Co-eval. J is given by its schema JS, tables JT and type algebra
   JA; J' is J renamed by a one-to-one p on row ids and a one-to-one sn
   on labelled nulls: tables eii_tables_ren p sn JT, type algebra
   eii_talg_ren p sn JA. The decider d2 of the second run is d1
   carried along the renaming co-eval's answer inherits (eii_cterm_ren
   on terms, eii_col_ren on collages). Everything else is the same in
   both runs: the options o, step limit fuel, equation order (positions,
   which the renaming does not move), reduction rounds, consistency
   switches, schema expressions XJ, XQ, schema JS and query Q. When
   both runs finish, with out1 and out2: out2's presentation is out1's
   renamed, and some f is an isomorphism (eil_iso over Q's source) from
   out1's tables to out2's (eil_coeval_view of eval_id_law.v: rows,
   foreign keys, attribute a at a row = a(its representative)) under
   which the value at f e x is the value at x renamed. *)
Definition coeval_iso_invariance : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (p : nat -> nat) (sn : Sk -> Sk)
         (o : diverge_opts)
         (d1 d2 : decider V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                    (collage V Ty En1 Sym Fk1 Att1
                       (Spec.eval_coeval_pres.ce_gen V En2)
                       (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (out1 out2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1
                        En2 Att2 Sk Obj),
    eii_injective p ->
    eii_injective sn ->
    eii_dec_transported (eii_cterm_ren p sn) (eii_col_ren p sn) d1 d2 ->
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d1 fuel order reduction require fast XJ XQ JS JT JA Q
    = Spec.eval_coeval.cv_ok out1 ->
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d2 fuel order reduction require fast XJ XQ JS
      (eii_tables_ren p sn JT) (eii_talg_ren p sn JA) Q
    = Spec.eval_coeval.cv_ok out2 ->
    Spec.eval_coeval.cv_out_pres out2
      = eii_pres_ren p sn (Spec.eval_coeval.cv_out_pres out1)
    /\ exists f,
         Spec.eval_id_law.eil_iso Fk1_eq_dec Att1_eq_dec (Spec.rel_query.q_src Q)
           (Spec.eval_id_law.eil_coeval_view En1_eq_dec Fk1_eq_dec
              (Spec.eval_coeval.cv_out_tables out1))
           (Spec.eval_id_law.eil_coeval_view En1_eq_dec Fk1_eq_dec
              (Spec.eval_coeval.cv_out_tables out2))
           (fun w1 w2 => w2 = eii_cterm_ren p sn w1)
           f.
