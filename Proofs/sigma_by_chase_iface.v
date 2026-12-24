(* Interface for the proof of Spec.sigma_by_chase.sigma_by_chase_iso.
   Statements only: every step below is a closed Prop, no proofs here.
   Proofs/sigma_by_chase_assembly.v proves
     sbc_assembly: (all fourteen steps) -> sigma_by_chase_iso.

   Route. Both sides are compared with one presentation over T, the
   Sigma presentation P:= sgt_out_pres out (= sigma_pres M I). A view
   v "presents P" through
     gr: Gen -> option nat      the row of each generator of P in v
     sn: Sk -> option N         the null of v of each labelled null of P
   when
     sbc_vrows   rows of v = entity terms of P read in v (sbc_ev), one
                 row exactly for each provable-equality class;
     sbc_vnulls  sn is one-to-one and maps P's nulls, with types, onto
                 v's nulls;
     sbc_vvals   a value term of P (sbc_tr) is provably equal to
                 another, with T's accepted literals, exactly when their
                 readings are equal in v's type algebra (sbc_talg_eq).
   Two views presenting the same P are sbc_iso (three generic steps,
   sbc_step_iso_xxx). Sigma's view presents P with canonical witnesses
   (sat_gen, Some): sbc_step_sig_xxx. The chase's view presents P with the
   witnesses read through the chase's transform t (link row of t's
   image of g; t's image of s): sbc_step_in_xxx (input satisfied, J = I0,
   t = identity) and sbc_step_done_xxx (cho_done r J t).
   gr and sn are fixed functions, not existentials, so that the rows,
   nulls and values steps of one side can be proved separately: a
   values clause for an arbitrary gr would be false (a permutation of
   generators that keeps the rows clause breaks the values clause). *)

From Stdlib Require Import List Permutation Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.rel_colimit Spec.map_respects_lits Spec.base_typeside
  Spec.base_instance_check Spec.base_mapping_check Spec.base_schema_check
  Spec.sigma_pointwise.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Shared definitions (not steps).                                     *)
(* ------------------------------------------------------------------ *)

(* An entity term of a presentation read in a view: a generator's row
   by gr, a foreign key by the view's table; None for anything else. *)
Fixpoint sbc_ev {V Ty Sym En Fk Att Gen Sk Obj N A : Type}
    (v : sbc_view V Ty Sym En Fk Att Obj N A) (gr : Gen -> option nat)
    (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t} : option nat :=
  match t with
  | t_gen g => gr g
  | t_fk k a =>
      match sbc_ev v gr a with
      | Some y => sv_fk v k y
      | None => None
      end
  | _ => None
  end.

(* A value term of a presentation read in a view's type algebra: an
   attribute a of an entity term at row y is the cell inr (y, sv_att a),
   a labelled null s is inl of its null under sn. *)
Fixpoint sbc_tr {V Ty Sym En Fk Att Gen Sk Obj N A : Type}
    (v : sbc_view V Ty Sym En Fk Att Obj N A) (gr : Gen -> option nat)
    (sn : Sk -> option N)
    (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t}
    : option (talg_term V Ty Sym N A Obj) :=
  match t with
  | t_var y => Some (t_var y)
  | t_sym f args =>
      option_map (t_sym f)
        ((fix go (l : list (term V Ty Sym Fk Att Gen Sk Obj))
             : option (list (talg_term V Ty Sym N A Obj)) :=
            match l with
            | [] => Some []
            | a :: l' =>
                match sbc_tr v gr sn a, go l' with
                | Some a', Some r => Some (a' :: r)
                | _, _ => None
                end
            end) args)
  | t_att a e =>
      match sbc_ev v gr e with
      | Some y => Some (t_sk (@inr N (nat * A) (y, sv_att v a)))
      | None => None
      end
  | t_fk _ _ => None
  | t_gen _ => None
  | t_sk s =>
      match sn s with
      | Some m => Some (t_sk (@inl N (nat * A) m))
      | None => None
      end
  | t_obj o ty => Some (t_obj o ty)
  end.

(* Rows: there is a representative rep y of every row y of v; rows are
   not repeated; every entity term of P lands in a row of its entity;
   two entity terms of one entity land in one row exactly when they are
   provably equal in P. *)
Definition sbc_vrows {V Ty Sym En Fk Att Gen Sk Obj N A : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (v : sbc_view V Ty Sym En Fk Att Obj N A) (gr : Gen -> option nat)
    : Prop :=
  exists rep : nat -> option (term V Ty Sym Fk Att Gen Sk Obj),
    (forall e, NoDup (sv_rows v e)) /\
    (forall e t,
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          En_eq_dec P e t ->
        exists y, sbc_ev v gr t = Some y /\ In y (sv_rows v e)) /\
    (forall e y, In y (sv_rows v e) ->
        exists t, rep y = Some t /\
          Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
            En_eq_dec P e t /\
          sbc_ev v gr t = Some y) /\
    (forall e t u,
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          En_eq_dec P e t ->
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          En_eq_dec P e u ->
        (sbc_ev v gr t = sbc_ev v gr u <->
         Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           En_eq_dec P t u)).

(* Nulls: sn is one-to-one on P's labelled nulls and maps them, with
   their types, onto v's nulls (as lists, up to order). P's nulls are
   read once each, at their first entry (first_keys, as talg_gens does:
   inst_check allows a repeated entry (s, ty)). *)
Definition sbc_vnulls {V Ty Sym En Fk Att Gen Sk Obj N A : Type}
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (v : sbc_view V Ty Sym En Fk Att Obj N A) (sn : Sk -> option N)
    : Prop :=
  (forall s s', In s (map fst (inst_sks P)) -> In s' (map fst (inst_sks P)) ->
                sn s = sn s' -> s = s') /\
  Permutation (map (fun p => (sn (fst p), snd p))
                   (Spec.base_saturate.first_keys Sk_eq_dec (inst_sks P)))
              (map (fun p => (Some (fst p), snd p)) (sv_nulls v)).

(* Values: two terms of P that read in v are provably equal in P's
   collage theory with T's accepted literals (the wide reading,
   Spec.sigma_pointwise.lit_provable) exactly when their readings are
   equal in v's type algebra (sbc_talg_eq over T = inst_sch P). *)
Definition sbc_vvals {V Ty Sym En Fk Att Gen Sk Obj Cls N A : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
    (A_eq_dec   : forall x y : A,   {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (v : sbc_view V Ty Sym En Fk Att Obj N A)
    (gr : Gen -> option nat) (sn : Sk -> option N) : Prop :=
  forall (t u : term V Ty Sym Fk Att Gen Sk Obj)
         (t' u' : talg_term V Ty Sym N A Obj),
    sbc_tr v gr sn t = Some t' -> sbc_tr v gr sn u = Some u' ->
    (Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
       (Spec.base_saturate_correct.col_theory (inst_collage P))
       (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch P)) [] t u
     <->
     sbc_talg_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec
       N_eq_dec A_eq_dec (inst_sch P) (sv_talg v) t' u').

(* The first entry of a key in an association list. *)
Fixpoint sbc_lookup {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) : option X :=
  match l with
  | [] => None
  | p :: l' => if K_eq_dec k (fst p) then Some (snd p) else sbc_lookup K_eq_dec k l'
  end.

(* The chase's row of a generator g of P (= a generator of I, of entity
   e in S): the row of link_e applied to t's image of g. *)
Definition sbc_ch_gr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (Fk_eq_dec : forall x y : sbc_fk En1 Fk1 Fk2, {x = y} + {x <> y})
    (G_eq_dec : forall x y : G, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj)
    (g : Gen) : option nat :=
  match sbc_lookup Gen_eq_dec g (inst_gens I), tf_gen_img Gen_eq_dec t g with
  | Some e, Some u =>
      Spec.base_saturate_correct.sat_nf Fk_eq_dec G_eq_dec (chi_tables J)
        (t_fk (sbcf_link e) u)
  | _, _ => None
  end.

(* The chase's null of a labelled null s of P (= of I): t's image of s,
   when that is a labelled null. *)
Definition sbc_ch_sn {V Ty En Sym Fk Att Gen Sk G S Obj : Type}
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (t : transform V Ty En Sym Fk Att Gen Sk G S Obj) (s : Sk) : option S :=
  match tf_sk_img Sk_eq_dec t s with
  | Some (t_sk s') => Some s'
  | _ => None
  end.

(* Sigma's row of a generator: its row in Sigma's tables. *)
Definition sbc_sig_gr {V Ty Sym En2 Fk2 Att2 Gen Sk Obj : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) (g : Gen)
    : option nat :=
  sat_gen Fk2_eq_dec Gen_eq_dec (sgt_out_tables out) g.

(* The chase run up to its answer, input satisfied. *)
Definition sbc_in_run {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (x : V) (o : diverge_opts)
    (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
    (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              (ch_g Gen V) (ch_s Sk V) Obj)
    (fuel rfuel n : nat)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk Gen Sk Obj) : Prop :=
  let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
  let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
  let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
  exists C eds0 I0,
    sbc_schema En1_eq_dec M = inl C /\
    sbc_eds (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
      V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0 /\
    sbc_input V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o d_in fuel
      (sbc_declare (sbc_place C I)
         (sbc_rule_lits (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0)))
      = inl I0 /\
    ch_chase V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec None rfuel o d_co d_po
      fuel (Build_constraints C
              (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0)) n I0
      = cho_input_satisfied J t.

(* The chase run up to its answer, done after round r. *)
Definition sbc_done_run {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (x : V) (o : diverge_opts)
    (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
    (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              (ch_g Gen V) (ch_s Sk V) Obj)
    (fuel rfuel n : nat)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (r : nat)
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           (ch_g Gen V) (ch_s Sk V) Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk (ch_g Gen V) (ch_s Sk V) Obj) : Prop :=
  let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
  let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
  let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
  exists C eds0 I0,
    sbc_schema En1_eq_dec M = inl C /\
    sbc_eds (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
      V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0 /\
    sbc_input V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o d_in fuel
      (sbc_declare (sbc_place C I)
         (sbc_rule_lits (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0)))
      = inl I0 /\
    ch_chase V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec None rfuel o d_co d_po
      fuel (Build_constraints C
              (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0)) n I0
      = cho_done r J t.

(* The theorem's twelve hypotheses, as one Prop. *)
Definition sbc_hyps {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (x : V) (o_s : diverge_opts)
    (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
    (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              (ch_g Gen V) (ch_s Sk V) Obj)
    (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
             (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuel_s : nat)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) : Prop :=
  let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
  let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
  let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
  sbc_decider_right V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d_in /\
  sbc_decider_right V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec (Spec.rel_colimit.colim_pair_eq_dec Nat.eq_dec V_eq_dec)
    (Spec.rel_colimit.colim_pair_eq_dec Nat.eq_dec V_eq_dec) Obj_eq_dec d_co /\
  sbc_decider_right V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec (Spec.rel_chase.ch_g_eq_dec Gen_eq_dec V_eq_dec)
    (Spec.rel_chase.ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec d_po /\
  sbc_decider_right V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d_s /\
  Spec.map_respects_lits.map_respects_lits java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M /\
  inst_sch I = map_src M /\
  sch_ts (map_src M) = sch_ts (map_dst M) /\
  Spec.base_schema_check.sch_check java_tys obj_test
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    (map_src M) = Spec.base_schema_check.sch_ok /\
  Spec.base_schema_check.sch_check java_tys obj_test
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    (map_dst M) = Spec.base_schema_check.sch_ok /\
  Spec.base_instance_check.inst_check java_tys obj_test
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Gen_eq_dec Sk_eq_dec I = Spec.base_instance_check.inst_ok /\
  Spec.base_mapping_check.map_check java_tys obj_test x
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M
    = Spec.base_mapping_check.map_ok /\
  sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec o_s d_s fuel_s M I = sgt_ok out.

(* ------------------------------------------------------------------ *)
(* Steps.                                                              *)
(* ------------------------------------------------------------------ *)

(* sbc_step_unfold
   An sbc_ok_input v / sbc_ok_done r v answer comes from a run of the
   recipe ending in cho_input_satisfied J t / cho_done r J t, and v is
   the chase view of J.
   Uses: unfolding sbc_chase,
   case analysis on its four matches. *)
Definition sbc_step_unfold : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (x : V) (o : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (ch_g Gen V) (ch_s Sk V) Obj)
         (fuel rfuel n : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj),
    (forall v,
       sbc_chase V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
         Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I = sbc_ok_input v ->
       exists J t,
         sbc_in_run V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
           Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I J t /\
         v = sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J) /\
    (forall r v,
       sbc_chase V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
         Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I = sbc_ok_done r v ->
       exists J t,
         sbc_done_run V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
           Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I r J t /\
         v = sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J).

(* sbc_step_iso_rows (generic)
   Two views whose rows present one P (for gr1, gr2) have a row
   renaming f: one-to-one and onto per entity of P's schema, commuting
   with its foreign keys, and sending the reading of every entity term
   in v1 to its reading in v2.
   f e y:= the v2-reading of rep1 y. The foreign-key clause needs t_fk k u to be an entity term of the
   target of k when u is one of its source (sort_of on the collage's
   foreign keys). Uses NoDup_Permutation (Stdlib). *)
Definition sbc_step_iso_rows : Prop :=
  forall (V Ty Sym En Fk Att Gen Sk Obj N1 N2 A1 A2 : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (v1 : sbc_view V Ty Sym En Fk Att Obj N1 A1)
         (v2 : sbc_view V Ty Sym En Fk Att Obj N2 A2)
         (gr1 gr2 : Gen -> option nat),
    sbc_vrows V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec P v1 gr1 ->
    sbc_vrows V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec P v2 gr2 ->
    exists f : En -> nat -> nat,
      (forall e, In e (sch_ens (inst_sch P)) ->
         (forall a b, In a (sv_rows v1 e) -> In b (sv_rows v1 e) ->
                      f e a = f e b -> a = b)
         /\ Permutation (map (f e) (sv_rows v1 e)) (sv_rows v2 e)) /\
      (forall k s t,
         Spec.base_saturate.key_lookup Fk_eq_dec k (sch_fks (inst_sch P))
           = Some (s, t) ->
         In s (sch_ens (inst_sch P)) ->
         forall a, In a (sv_rows v1 s) ->
           option_map (f t) (sv_fk v1 k a) = sv_fk v2 k (f s a)) /\
      (forall e u,
         Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           En_eq_dec P e u ->
         option_map (f e) (sbc_ev v1 gr1 u) = sbc_ev v2 gr2 u).

(* sbc_step_iso_nulls (generic)
   Two views whose nulls present one P's labelled nulls (sn1, sn2) have
   a null correspondence g: one-to-one on v1's nulls, mapping them with
   types onto v2's, with g (sn1 s) = sn2 s.
   g n:= sn2 of the first null s of P with sn1 s = Some n. *)
Definition sbc_step_iso_nulls : Prop :=
  forall (V Ty Sym En Fk Att Gen Sk Obj N1 N2 A1 A2 : Type)
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (N1_eq_dec : forall x y : N1, {x = y} + {x <> y})
         (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (v1 : sbc_view V Ty Sym En Fk Att Obj N1 A1)
         (v2 : sbc_view V Ty Sym En Fk Att Obj N2 A2)
         (sn1 : Sk -> option N1) (sn2 : Sk -> option N2),
    sbc_vnulls Sk_eq_dec P v1 sn1 -> sbc_vnulls Sk_eq_dec P v2 sn2 ->
    exists g : N1 -> option N2,
      (forall a b, In a (map fst (sv_nulls v1)) ->
                   In b (map fst (sv_nulls v1)) -> g a = g b -> a = b) /\
      Permutation (map (fun p => (g (fst p), snd p)) (sv_nulls v1))
                  (map (fun p => (Some (fst p), snd p)) (sv_nulls v2)) /\
      (forall s m, In s (map fst (inst_sks P)) -> sn1 s = Some m ->
                   g m = sn2 s).

(* sbc_step_iso_vals (generic)
   With f and g as the two steps above give them, the fifth clause of
   sbc_iso holds over T = inst_sch P: a value term u over T with its
   generators in v1 is the reading in v1 of a term of P (cells x.a by
   t_att a (rep1 x), nulls sn1 s by t_sk s), its renaming is the reading
   of that term in v2, and both sides' sbc_talg_eq agree with
   lit_provable in P.
   The work is bookkeeping of sbc_sk_omap /
   sbc_sk_map against sbc_tr on t_sym argument lists. *)
Definition sbc_step_iso_vals : Prop :=
  forall (V Ty Sym En Fk Att Gen Sk Obj Cls N1 N2 A1 A2 : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (N1_eq_dec  : forall x y : N1,  {x = y} + {x <> y})
         (A1_eq_dec  : forall x y : A1,  {x = y} + {x <> y})
         (N2_eq_dec  : forall x y : N2,  {x = y} + {x <> y})
         (A2_eq_dec  : forall x y : A2,  {x = y} + {x <> y})
         (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (v1 : sbc_view V Ty Sym En Fk Att Obj N1 A1)
         (v2 : sbc_view V Ty Sym En Fk Att Obj N2 A2)
         (gr1 gr2 : Gen -> option nat)
         (sn1 : Sk -> option N1) (sn2 : Sk -> option N2)
         (f : En -> nat -> nat) (g : N1 -> option N2),
    sbc_vrows V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec P v1 gr1 ->
    sbc_vnulls Sk_eq_dec P v1 sn1 -> sbc_vnulls Sk_eq_dec P v2 sn2 ->
    sbc_vvals java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec N1_eq_dec A1_eq_dec
      P v1 gr1 sn1 ->
    sbc_vvals java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec N2_eq_dec A2_eq_dec
      P v2 gr2 sn2 ->
    (forall e u,
       Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         En_eq_dec P e u ->
       option_map (f e) (sbc_ev v1 gr1 u) = sbc_ev v2 gr2 u) ->
    (forall s m, In s (map fst (inst_sks P)) -> sn1 s = Some m -> g m = sn2 s) ->
    forall u w : talg_term V Ty Sym N1 Att Obj,
      (forall z, In z (sbc_term_sks u ++ sbc_term_sks w) ->
                 sbc_cell_of Att_eq_dec (inst_sch P) v1 z) ->
      exists u2 w2 : talg_term V Ty Sym N2 Att Obj,
        sbc_sk_omap (sbc_cell_ren Att_eq_dec (inst_sch P) f g) u = Some u2
        /\ sbc_sk_omap (sbc_cell_ren Att_eq_dec (inst_sch P) f g) w = Some w2
        /\ (sbc_talg_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              Obj_eq_dec N1_eq_dec A1_eq_dec (inst_sch P) (sv_talg v1)
              (sbc_sk_map (sbc_cell_in v1) u) (sbc_sk_map (sbc_cell_in v1) w)
            <->
            sbc_talg_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              Obj_eq_dec N2_eq_dec A2_eq_dec (inst_sch P) (sv_talg v2)
              (sbc_sk_map (sbc_cell_in v2) u2) (sbc_sk_map (sbc_cell_in v2) w2)).

(* The per-side steps all take the theorem's binder list (minus o, fuel,
   rfuel, n for the Sigma side) and sbc_hyps. *)

(* sbc_step_sig_pres
   Sigma's presentation is sigma_pres M I, over T.
   Uses: unfolding
   sigma_tables (its sp_ok branch), sigma_pres_ok_iff (proved) or
   unfolding sigma_pres. *)
Definition sbc_step_sig_pres : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o_s : diverge_opts)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o_s d_s fuel_s M I = sgt_ok out ->
    sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
      = sp_ok (sgt_out_pres out) /\
    inst_sch (sgt_out_pres out) = map_dst M.

(* The common binder list of the side steps, written out each time. *)

(* sbc_step_sig_rows
   Sigma's rows present P with gr = sat_gen of Sigma's tables.
   The main work: the bridge from guarded saturation to
   saturate_inst; sat_en / sat_fk vs sat_rows.
   Uses: sigma_sat_presents (proved), saturate_correct (proved), its
   sat_presents clauses, sat_en_conservative, eval_coeval_sat_presents
   pattern for the guarded run. *)
Definition sbc_step_sig_rows : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (x : V) (o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    sbc_vrows V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out)
      (sbc_sigma_view En2_eq_dec Fk2_eq_dec out)
      (sbc_sig_gr Fk2_eq_dec Gen_eq_dec out).

(* sbc_step_sig_nulls
   Sigma's type algebra's nulls are P's labelled nulls (sn = Some).
   Needs talg_of to list each
   declared null once, in inst_sks order (talg_gens_exact, proved, gives
   one direction; the other from talg_of's construction). *)
Definition sbc_step_sig_nulls : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (x : V) (o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    sbc_vnulls Sk_eq_dec (sgt_out_pres out) (sbc_sigma_view En2_eq_dec Fk2_eq_dec out)
      (@Some Sk).

(* sbc_step_sig_vals
   Sigma's type algebra presents P's values (wide literals).
   Split further in the later interface files. The general lemma it
   needs: talg_of of a saturated instance presents the instance's type
   side (soundness: base_inst_model_sound; completeness: the repr-only
   sigma_talg_presents_repr is the template). *)
Definition sbc_step_sig_vals : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (x : V) (o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    sbc_vvals java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec Sk_eq_dec
      Att2_eq_dec (sgt_out_pres out) (sbc_sigma_view En2_eq_dec Fk2_eq_dec out)
      (sbc_sig_gr Fk2_eq_dec Gen_eq_dec out) (@Some Sk).

(* Chase side. Each step: the theorem's full binder list, sbc_hyps,
   then a run (sbc_in_run / sbc_done_run) and its answer J t. *)

(* sbc_step_in_rows
   Input satisfied (J = I0, t = identity): the T-rows of the placed
   instance present P, with gr g = row of link_e(g).
   Split further in the later interface files: (a) no
   triggers => every rule holds at every S-row of J [ED reading of
   rel_chase's trigger search]; (b) rules hold => J's
   theory restricted to T is P's theory via link/translation
   [map_respects_lits, map_trans_respects, sigma_pw_trans_prov];
   (c) sat_presents of J's tables [saturate_correct + guard bridge]. *)
Definition sbc_step_in_rows : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    forall J t,
      sbc_in_run V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
        Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I J t ->
      sbc_vrows V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out)
        (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J)
        (sbc_ch_gr Fk_eq_dec Gen_eq_dec Gen_eq_dec I J t).

(* sbc_step_in_nulls
   Input satisfied: the placed instance's nulls are I's (sn = t's
   image, t the identity, so sn = Some).
   Needs the same talg_of null-list fact as
   sbc_step_sig_nulls; sbc_place and sbc_declare keep inst_sks.
   Uses ch_chase_input_satisfied_iff (proved). *)
Definition sbc_step_in_nulls : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    forall J t,
      sbc_in_run V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
        Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I J t ->
      sbc_vnulls Sk_eq_dec (sgt_out_pres out)
        (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J)
        (sbc_ch_sn Sk_eq_dec t).

(* sbc_step_in_vals
   Input satisfied: the placed instance's type algebra presents P's
   values. Split further in the later interface files (the generic
   talg-presents lemma of sbc_step_sig_vals, plus the att rules
   inl a(x) = M(a)[link x] holding, plus entity conservativity
   ent_conserv_lits, proved). *)
Definition sbc_step_in_vals : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    forall J t,
      sbc_in_run V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
        Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I J t ->
      sbc_vvals java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec Sk_eq_dec
        Att_eq_dec (sgt_out_pres out)
        (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J)
        (sbc_ch_gr Fk_eq_dec Gen_eq_dec Gen_eq_dec I J t)
        (sbc_ch_sn Sk_eq_dec t).

(* sbc_step_done_rows
   Done after r rounds: J's T-rows present P, with gr g = row of
   link_e(t g). Split further in the later interface files (as
   sbc_step_in_rows, plus: ch_chase_done_satisfied (proved) for "no
   triggers on J"; t's provable-equality preservation across rounds
   (ch_round_inclusion, proved); every generator of J that a round made
   is provably equal to a term over t's image (blocks have only the
   one entity variable and no exists, so chg_new / chk_new never occur
   in J: needs a lemma on ch_round for exists-free rules)). *)
Definition sbc_step_done_rows : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    forall r J t,
      sbc_done_run V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
        Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I r J t ->
      sbc_vrows V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out)
        (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J)
        (sbc_ch_gr Fk_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec) Gen_eq_dec
           I J t).

(* sbc_step_done_nulls
   Done: J's nulls are t's images of I's nulls, one-to-one.
   Needs: round transforms send s to (chn_C, inj s); no chk_new for
   exists-free rules; the talg_of null list. *)
Definition sbc_step_done_nulls : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    forall r J t,
      sbc_done_run V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
        Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I r J t ->
      sbc_vnulls Sk_eq_dec (sgt_out_pres out)
        (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J)
        (sbc_ch_sn Sk_eq_dec t).

(* sbc_step_done_vals
   Done: J's type algebra presents P's values. Split further in the
   later interface files (generic talg-presents lemma, the colimit's
   provable equalities, rules hold in J). *)
Definition sbc_step_done_vals : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    forall r J t,
      sbc_done_run V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
        Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I r J t ->
      sbc_vvals java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        (ch_s_eq_dec Sk_eq_dec V_eq_dec) Att_eq_dec (sgt_out_pres out)
        (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J)
        (sbc_ch_gr Fk_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec) Gen_eq_dec
           I J t)
        (sbc_ch_sn Sk_eq_dec t).
