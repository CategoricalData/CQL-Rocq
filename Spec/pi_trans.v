(* Piece pi-trans: Pi on transforms.
   Given a mapping M from a schema S to a schema T and a transform
   h: I1 -> I2 of S-instances (base_transform.v), compute the transform
   Pi_M(h): Pi_M(I1) -> Pi_M(I2) of T-instances.
   Pi_M(I1) and Pi_M(I2) are computed as pi_inst.v computes them: a row
   of Pi_M(I) at an entity t of T is a transform alpha: Delta_M(y(t)) -> I.
   Pi_M(h) sends such a row alpha of Pi_M(I1) to the row of Pi_M(I2) at
   the same t that equals the post-composition alpha; h (Lean
   piE_map_I: under piE, (Pi F).map phi sends g to  piE g >> phi).
   alpha; h is read as follows:
     - a generator r of Delta_M(y(t)) goes, under alpha, to a term u of
       I1 (the representative of a row of I1); under alpha; h it goes
       to h applied to u (base_transform.v tf_apply, CQL Transform.trans),
       whose row in I2's tables is found as CQL's Transform.repr finds
       it, by Algebra.nf (base_talg.v talg_nf);
     - a labelled null g of Delta_M(y(t)) goes, under alpha, to a term v
       of I1; under alpha; h it goes to h applied to v.
   The image of alpha is the first row beta of Pi_M(I2) at t whose
   generator rows are those rows, and whose image of every free labelled
   null g (pi_inst.v pi_free) is equal, by I2's decider (the one
   pi_inst.v uses for I2), to h applied to alpha's image of g. A row of
   Pi_M(I2) is fixed by its generator rows and free-null values; its
   other labelled-null images are read off the equations (pi_inst.v
   pp_plan), and pi_inst.v's own row lookup (pi_index) compares rows the
   same way. When no row of Pi_M(I2) at t matches alpha; h, the answer
   is an error, never a made-up row.
   The data values of Pi_M(I) are terms of I (pi_inst.v po_atts); Pi_M(h)
   sends a data value v of Pi_M(I1) to h applied to v.
   Every lookup that can fail gives an error value. The step limit and
   the size bound are pi_inst.v's, passed on unchanged; everything else
   goes down finite lists.
   Not here: refusing h when M's source is not h's schema (CQL:
   TransExpPi.type); checking that h is a transform (base-transform-shape,
   base-transform-check); Pi on instances (pi-inst); the functor laws
   (pi-functor); that the type algebra is kept (pi-types); the adjunction
   (pi-universal); CQL's co-query route (pi-coquery).
   Sources: paper Prop. Pidef, formula
   formulaPi, Lemma lambdaofcompanionconjoint; Lean piE_map_I,
   pi_formula; CQL TransExpPi, TransExpEval, EvalTransform,
   Transform.trans / repr / reprT, Algebra.nf.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_term_type Spec.delta_inst
  Spec.pi_inst.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Why there is no answer.                                             *)
(* ------------------------------------------------------------------ *)

(* Type arguments: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S
   (M's source, the schema of I1 and I2); En2, Fk2, Att2 those of T;
   Gen1, Sk1 the generators and labelled nulls of I1 (h's source);
   Gen2, Sk2 those of I2 (h's target); Cls the external classes.

   pts_src w          computing Pi_M(I1) stopped (pi_inst.v's reason)
   pts_sat_dst w      saturating I2 stopped (out of steps included)
   pts_dst w          computing Pi_M(I2) from I2's tables stopped
                      (pi_inst.v's reason)
   pts_no_part t      Pi_M(I2) has no part for the entity t
   pts_no_gen_img t j r     row j of Pi_M(I1) at t has no image for the
                      generator r of Delta_M(y(t))
   pts_no_null_img t j g    row j of Pi_M(I1) at t has no image for the
                      free labelled null g of Delta_M(y(t))
   pts_missing t j m  a generator or labelled null of I1 used by row j
                      of Pi_M(I1) at t has no image under h (CQL:
                      gens().apply / sks().apply give null)
   pts_no_row t j r   h applied to row j's image of the generator r has
                      no row in I2's tables (CQL: Algebra.nf throws)
   pts_undecided t j g why  I2's decider did not decide whether a row
                      of Pi_M(I2) at t and alpha; h agree on the
                      labelled null g (alpha row j)
   pts_no_match t j   no row of Pi_M(I2) at t is equal to alpha; h,
                      alpha row j of Pi_M(I1) at t *)
Inductive pi_trans_stop
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
    : Type :=
| pts_src (w : Spec.pi_inst.pi_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen1 Sk1 Obj Cls)
| pts_sat_dst (w : Spec.base_saturate.sat_stop V Ty En1 Sym Fk1 Att1
                     Gen2 Sk2 Obj)
| pts_dst (w : Spec.pi_inst.pi_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen2 Sk2 Obj Cls)
| pts_no_part (t : En2)
| pts_no_gen_img (t : En2) (j : nat) (r : Spec.delta_inst.delta_row En1)
| pts_no_null_img (t : En2) (j : nat)
    (g : Spec.base_talg.talg_gen Empty_set Att2)
| pts_missing (t : En2) (j : nat) (m : Spec.base_transform.tf_missing Gen1 Sk1)
| pts_no_row (t : En2) (j : nat) (r : Spec.delta_inst.delta_row En1)
| pts_undecided (t : En2) (j : nat)
    (g : Spec.base_talg.talg_gen Empty_set Att2)
    (why : Spec.base_decide.decide_reason)
| pts_no_match (t : En2) (j : nat).

(* An answer, or why there is none. *)
Inductive pi_trans_run
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls A : Type)
    : Type :=
| ptr_ok (a : A)
| ptr_stop (why : pi_trans_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen1 Sk1 Gen2 Sk2 Obj Cls).

Arguments pts_src {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} w.
Arguments pts_sat_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} w.
Arguments pts_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} w.
Arguments pts_no_part {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} t.
Arguments pts_no_gen_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} t j r.
Arguments pts_no_null_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} t j g.
Arguments pts_missing {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} t j m.
Arguments pts_no_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} t j r.
Arguments pts_undecided {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} t j g why.
Arguments pts_no_match {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} t j.
Arguments ptr_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls A} a.
Arguments ptr_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls A} why.

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* pto_src   Pi_M(I1), as pi_inst.v computes it
   pto_dst   Pi_M(I2), as pi_inst.v computes it
   pto_map   row (t, j) of Pi_M(I1) |-> the row (t, j') of Pi_M(I2) it
             goes to; part by part (T's order), row by row
   pto_vals  row (t, j) of Pi_M(I1) |-> (attribute |-> h applied to its
             value), in the order of pto_src's po_atts: what Pi_M(h)
             does to the data values of Pi_M(I1), as terms of I2 *)
Record pi_trans_out
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type) : Type :=
  mk_pi_trans_out {
  pto_src : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj;
  pto_dst : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj;
  pto_map : list ((En2 * nat) * (En2 * nat));
  pto_vals : list ((En2 * nat)
                   * list (Att2 * Spec.base_term.term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj))
}.

Arguments mk_pi_trans_out {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _ _ _ _.
Arguments pto_src {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments pto_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments pto_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments pto_vals {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _.

Section PiTrans.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.

  (* Passed on to pi_inst.v unchanged, for both sides. *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable cls_enum : Cls -> option (list Obj).

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation run A :=
    (pi_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls A).
  Local Abbreviation TFh :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation tm2 := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Empty_set Att2).
  Local Abbreviation elem1 :=
    (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen1 Sk1 Obj).
  Local Abbreviation elem2 :=
    (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen2 Sk2 Obj).
  Local Abbreviation part2 :=
    (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj).
  Local Abbreviation out1 :=
    (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj).
  Local Abbreviation out2 :=
    (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj).
  Local Abbreviation tab2 :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation dp2 :=
    (Spec.base_decide.built V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation decI1 :=
    (Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj
       (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)).
  Local Abbreviation decI2 :=
    (Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj
       (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)).
  Local Abbreviation decY :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
       (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).

  (* Go on with the value, or pass the reason on unchanged. *)
  Definition pt_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | ptr_ok a => f a
    | ptr_stop w => ptr_stop w
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint pt_map {A B : Type} (f : A -> run B) (l : list A) : run (list B) :=
    match l with
    | [] => ptr_ok []
    | a :: l' =>
        match f a with
        | ptr_stop w => ptr_stop w
        | ptr_ok b =>
            match pt_map f l' with
            | ptr_stop w => ptr_stop w
            | ptr_ok bs => ptr_ok (b :: bs)
            end
        end
    end.

  (* h applied to a term of I1 (used by row j of the part at t, for the
     error).  CQL: Transform.trans. *)
  Definition pi_trans_value (h : TFh) (t : En2) (j : nat)
      (v : Spec.base_term.term V Ty Sym Fk1 Att1 Gen1 Sk1 Obj) : run tm2 :=
    match Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h v with
    | inl w => ptr_ok w
    | inr m => ptr_stop (pts_missing t j m)
    end.

  (* The generators of alpha; h, as rows of I2: for each generator r of
     Delta_M(y(t)), in the order of alpha's assignment, the row in I2's
     tables of h applied to alpha's image of r.  CQL: Transform.repr =
     dst().algebra().nf(trans0(...)). *)
  Definition pt_gen_rows (IT2 : tab2) (h : TFh) (t : En2) (j : nat)
      (alpha : elem1) : run (list (row * nat)) :=
    pt_map (fun p : row * nat =>
      let r := fst p in
      match Spec.base_transform.tf_gen_img
              (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
              (Spec.pi_inst.pe_tf alpha) r with
      | None => ptr_stop (pts_no_gen_img t j r)
      | Some u =>
          pt_bind (pi_trans_value h t j u) (fun v =>
          match Spec.base_talg.talg_nf Fk1_eq_dec Gen2_eq_dec IT2 v with
          | None => ptr_stop (pts_no_row t j r)
          | Some x => ptr_ok (r, x)
          end)
      end) (Spec.pi_inst.pe_assign alpha).

  (* The free labelled nulls of the part P2, in its plan's order: those
     the plan gives no term for. The same list as pi_inst.v's
     pi_free (pp_plan P2). *)
  Definition pt_free (P2 : part2) : list ygen :=
    map fst (filter (fun p => match snd p with None => true | Some _ => false end)
                    (Spec.pi_inst.pp_plan P2)).

  (* The free labelled nulls of alpha; h: for each free labelled null
     g of Delta_M(y(t)) (pi_inst.v pi_free, in the plan's order; the
     plan of P2, the part of Pi_M(I2) at t), h applied to alpha's image
     of g. The other labelled nulls of a row of Pi_M(I2) are read off
     the equations from its generator rows (pi_inst.v pp_plan), as
     pi_inst.v's own row lookup (pi_index) relies on. *)
  Definition pt_null_imgs (P2 : part2) (h : TFh) (t : En2) (j : nat)
      (alpha : elem1) : run (list (ygen * tm2)) :=
    pt_map (fun g : ygen =>
      match Spec.base_transform.tf_sk_img
              (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
              (Spec.pi_inst.pe_tf alpha) g with
      | None => ptr_stop (pts_no_null_img t j g)
      | Some u => pt_bind (pi_trans_value h t j u) (fun v => ptr_ok (g, v))
      end) (pt_free P2).

  (* Does the assignment b give every generator of a the row a gives it,
     with as many entries as a? *)
  Definition pt_assign_agree (a b : list (row * nat)) : bool :=
    Nat.eqb (length a) (length b)
    && forallb (fun p =>
         match Spec.base_saturate.key_lookup
                 (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (fst p) b with
         | Some i => Nat.eqb i (snd p)
         | None => false
         end) a.

  (* Does row beta give each labelled null g of want an image that I2's
     decider says equals the wanted term? *)
  Fixpoint pt_nulls_agree (dp : dp2) (t : En2) (j : nat) (beta : elem2)
      (want : list (ygen * tm2)) : run bool :=
    match want with
    | [] => ptr_ok true
    | (g, v) :: want' =>
        match Spec.base_transform.tf_sk_img
                (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                (Spec.pi_inst.pe_tf beta) g with
        | None => ptr_ok false
        | Some w =>
            match Spec.base_decide.ask dp [] v w with
            | Spec.base_decide.d_equal => pt_nulls_agree dp t j beta want'
            | Spec.base_decide.d_not_equal => ptr_ok false
            | Spec.base_decide.d_undecided why =>
                ptr_stop (pts_undecided t j g why)
            end
        end
    end.

  (* The position, counting from n, of the first row of es equal to the
     transform with generator rows a and labelled-null images want. *)
  Fixpoint pt_find (dp : dp2) (t : En2) (j : nat) (a : list (row * nat))
      (want : list (ygen * tm2)) (es : list elem2) (n : nat)
      : run (option nat) :=
    match es with
    | [] => ptr_ok None
    | e :: es' =>
        if pt_assign_agree a (Spec.pi_inst.pe_assign e) then
          pt_bind (pt_nulls_agree dp t j e want) (fun ok =>
            if ok then ptr_ok (Some n) else pt_find dp t j a want es' (S n))
        else pt_find dp t j a want es' (S n)
    end.

  (* The image of row j (alpha) of Pi_M(I1) at t: its position in the
     part P2 of Pi_M(I2) at t. *)
  Definition pt_row (dp : dp2) (IT2 : tab2) (h : TFh) (P2 : part2)
      (t : En2) (j : nat) (alpha : elem1) : run nat :=
    pt_bind (pt_gen_rows IT2 h t j alpha) (fun a =>
    pt_bind (pt_null_imgs P2 h t j alpha) (fun want =>
    pt_bind (pt_find dp t j a want (Spec.pi_inst.pp_elems P2) 0) (fun o =>
    match o with
    | None => ptr_stop (pts_no_match t j)
    | Some j' => ptr_ok j'
    end))).

  (* Pi_M(h), once Pi_M(I1), I2's tables and Pi_M(I2) are known. dp is
     I2's decider as pi_inst.v built it for Pi_M(I2). *)
  Definition pi_trans_of_outs (dp : dp2) (IT2 : tab2) (h : TFh)
      (PO1 : out1) (PO2 : out2) : run (pi_trans_out V Ty Sym En1 Fk1 Att1
                                        En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj) :=
    pt_bind
      (pt_map (fun P1 =>
         let t := Spec.pi_inst.pp_en P1 in
         match Spec.base_saturate.key_lookup En2_eq_dec t
                 (map (fun q => (Spec.pi_inst.pp_en q, q))
                      (Spec.pi_inst.po_parts PO2)) with
         | None => ptr_stop (pts_no_part t)
         | Some P2 =>
             pt_map (fun ja =>
               pt_bind (pt_row dp IT2 h P2 t (fst ja) (snd ja)) (fun j' =>
               ptr_ok ((t, fst ja), (t, j'))))
               (Spec.pi_inst.pi_number 0 (Spec.pi_inst.pp_elems P1))
         end) (Spec.pi_inst.po_parts PO1)) (fun ls =>
    pt_bind
      (pt_map (fun ra =>
         pt_bind
           (pt_map (fun av =>
              pt_bind (pi_trans_value h (fst (fst ra)) (snd (fst ra)) (snd av))
                (fun v => ptr_ok (fst av, v))) (snd ra))
           (fun l => ptr_ok (fst ra, l)))
         (Spec.pi_inst.po_atts PO1)) (fun vs =>
    ptr_ok (mk_pi_trans_out PO1 PO2 (List.concat ls) vs))).

  (* Pi_M(h). dI1, dI2: the deciders of I1 and I2 (as pi_inst.v's dI);
     dY: the decider for each y(t); fuel: the one step limit; size: the
     size bound of the search that fixes the nulls (CQL's option
     toCoQuery_max_term_size). The same dY, fuel and size serve both
     sides. Pi_M(I1) is computed first, then I2 is saturated and Pi_M(I2)
     computed from its tables (which is what pi_inst.v does on I2). *)
  Definition pi_trans (dI1 : decI1) (dI2 : decI2) (dY : decY)
      (fuel size : nat) (M : mp) (h : TFh)
      : run (pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj) :=
    let I1 := Spec.base_transform.tf_src h in
    let I2 := Spec.base_transform.tf_dst h in
    match Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
            Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
            Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec dI1 dY fuel size M I1
    with
    | Spec.pi_inst.pi_fail w => ptr_stop (pts_src w)
    | Spec.pi_inst.pi_ok PO1 =>
        match Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen2_eq_dec
                dI2 fuel I2 with
        | Spec.base_saturate.run_stop w => ptr_stop (pts_sat_dst w)
        | Spec.base_saturate.run_ok IT2 =>
            match Spec.pi_inst.pi_of_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen2 Sk2 Obj Cls java_tys obj_test cls_enum V_eq_dec
                    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
                    Obj_eq_dec dI2 dY fuel size M I2 IT2 with
            | Spec.pi_inst.pi_fail w => ptr_stop (pts_dst w)
            | Spec.pi_inst.pi_ok PO2 =>
                pi_trans_of_outs
                  (dI2 fuel (Spec.pi_inst.pi_dec_collage I2
                               (Spec.pi_inst.po_declared PO2)))
                  IT2 h PO1 PO2
            end
        end
    end.

End PiTrans.

Arguments pt_free {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj} P2.

Arguments pi_trans {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
  Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec dI1 dI2 dY fuel size M h.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_trans.v). Statements only.              *)
(* ------------------------------------------------------------------ *)

(* A finished answer has Pi_M(I1) and Pi_M(I2) as pi_inst.v computes
   them, and maps every row of Pi_M(I1), part by part and row by row,
   to a row of Pi_M(I2) at the same entity. *)
Definition pi_trans_rows_mapped : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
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
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI1 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
         (dI2 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (o : pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj),
    pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      dI1 dI2 dY fuel size M h = ptr_ok o ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec dI1 dY fuel size M
      (Spec.base_transform.tf_src h) = Spec.pi_inst.pi_ok (pto_src o)
    /\ Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec dI2 dY fuel size M
      (Spec.base_transform.tf_dst h) = Spec.pi_inst.pi_ok (pto_dst o)
    /\ map fst (pto_map o)
       = flat_map (fun P => map (fun ja => (Spec.pi_inst.pp_en P, fst ja))
                                (Spec.pi_inst.pi_number 0 (Spec.pi_inst.pp_elems P)))
                  (Spec.pi_inst.po_parts (pto_src o))
    /\ (forall (t t' : En2) (j j' : nat),
          In ((t, j), (t', j')) (pto_map o) ->
          t' = t
          /\ exists P, In P (Spec.pi_inst.po_parts (pto_dst o))
                       /\ Spec.pi_inst.pp_en P = t
                       /\ j' < length (Spec.pi_inst.pp_elems P)).

(* Pi_M(h) is post-composition with h (Lean piE_map_I: under piE,
   (Pi F).map phi sends g to piE g >> phi). Whenever pto_map sends row j
   (alpha) of Pi_M(I1)'s part P1 at t to row j' of Pi_M(I2) at t, that
   row (beta, in the part P2 of Pi_M(I2) at t, the first part there
   for t) agrees with alpha; h:
     - on each generator r of alpha: alpha's image u of r, h applied to
       u (v), and the row of v in I2's tables (IT2, from saturating I2)
       is beta's row for r;
     - on each free labelled null g of P2: alpha's image u of g, h
       applied to u (v), and beta's image w of g are such that I2's
       decider (as pi_inst.v built it for Pi_M(I2)) says v = w. *)
Definition pi_trans_map_postcomp : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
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
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI1 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
         (dI2 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (o : pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
         (IT2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (P1 : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj)
         (P2 : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj)
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen1 Sk1 Obj)
         (beta : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen2 Sk2 Obj)
         (j j' : nat),
    pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      dI1 dI2 dY fuel size M h = ptr_ok o ->
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen2_eq_dec
      dI2 fuel (Spec.base_transform.tf_dst h) = Spec.base_saturate.run_ok IT2 ->
    In P1 (Spec.pi_inst.po_parts (pto_src o)) ->
    nth_error (Spec.pi_inst.pp_elems P1) j = Some alpha ->
    Spec.base_saturate.key_lookup En2_eq_dec (Spec.pi_inst.pp_en P1)
      (map (fun q => (Spec.pi_inst.pp_en q, q))
           (Spec.pi_inst.po_parts (pto_dst o))) = Some P2 ->
    nth_error (Spec.pi_inst.pp_elems P2) j' = Some beta ->
    In ((Spec.pi_inst.pp_en P1, j), (Spec.pi_inst.pp_en P1, j')) (pto_map o) ->
    (forall r, In r (map fst (Spec.pi_inst.pe_assign alpha)) ->
       exists u v i,
         Spec.base_transform.tf_gen_img
           (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (Spec.pi_inst.pe_tf alpha) r
           = Some u
         /\ Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h u = inl v
         /\ Spec.base_talg.talg_nf Fk1_eq_dec Gen2_eq_dec IT2 v = Some i
         /\ Spec.base_saturate.key_lookup
              (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) r
              (Spec.pi_inst.pe_assign beta) = Some i)
    /\ length (Spec.pi_inst.pe_assign beta)
       = length (Spec.pi_inst.pe_assign alpha)
    /\ (forall g, In g (pt_free P2) ->
       exists u v w,
         Spec.base_transform.tf_sk_img
           (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) (Spec.pi_inst.pe_tf alpha) g
           = Some u
         /\ Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h u = inl v
         /\ Spec.base_transform.tf_sk_img
              (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) (Spec.pi_inst.pe_tf beta) g
            = Some w
         /\ Spec.base_decide.ask
              (dI2 fuel (Spec.pi_inst.pi_dec_collage (Spec.base_transform.tf_dst h)
                           (Spec.pi_inst.po_declared (pto_dst o))))
              [] v w = Spec.base_decide.d_equal).
