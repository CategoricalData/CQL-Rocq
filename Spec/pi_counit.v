(* Piece pi-counit: the counit of Delta and Pi.
   Given a mapping M from a schema S to a schema T and an instance
   presentation IP of I (meant to be over S), compute the transform
   Delta_M(Pi_M(I)) -> I:
     - I's tables IT (saturation, with I's decider and the step limit)
       and I's type algebra AI (talg_of);
     - Pi_M(I) from IT, as pi_inst.v computes it (pi_of_tables: what
       pi_inst.v does after saturating I), the answer o;
     - the presentation of Pi_M(I) over T, its tables and type algebra
       (pi_pres.v, from IT, AI and o);
     - Delta_M of that (delta_inst.v), whose presentation D is the
       source of the counit;
     - the identity of Pi_M(I), as data (pi_universal.v pu_hom): each
       row (t, j) of o goes to itself; each labelled null g of the
       presentation (a generator of AI) goes to its value in I (CQL
       I.reprT(Term.Sk g): a labelled null inl s of I is s, a value
       inr (x, a) is the term a(repr x) of I);
     - the counit is the transpose of that identity (pi_universal.v
       pu_flat): a row (s, x) of D, x the row (t, j) of Pi_M(I), goes
       to alpha's image of the row (s, xg), alpha = row j of the part
       at t (a transform Delta_M(y(t)) -> I), xg the row of y(t)
       holding y(t)'s generator; a labelled null of D goes to its value
       in I.
   Every step that can fail gives an error value, never a made-up
   answer: a saturation that stops (out of steps included), a type
   algebra, Pi, the presentation of Pi or Delta that stops, a labelled
   null with no value in I, an image pu_flat cannot read.
   Not here: refusing I on the wrong schema (pi-counit-check); that the
   result is a valid transform, naturality, the triangle laws (later
   law rows); how Pi and Delta are computed (pi-inst, delta-inst); how
   Pi_M(I) is presented (pi-pres).
   Sources: paper Prop. Pidef; Lean adjPi
   counit, counit_app_map; CQL TransExpCoEvalEvalCoUnit,
   CoEvalEvalCoUnitTransform.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_term_type
  Spec.base_typeside_check Spec.delta_inst Spec.pi_inst Spec.pi_universal
  Spec.pi_pres.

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

(* pcs_sat_I w      saturating I stopped (w says why; out of steps
                    included)
   pcs_talg_I w     I's type algebra could not be built
   pcs_pi w         pi_inst.v stopped on I's tables
   pcs_pres w       pi_pres.v stopped (the presentation of Pi_M(I))
   pcs_delta w      delta_inst.v stopped on that presentation
   pcs_no_null_value g w
                    the labelled null g of the presentation of Pi_M(I)
                    (a generator of AI) has no value in I (w: why, as
                    delta_inst.v's reprT reports it)
   pcs_flat w       pi_universal.v's pu_flat stopped on the identity *)
Inductive pi_counit_stop
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type) : Type :=
| pcs_sat_I (w : Spec.base_saturate.sat_stop V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
| pcs_talg_I (w : Spec.base_talg.talg_stop V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
| pcs_pi (w : Spec.pi_inst.pi_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj Cls)
| pcs_pres (w : Spec.pi_pres.pi_pres_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  Gen Sk Obj)
| pcs_delta (w : Spec.delta_inst.delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (En2 * nat) (Spec.base_talg.talg_gen Sk Att1) Obj)
| pcs_no_null_value (g : Spec.base_talg.talg_gen Sk Att1)
    (w : Spec.delta_inst.delta_stop V Ty Sym En1 Fk1 Att1 En1 Fk1 Att1
           Gen Sk Obj)
| pcs_flat (w : Spec.pi_universal.pu_stop V Ty Sym En1 En2 Fk2 Att2
                  (En2 * nat) (Spec.base_talg.talg_gen Sk Att1) Obj).

(* An answer, or why there is none. *)
Inductive pi_counit_run
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A : Type) : Type :=
| pcr_ok (a : A)
| pcr_stop (why : pi_counit_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen Sk Obj Cls).

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* pco_tables   I's tables (saturation of I)
   pco_talg     I's type algebra
   pco_pi       Pi_M(I), as pi_inst.v computes it from pco_tables
   pco_pres     the presentation of Pi_M(I) over T, its tables and its
                type algebra (pi_pres.v)
   pco_delta    Delta_M of pco_pres (delta_inst.v); its dlo_pres is the
                source of the counit
   pco_hom      the identity of Pi_M(I), as data (pi_universal.v
                pu_hom): ph_gens sends each row (t, j) of pco_pi, in
                order, to itself; ph_sks sends each labelled null of
                pco_pres's presentation, in AI's order, to its value
                in I
   pco_tf       the counit: the transform from dlo_pres of pco_delta
                to IP (pi_universal.v pu_flat of pco_hom) *)
Record pi_counit_out (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type := mk_pi_counit_out {
  pco_tables : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj;
  pco_talg : Spec.base_talg.talg V Ty Sym Sk Att1 Obj;
  pco_pi : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj;
  pco_pres : Spec.pi_pres.pi_pres_out V Ty Sym En2 Fk2 Att2 Sk Att1 Obj;
  pco_delta : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1
                (Spec.base_talg.talg_gen Sk Att1) Att2 Obj;
  pco_hom : Spec.pi_universal.pu_hom En2 (En2 * nat)
              (Spec.base_talg.talg_gen Sk Att1)
              (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj);
  pco_tf : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1)
             (Spec.base_talg.talg_gen (Spec.base_talg.talg_gen Sk Att1) Att2)
             Gen Sk Obj
}.

(* In this file only: the type arguments of the constructors and
   fields above are left for Coq to fill in. *)
#[local] Arguments pcs_sat_I {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} w.
#[local] Arguments pcs_talg_I {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} w.
#[local] Arguments pcs_pi {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} w.
#[local] Arguments pcs_pres {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} w.
#[local] Arguments pcs_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} w.
#[local] Arguments pcs_no_null_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} g w.
#[local] Arguments pcs_flat {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} w.
#[local] Arguments pcr_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A} a.
#[local] Arguments pcr_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A} why.
#[local] Arguments mk_pi_counit_out {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _ _ _ _ _.
#[local] Arguments pco_tables {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
#[local] Arguments pco_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
#[local] Arguments pco_pi {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
#[local] Arguments pco_pres {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
#[local] Arguments pco_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
#[local] Arguments pco_hom {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
#[local] Arguments pco_tf {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.

Section PiCounit.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.

  (* Passed on to pi_inst.v unchanged. *)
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
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation run A :=
    (pi_counit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  (* A row (t, j) of Pi_M(I): a generator of its presentation. *)
  Local Abbreviation prow := (En2 * nat)%type.
  (* A labelled null of the presentation of Pi_M(I): a generator of AI. *)
  Local Abbreviation nul := (Spec.base_talg.talg_gen Sk Att1).
  Local Abbreviation presI :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tabI :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tmI := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ttmI := (Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation decI :=
    (Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
       (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj)).
  Local Abbreviation decY :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
       (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)).
  Local Abbreviation outPi :=
    (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  Local Abbreviation prow_eq_dec := (Spec.pi_pres.pi_pres_row_eq_dec En2_eq_dec).
  Local Abbreviation nul_eq_dec :=
    (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec).

  (* ---------------------------------------------------------------- *)
  (* Plumbing.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* Go on with the value, or pass the reason on unchanged. *)
  Definition pc_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | pcr_ok a => f a
    | pcr_stop w => pcr_stop w
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint pc_map {A B : Type} (f : A -> run B) (l : list A) : run (list B) :=
    match l with
    | [] => pcr_ok []
    | a :: l' =>
        match f a with
        | pcr_stop w => pcr_stop w
        | pcr_ok b =>
            match pc_map f l' with
            | pcr_stop w => pcr_stop w
            | pcr_ok bs => pcr_ok (b :: bs)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The identity of Pi_M(I), as data.                                 *)
  (* ---------------------------------------------------------------- *)

  (* The value in I of the labelled null g of the presentation of
     Pi_M(I) (g a generator of AI): I's reprT on the term g of AI
     (delta_inst.v delta_reprT, run on I's tables: inl s is the
     labelled null s of I; inr (x, a) is the term a(repr x) of I, a
     stop when x has no representative). CQL: I.reprT(Term.Sk(y.r)). *)
  Definition pc_null_value (IT : tabI) (g : nul) : run (nul * tmI) :=
    match Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En1 Fk1 Att1
            Gen Sk Obj IT (Spec.base_term.t_sk g : ttmI) with
    | Spec.delta_inst.dl_ok u => pcr_ok (g, u)
    | Spec.delta_inst.dl_stop w => pcr_stop (pcs_no_null_value g w)
    end.

  (* The identity of Pi_M(I) in pu_hom form, for o and the labelled
     nulls nuls of its presentation (with their types): each row (t, j)
     of o, in order, to itself; each labelled null, in the order of
     nuls, to its value in I. *)
  Definition pc_identity (IT : tabI) (o : outPi) (nuls : list (nul * Ty))
      : run (Spec.pi_universal.pu_hom En2 prow nul tmI) :=
    pc_bind (pc_map (fun p => pc_null_value IT (fst p)) nuls) (fun ss =>
    pcr_ok (Spec.pi_universal.mk_pu_hom
              (map (fun r => (r, r))
                 (Spec.pi_pres.pi_pres_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen Sk Obj o))
              ss)).

  (* ---------------------------------------------------------------- *)
  (* The counit.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* The counit of Delta and Pi along M at I. dI: I's decider (for
     saturating I, and as pi_inst.v's dI); dY: the decider for each
     y(t), as pi_inst.v takes it; fuel: the step limit (I's saturation,
     and passed to pi_inst.v); size: the size bound of pi_inst.v's
     search for the nulls.
     Order: I's tables, I's type algebra, Pi_M(I) (pi_inst.v's
     pi_of_tables on I's tables: what pi_inst.v does on I), the
     presentation of Pi_M(I) (pi_pres.v), Delta_M of it (delta_inst.v),
     the identity of Pi_M(I) (labelled nulls in AI's order), then its
     transpose (pi_universal.v pu_flat): the images of the generators
     of Delta_M(Pi_M(I)) in its order, then of its labelled nulls in its
     order. The first step that stops is reported. *)
  Definition pi_counit (dI : decI) (dY : decY) (fuel size : nat)
      (M : mp) (IP : presI)
      : run (pi_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) :=
    match Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec
            dI fuel IP with
    | Spec.base_saturate.run_stop w => pcr_stop (pcs_sat_I w)
    | Spec.base_saturate.run_ok IT =>
    match Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
            (Spec.base_instance.inst_sch IP)
            (Spec.base_collage.inst_collage IP) IT with
    | Spec.base_talg.ta_stop w => pcr_stop (pcs_talg_I w)
    | Spec.base_talg.ta_ok AI =>
    match Spec.pi_inst.pi_of_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
            Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
            Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
            dI dY fuel size M IP IT with
    | Spec.pi_inst.pi_fail w => pcr_stop (pcs_pi w)
    | Spec.pi_inst.pi_ok o =>
    match Spec.pi_pres.pi_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
            V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
            En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
            M IT AI o with
    | Spec.pi_pres.ppr_stop _ _ _ _ _ _ _ _ _ _ _ _ _ w => pcr_stop (pcs_pres w)
    | Spec.pi_pres.ppr_ok _ _ _ _ _ _ _ _ _ _ _ _ _ PP =>
    match Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
            prow nul Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
            Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
            prow_eq_dec nul_eq_dec Obj_eq_dec M
            (Spec.pi_pres.ppo_tables _ _ _ _ _ _ _ _ _ PP)
            (Spec.pi_pres.ppo_talg _ _ _ _ _ _ _ _ _ PP) with
    | Spec.delta_inst.dl_stop w => pcr_stop (pcs_delta w)
    | Spec.delta_inst.dl_ok D =>
        pc_bind (pc_identity IT o (Spec.base_talg.talg_sks AI)) (fun h =>
        match Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec prow_eq_dec nul_eq_dec IP o
                (Spec.pi_pres.ppo_tables _ _ _ _ _ _ _ _ _ PP)
                (Spec.delta_inst.dlo_pres D) h with
        | Spec.pi_universal.pu_fail w => pcr_stop (pcs_flat w)
        | Spec.pi_universal.pu_ok f =>
            pcr_ok (mk_pi_counit_out IT AI o PP D h f)
        end)
    end end end end end.

End PiCounit.

(* In this file only: the type arguments of the definitions above are
   left for Coq to fill in. *)
#[local] Arguments pc_null_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} IT g.
#[local] Arguments pc_identity {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} IT o nuls.
#[local] Arguments pi_counit {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls}
  java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec dI dY fuel size M IP.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_counit.v). Statements only.             *)
(* Each quantifies over: the thirteen type names, the external types,  *)
(* their test and their listing, the twelve equality tests, I's        *)
(* decider dI, the decider dY for the y(t), the step limit, the size   *)
(* bound, the mapping M and the presentation IP of I, and assumes the  *)
(* typesides of M's source and target well formed                      *)
(* (base_typeside_check.v ts_wf).                                      *)
(* ------------------------------------------------------------------ *)

(* What a finished run's parts are: I's tables and type algebra,
   Pi_M(I) as pi_inst.v computes it on IP, the presentation of Pi_M(I)
   (pi_pres.v), Delta_M of it (delta_inst.v), the identity of Pi_M(I)
   (each row of Pi_M(I) to itself, one value for each of AI's
   generators, in AI's order), and the counit, the transpose of that
   identity (pu_flat). *)
Definition pi_counit_parts : Prop :=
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
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (c : pi_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    pi_counit java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pcr_ok c ->
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec
         dI fuel IP = Spec.base_saturate.run_ok (pco_tables c)
    /\ Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         (Spec.base_instance.inst_sch IP) (Spec.base_collage.inst_collage IP)
         (pco_tables c)
       = Spec.base_talg.ta_ok (pco_talg c)
    /\ Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
         Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
       = Spec.pi_inst.pi_ok (pco_pi c)
    /\ Spec.pi_pres.pi_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         M (pco_tables c) (pco_talg c) (pco_pi c)
       = Spec.pi_pres.ppr_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj _
           (pco_pres c)
    /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
         (En2 * nat) (Spec.base_talg.talg_gen Sk Att1) Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec
         (Spec.pi_pres.pi_pres_row_eq_dec En2_eq_dec)
         (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec M
         (Spec.pi_pres.ppo_tables _ _ _ _ _ _ _ _ _ (pco_pres c))
         (Spec.pi_pres.ppo_talg _ _ _ _ _ _ _ _ _ (pco_pres c))
       = Spec.delta_inst.dl_ok (pco_delta c)
    /\ Spec.pi_universal.ph_gens (pco_hom c)
       = map (fun r => (r, r))
             (Spec.pi_pres.pi_pres_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj (pco_pi c))
    /\ map fst (Spec.pi_universal.ph_sks (pco_hom c))
       = map fst (Spec.base_talg.talg_sks (pco_talg c))
    /\ Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
         (Spec.pi_pres.pi_pres_row_eq_dec En2_eq_dec)
         (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) IP (pco_pi c)
         (Spec.pi_pres.ppo_tables _ _ _ _ _ _ _ _ _ (pco_pres c))
         (Spec.delta_inst.dlo_pres (pco_delta c)) (pco_hom c)
       = Spec.pi_universal.pu_ok (pco_tf c).

(* The ends of the counit: from Delta_M(Pi_M(I)) (delta_inst.v's
   presentation of it) to I, one image for each generator and for each
   labelled null of the source, in the source's order. *)
Definition pi_counit_ends : Prop :=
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
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (c : pi_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    pi_counit java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pcr_ok c ->
    Spec.base_transform.tf_src (pco_tf c) = Spec.delta_inst.dlo_pres (pco_delta c)
    /\ Spec.base_transform.tf_dst (pco_tf c) = IP
    /\ map fst (Spec.base_transform.tf_gens (pco_tf c))
       = map fst (Spec.base_instance.inst_gens
                    (Spec.delta_inst.dlo_pres (pco_delta c)))
    /\ map fst (Spec.base_transform.tf_sks (pco_tf c))
       = map fst (Spec.base_instance.inst_sks
                    (Spec.delta_inst.dlo_pres (pco_delta c))).

(* The image of a generator. In a finished run, the generator (s, x) of
   Delta_M(Pi_M(I)) (s an entity of S, x a row of the tables of the
   presentation of Pi_M(I)) goes to u where: x is represented by the
   generator a = (t, j) of that presentation (a row of Pi_M(I)); P is
   the part of Pi_M(I) at t; alpha is row j of P (a transform
   Delta_M(y(t)) -> I); xg is the row of y(t) holding y(t)'s one
   generator; and u is alpha's image of the generator (s, xg). *)
Definition pi_counit_gen_img : Prop :=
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
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (c : pi_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (r : Spec.delta_inst.delta_row En1)
         (u : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    pi_counit java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pcr_ok c ->
    In (r, u) (Spec.base_transform.tf_gens (pco_tf c)) ->
    exists (a : En2 * nat)
           (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
           (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
           (xg : nat),
      Spec.base_saturate.sat_repr
        (Spec.pi_pres.ppo_tables _ _ _ _ _ _ _ _ _ (pco_pres c)) (snd r)
        = Some (Spec.base_term.t_gen a)
      /\ Spec.base_saturate.key_lookup En2_eq_dec (fst a)
           (map (fun q => (Spec.pi_inst.pp_en q, q))
              (Spec.pi_inst.po_parts (pco_pi c)))
         = Some P
      /\ nth_error (Spec.pi_inst.pp_elems P) (snd a) = Some alpha
      /\ Spec.base_saturate.sat_gen Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
           (Spec.pi_inst.pp_ytab P) tt = Some xg
      /\ Spec.base_transform.tf_gen_img
           (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
           (Spec.pi_inst.pe_tf alpha) (fst r, xg) = Some u.

(* The image of a labelled null. In a finished run, a labelled null of
   Delta_M(Pi_M(I)) goes to:
     - inl g (g a labelled null of the presentation of Pi_M(I), that
       is a generator of AI): g's value in I, I's reprT on g;
     - inr (x, att) (the value x.att, x a row of the tables of the
       presentation of Pi_M(I), att an attribute of T): the value
       Pi_M(I)'s attribute table po_atts gives for att at the row
       (t, j) that represents x. *)
Definition pi_counit_sk_img : Prop :=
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
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (c : pi_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (y : Spec.base_talg.talg_gen (Spec.base_talg.talg_gen Sk Att1) Att2)
         (u : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    pi_counit java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pcr_ok c ->
    In (y, u) (Spec.base_transform.tf_sks (pco_tf c)) ->
    match y with
    | inl g =>
        Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En1 Fk1 Att1
          Gen Sk Obj (pco_tables c)
          (Spec.base_term.t_sk g : Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj)
        = Spec.delta_inst.dl_ok u
    | inr (x, att) =>
        exists (a : En2 * nat)
               (l : list (Att2 * Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)),
          Spec.base_saturate.sat_repr
            (Spec.pi_pres.ppo_tables _ _ _ _ _ _ _ _ _ (pco_pres c)) x
            = Some (Spec.base_term.t_gen a)
          /\ Spec.base_saturate.key_lookup
               (Spec.delta_inst.delta_row_eq_dec En2_eq_dec) a
               (Spec.pi_inst.po_atts (pco_pi c)) = Some l
          /\ Spec.base_saturate.key_lookup Att2_eq_dec att l = Some u
    end.
