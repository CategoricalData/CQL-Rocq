(* Piece pi-choices-complete: the two enumerations of pi_inst.v miss
   nothing.
   pi_inst.v finds the rows of Pi_M(I) at an entity t of T by
   trying candidates: every assignment of a row of I's saturated tables
   to each generator of D = Delta_M(y(t)) (pi_choices), with every
   choice of a listed value for each free labelled null of D
   (pi_null_choices); each candidate is then checked (pi_elems). This
   file states that the two enumerations are complete:
     - pi_choices_lists_all: for any tables IT and any list gs of
       generators with their entities, every list that gives, position
       by position, each generator (r, en) of gs a row of IT at en is
       one of the lists pi_choices answers. Each position is chosen on
       its own, so a generator written twice in gs may get two
       different rows.
     - pi_choices_lists_all_fn: the same for an assignment given as a
       function f from generators to rows (a generator written twice
       then gets the same row twice); a special case of the first.
     - pi_null_choices_lists_all: when pi_inst answered pi_ok o (I's
       saturation being IT), for each part P of o, with D its Delta
       presentation and fs the free nulls of its plan pp_plan P, and vs
       the listed values (po_values o, [] when it is None, which is what
       pi_inst.v passed to the part): pi_null_choices answers pi_ok ncs
       for some ncs; the rows of P are what pi_elems keeps from the
       candidates built out of that ncs and of pi_choices on D's
       generators; and every list choosing, null by null in the order
       of fs, a position i in the listed values of that null's type
       (with the value v found there) is in ncs.
   The definitions are those of Spec/pi_inst.v, not redefined.
   No well-formedness is assumed; nothing requires a list to be free of
   repeats.
   Not here: that the listed values cover I's values
   (pi-values-complete); that a kept candidate matches a given
   transform (pi-inst-complete); that IT is I's finished saturation
   (pi-inst-sat-finish).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_collage Spec.base_mapping Spec.base_instance Spec.base_saturate
  Spec.base_talg Spec.delta_inst Spec.pi_inst.

(* (a) Every assignment of rows to generators, position by position, is
   a candidate of pi_choices. *)
Definition pi_choices_lists_all : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 Gen Sk Obj : Type)
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (gs : list (Spec.delta_inst.delta_row En1 * En1))
         (a : list (Spec.delta_inst.delta_row En1 * nat)),
    Forall2
      (fun (p : Spec.delta_inst.delta_row En1 * nat)
           (q : Spec.delta_inst.delta_row En1 * En1) =>
         fst p = fst q
         /\ In (snd p) (Spec.base_saturate.sat_en En1_eq_dec IT (snd q)))
      a gs ->
    In a (Spec.pi_inst.pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj
            En1_eq_dec IT gs).

(* (a') The same, for an assignment given as a function on generators. *)
Definition pi_choices_lists_all_fn : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 Gen Sk Obj : Type)
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (gs : list (Spec.delta_inst.delta_row En1 * En1))
         (f : Spec.delta_inst.delta_row En1 -> nat),
    (forall r en, In (r, en) gs ->
       In (f r) (Spec.base_saturate.sat_en En1_eq_dec IT en)) ->
    In (map (fun p => (fst p, f (fst p))) gs)
       (Spec.pi_inst.pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj
          En1_eq_dec IT gs).

(* (b) In a finished run, at each part: pi_null_choices answered, the
   part's rows come from its answer and pi_choices, and every choice of
   listed values (by position) for the free nulls is in its answer. *)
Definition pi_null_choices_lists_all : Prop :=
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
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
                Obj),
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
      = Spec.base_saturate.run_ok IT ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    In P (Spec.pi_inst.po_parts o) ->
    let t := Spec.pi_inst.pp_en P in
    let D := Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P) in
    let pl := Spec.pi_inst.pp_plan P in
    let vs := match Spec.pi_inst.po_values o with
              | Some vs => vs
              | None => []
              end in
    let fs := Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj pl in
    exists ncs,
      Spec.pi_inst.pi_null_choices V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
        Obj Cls Ty_eq_dec Att2_eq_dec t D vs fs
      = Spec.pi_inst.pi_ok ncs
      /\ Spec.pi_inst.pi_elems V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
           Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
           Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
           t (dI fuel (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)))
           D IP IT pl
           (flat_map (fun a => map (fun ch => (a, ch)) ncs)
              (Spec.pi_inst.pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj
                 En1_eq_dec IT (Spec.base_instance.inst_gens D)))
         = Spec.pi_inst.pi_ok (Spec.pi_inst.pp_elems P)
      /\ forall c : list (Spec.base_talg.talg_gen Empty_set Att2
                          * (nat * Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)),
           map fst c = fs ->
           (forall g i v, In (g, (i, v)) c ->
              exists ty l,
                Spec.base_saturate.key_lookup
                  (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) g
                  (Spec.base_instance.inst_sks D) = Some ty
                /\ Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some l
                /\ nth_error l i = Some v) ->
           In c ncs.
