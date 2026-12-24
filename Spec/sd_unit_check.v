(* Piece sd-unit-check: the unit refuses an instance on the wrong schema.
   CQL, at typing (TransExpSigmaDeltaUnit.type):
     SchExp x = I.type(G);
     if (!G.eq(x, F.type(G).first)) throw "In unit F I, mapping domain
       is <F.type(G).first> but instance schema is <x>"
   x is the instance's schema expression, F.type(G).first the mapping's
   source (domain) schema expression, and G.eq (CqlTyping.eq) resolves
   both and compares them with Java equals. So the check is on schema
   EXPRESSIONS. The schema records of base_schema.v keep no written
   form, so the two resolved expressions are inputs here, beside the
   mapping and the instance:
     XM  the mapping's source schema expression, after resolve;
     XI  the instance's schema expression, after resolve.
   A resolved schema expression (unit_rx) is either a schema literal as
   written (urx_lit, holding the record sch_xp of
   base_transform_shape.v; CQL: SchExpRaw) or an expression of another
   form (urx_other: dom_m F, a SchExpLit,...; CQL: SchExpSrc,
   SchExpLit,...), whose type and equality are the caller's. Two
   literals are compared by the sch_xp_same / sch_xp_sameb
   (SchExpRaw.equals); two other forms by the caller's decider (that
   class's equals); a literal and another form are never the same (the
   getClass() test at the start of each equals).
   CQL makes no second schema test when it evaluates the unit
   (SigmaDeltaUnitTransform, SigmaInstance, and DeltaInstance on F.dst
   against F.dst), so there is none here: the check reads only XM and
   XI. The answer is ok, or a refusal naming XM and XI, in the order of
   CQL's message.
   Also here: sd_unit_checked, which runs the check first and applies
   sd_unit (sd_unit.v) only to an accepted pair, as CQL types the whole
   program before it evaluates anything.
   Not here: resolving names to expressions and reading CQL's text into
   sch_xp (the caller's, who also keeps XM and XI consistent with M and
   I); building the unit (sd-unit); equation checks of transforms
   (base-transform-check, sd-valid).*)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_transform_shape Spec.base_diverge_guard
  Spec.base_decide Spec.base_collage Spec.sd_unit.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* A schema expression after resolve.                                  *)
(* ------------------------------------------------------------------ *)

(* TE IM OK OV NM RT are the types of sch_xp (base_transform_shape.v):
   typeside expressions, imported schema expressions, option names,
   option values, names, raw terms. OX is the type of the resolved
   schema expressions of every other form (CQL: SchExpSrc for dom_m F,
   which resolves to itself; SchExpLit, from a mapping or instance
   literal; whatever else resolve returns that is not a SchExpRaw). *)
Inductive unit_rx (TE IM OK OV NM RT OX : Type) : Type :=
| urx_lit (x : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
    (* a schema literal as written; CQL: SchExpRaw *)
| urx_other (o : OX).
    (* any other form; CQL: another subclass of SchExp *)

Arguments urx_lit {TE IM OK OV NM RT OX} x.
Arguments urx_other {TE IM OK OV NM RT OX} o.

(* The same resolved schema expression. CQL: equals on the two resolved
   expressions: two literals by SchExpRaw.equals (here the sch_xp_same); two other forms by their own equals (here equality in
   OX); a literal and another form never (getClass() differs). *)
Definition unit_rx_same {TE IM OK OV NM RT OX : Type}
    (a b : unit_rx TE IM OK OV NM RT OX) : Prop :=
  match a, b with
  | urx_lit x1, urx_lit x2 => Spec.base_transform_shape.sch_xp_same x1 x2
  | urx_other o1, urx_other o2 => o1 = o2
  | _, _ => False
  end.

(* The computed comparison. The deciders stand for Java equals on each
   type (TyExp.equals, SchExp.equals, String.equals for option names,
   option values and names, RawTerm.equals, and the equals of the other
   forms). *)
Definition unit_rx_sameb {TE IM OK OV NM RT OX : Type}
    (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
    (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
    (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
    (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
    (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
    (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
    (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
    (a b : unit_rx TE IM OK OV NM RT OX) : bool :=
  match a, b with
  | urx_lit x1, urx_lit x2 =>
      Spec.base_transform_shape.sch_xp_sameb
        TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec x1 x2
  | urx_other o1, urx_other o2 =>
      Spec.base_transform_shape.dec_eqb OX_eq_dec o1 o2
  | _, _ => false
  end.

(* ------------------------------------------------------------------ *)
(* The answers.                                                        *)
(* ------------------------------------------------------------------ *)

(* sduc_ok                    accepted
   sduc_wrong_schema dom has  the mapping's domain schema expression
                              dom and the instance's schema expression
                              has differ (CQL: "mapping domain is dom
                              but instance schema is has") *)
Inductive sd_unit_check_result (TE IM OK OV NM RT OX : Type) : Type :=
| sduc_ok
| sduc_wrong_schema (dom has : unit_rx TE IM OK OV NM RT OX).

Arguments sduc_ok {TE IM OK OV NM RT OX}.
Arguments sduc_wrong_schema {TE IM OK OV NM RT OX} dom has.

(* The unit with its check in front.
   sduk_ok o                accepted, and sd_unit finished with o
   sduk_wrong_schema d h    refused at typing (as sduc_wrong_schema)
   sduk_stop w              accepted, and sd_unit stopped with w (out of
                            steps included) *)
Inductive sd_unit_checked_result
    (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    : Type :=
| sduk_ok
    (o : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
| sduk_wrong_schema (dom has : unit_rx TE IM OK OV NM RT OX)
| sduk_stop
    (w : Spec.sd_unit.sd_unit_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Arguments sduk_ok {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen Sk Obj} o.
Arguments sduk_wrong_schema {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen Sk Obj} dom has.
Arguments sduk_stop {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen Sk Obj} w.

(* ------------------------------------------------------------------ *)
(* The check, and the unit behind it.                                  *)
(* ------------------------------------------------------------------ *)

Section SdUnitCheck.

  Variables TE IM OK OV NM RT OX : Type.
  (* As in sd_unit.v. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.
  (* Needed by sd_unit. *)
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

  Local Abbreviation RX := (unit_rx TE IM OK OV NM RT OX).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation pres1 :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation dec2 :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
       (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)).
  Local Abbreviation res := (sd_unit_check_result TE IM OK OV NM RT OX).
  Local Abbreviation kres :=
    (sd_unit_checked_result TE IM OK OV NM RT OX
       V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  (* Accept when the mapping's domain schema expression XM and the
     instance's schema expression XI are the same.
     CQL: TransExpSigmaDeltaUnit.type:
       if (!G.eq(x, F.type(G).first)) throw... *)
  Definition sd_unit_check (XM XI : RX) : res :=
    if unit_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
         RT_eq_dec OX_eq_dec XI XM
    then sduc_ok
    else sduc_wrong_schema XM XI.

  (* The check first; sd_unit only on an accepted pair, with o, d and
     fuel passed to sd_unit unchanged. XM and XI are the resolved schema
     expressions of M's source and of I's schema.
     CQL: the whole program is typed (CqlTyping) before any transform is
     computed (TransExpSigmaDeltaUnit.eval0). *)
  Definition sd_unit_checked (o : Spec.base_diverge_guard.diverge_opts)
      (d : dec2) (fuel : nat) (XM XI : RX) (M : mp) (I : pres1) : kres :=
    match sd_unit_check XM XI with
    | sduc_wrong_schema dm h => sduk_wrong_schema dm h
    | sduc_ok =>
        match Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec o d fuel M I with
        | Spec.sd_unit.sdu_ok out => sduk_ok out
        | Spec.sd_unit.sdu_stop w => sduk_stop w
        end
    end.

End SdUnitCheck.

Arguments sd_unit_check {TE IM OK OV NM RT OX}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  XM XI.
Arguments sd_unit_checked {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen Sk Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  o d fuel XM XI M I.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sd_unit_check.v). Statements only.         *)
(* ------------------------------------------------------------------ *)

(* The computed comparison of two resolved schema expressions answers
   true exactly when they are the same. *)
Definition unit_rx_sameb_correct : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (a b : unit_rx TE IM OK OV NM RT OX),
    unit_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec OX_eq_dec a b = true
    <-> unit_rx_same a b.

(* The check accepts exactly when the instance's schema expression XI
   and the mapping's domain schema expression XM are the same, and
   otherwise refuses naming XM and XI, in that order. *)
Definition sd_unit_check_correct : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (XM XI : unit_rx TE IM OK OV NM RT OX),
    let r := sd_unit_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec OX_eq_dec XM XI in
    (r = sduc_ok <-> unit_rx_same XI XM) /\
    (forall dm h,
       r = sduc_wrong_schema dm h
       <-> (~ unit_rx_same XI XM /\ dm = XM /\ h = XI)).

(* The unit with its check: refused exactly as the check refuses, and on
   an accepted pair it answers what sd_unit answers, a finished run or a
   stop alike. *)
Definition sd_unit_checked_spec : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (OX_eq_dec   : forall x y : OX,   {x = y} + {x <> y})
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
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (XM XI : unit_rx TE IM OK OV NM RT OX)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj),
    let k := sd_unit_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
               En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel
               XM XI M I in
    let u := Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
               Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
               Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I in
    (~ unit_rx_same XI XM -> k = sduk_wrong_schema XM XI) /\
    (unit_rx_same XI XM ->
       (forall out, k = sduk_ok out <-> u = Spec.sd_unit.sdu_ok out) /\
       (forall w, k = sduk_stop w <-> u = Spec.sd_unit.sdu_stop w)).
