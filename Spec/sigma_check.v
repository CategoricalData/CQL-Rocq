(* Piece sigma-check: Sigma refuses an instance on the wrong schema.
   CQL, at typing (InstExpSigma.type):
     if (!G.eq(t1.first, t0)) throw "Type error: In sigma F I domain of
     mapping is... but instance has schema..."
   where t1.first is the mapping's source schema expression and t0 the
   instance's schema expression, and G.eq (CqlTyping.eq) compares the
   two expressions after resolve with Java equals.
   So the check is on schema EXPRESSIONS, not on schema contents. The
   schema records of base_schema.v keep no written form, so the two
   expressions are inputs here, beside the mapping and the instance:
     XF  the mapping's source schema expression, after resolve;
     XI  the instance's schema expression, after resolve.
   A resolved schema expression (sch_rx) is either a schema literal as
   written (rx_lit, holding the record sch_xp of
   base_transform_shape.v; CQL: SchExpRaw) or an expression of another
   form (rx_other: dom_m F, cod_m F, empty: T,...; CQL: SchExpSrc,
   SchExpDst, SchExpEmpty,...), whose type and equality are the
   caller's. Two literals are compared by the sch_xp_same / sch_xp_sameb (SchExpRaw.equals); two other forms by
   the caller's decider (that class's equals); a literal and another
   form are never the same (each of these equals methods first
   checks getClass() != obj.getClass()).
   The check reads only XF and XI. The answer is ok, or a refusal
   naming XF and XI, in the order of CQL's message.
   Also here: sigma_checked, which runs the check first and applies
   sigma_pres (sigma_pres.v) only to an accepted pair.
   Not here: resolving names to expressions, and reading CQL's text
   into sch_xp (the caller's); checking the instance (base-instance-
   check) or the mapping (base-mapping-check) themselves; the Sigma
   construction (sigma-pres); transforms (sigma-trans-check). *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_transform_shape Spec.sigma_pres.

(* ------------------------------------------------------------------ *)
(* A schema expression after resolve.                                  *)
(* ------------------------------------------------------------------ *)

(* TE IM OK OV NM RT are the types of sch_xp (base_transform_shape.v):
   typeside expressions, imported schema expressions, option names,
   option values, names, raw terms. OX is the type of the schema
   expressions of every other form (CQL: SchExpSrc for dom_m F,
   SchExpDst for cod_m F, SchExpEmpty for empty: T, SchExpLit, and
   whatever SchExpInst.resolve returns that is not a literal). *)
Inductive sch_rx (TE IM OK OV NM RT OX : Type) : Type :=
| rx_lit (x : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
    (* a schema literal as written; CQL: SchExpRaw *)
| rx_other (o : OX).
    (* any other form; CQL: another subclass of SchExp *)

Arguments rx_lit {TE IM OK OV NM RT OX} x.
Arguments rx_other {TE IM OK OV NM RT OX} o.

(* The same schema expression. CQL: equals on the two resolved
   expressions: two literals by SchExpRaw.equals (here the sch_xp_same); two other forms by their own equals (here equality in
   OX); a literal and another form never (the getClass() check). *)
Definition sch_rx_same {TE IM OK OV NM RT OX : Type}
    (a b : sch_rx TE IM OK OV NM RT OX) : Prop :=
  match a, b with
  | rx_lit x1, rx_lit x2 => Spec.base_transform_shape.sch_xp_same x1 x2
  | rx_other o1, rx_other o2 => o1 = o2
  | _, _ => False
  end.

(* The computed comparison. The deciders stand for Java equals on each
   type (TyExp.equals, SchExp.equals, String.equals for option names,
   option values and names, RawTerm.equals, and the equals of the other
   forms). *)
Definition sch_rx_sameb {TE IM OK OV NM RT OX : Type}
    (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
    (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
    (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
    (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
    (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
    (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
    (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
    (a b : sch_rx TE IM OK OV NM RT OX) : bool :=
  match a, b with
  | rx_lit x1, rx_lit x2 =>
      Spec.base_transform_shape.sch_xp_sameb
        TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec x1 x2
  | rx_other o1, rx_other o2 =>
      Spec.base_transform_shape.dec_eqb OX_eq_dec o1 o2
  | _, _ => false
  end.

(* ------------------------------------------------------------------ *)
(* The check, and Sigma behind it.                                     *)
(* ------------------------------------------------------------------ *)

Section SigmaCheck.

  Variables TE IM OK OV NM RT OX : Type.
  (* As in sigma_pres.v. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.
  (* Needed by sigma_pres. *)
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.

  Local Abbreviation RX := (sch_rx TE IM OK OV NM RT OX).
  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation pres1 := (inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation pres2 := (inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj).

  (* The answer of the check. *)
  Inductive sigma_check_result : Type :=
  | sc_ok
  | sc_wrong_schema (dom : RX) (has : RX).
      (* "domain of mapping is dom but instance has schema has" *)

  (* Accept when the mapping's source schema expression XF and the
     instance's schema expression XI are the same.
     CQL: InstExpSigma.type: if (!G.eq(t1.first, t0)) throw... *)
  Definition sigma_check (XF XI : RX) : sigma_check_result :=
    if sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
         RT_eq_dec OX_eq_dec XF XI
    then sc_ok
    else sc_wrong_schema XF XI.

  (* Sigma with its check in front. *)
  Inductive sigma_checked_result : Type :=
  | sk_ok (J : pres2)
  | sk_wrong_schema (dom : RX) (has : RX)
  | sk_sigma_err (e : sigma_error V Ty Sym En1 Fk1 Att1 Gen Sk Obj).

  (* The check first; sigma_pres only on an accepted pair. XF and XI are
     the resolved schema expressions of M's source and of I's schema.
     CQL: the whole program is typed (CqlTyping) before any instance is
     computed (InstExpSigma.eval0). *)
  Definition sigma_checked (M : mp) (I : pres1) (XF XI : RX)
    : sigma_checked_result :=
    match sigma_check XF XI with
    | sc_wrong_schema d h => sk_wrong_schema d h
    | sc_ok =>
        match sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I with
        | sp_ok J => sk_ok J
        | sp_err e => sk_sigma_err e
        end
    end.

End SigmaCheck.

Arguments sc_ok {TE IM OK OV NM RT OX}.
Arguments sc_wrong_schema {TE IM OK OV NM RT OX} dom has.
Arguments sigma_check {TE IM OK OV NM RT OX}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  XF XI.
Arguments sk_ok
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} J.
Arguments sk_wrong_schema
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  dom has.
Arguments sk_sigma_err
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} e.
Arguments sigma_checked
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I XF XI.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sigma_check.v). Statements only.           *)
(* ------------------------------------------------------------------ *)

(* sch_rx_sameb decides sch_rx_same. *)
Definition sch_rx_sameb_correct : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (a b : sch_rx TE IM OK OV NM RT OX),
    sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec OX_eq_dec a b = true
    <-> sch_rx_same a b.

(* The check accepts exactly when the two schema expressions are the
   same, and a refusal names the mapping's source expression and the
   instance's schema expression, in that order. *)
Definition sigma_check_correct : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (XF XI : sch_rx TE IM OK OV NM RT OX),
    (sigma_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
       RT_eq_dec OX_eq_dec XF XI = sc_ok
     <-> sch_rx_same XF XI) /\
    (forall d h,
       sigma_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
         RT_eq_dec OX_eq_dec XF XI = sc_wrong_schema d h
       <-> (~ sch_rx_same XF XI /\ d = XF /\ h = XI)).

(* Sigma with its check: an answer or a Sigma error comes only from an
   accepted pair, and is then exactly what sigma_pres gives; a refusal
   comes only from a pair whose schema expressions differ. *)
Definition sigma_checked_spec : Prop :=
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
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (XF XI : sch_rx TE IM OK OV NM RT OX),
    (forall J,
       sigma_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
         RT_eq_dec OX_eq_dec V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         M I XF XI = sk_ok J
       <-> (sch_rx_same XF XI /\
            sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
              = sp_ok J)) /\
    (forall e,
       sigma_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
         RT_eq_dec OX_eq_dec V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         M I XF XI = sk_sigma_err e
       <-> (sch_rx_same XF XI /\
            sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
              = sp_err e)) /\
    (forall d h,
       sigma_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
         RT_eq_dec OX_eq_dec V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         M I XF XI = sk_wrong_schema d h
       <-> (~ sch_rx_same XF XI /\ d = XF /\ h = XI)).
