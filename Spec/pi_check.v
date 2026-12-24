(* Piece pi-check: Pi refuses an instance on the wrong schema.
   CQL, at typing (InstExpPi.type):
     SchExp t0 = I.type(G);
     Pair<SchExp, SchExp> t1 = F.type(G);
     if (!G.eq(t1.first, t0)) throw "Type error: In pi F I domain of
     mapping is " + t1.first + " but instance has schema " + t0
   where t1.first is the mapping's source schema expression and t0 the
   instance's schema expression, and G.eq (CqlTyping.eq) compares the
   two expressions after resolve with Java equals.
   So the check is on schema EXPRESSIONS, not on schema contents. The
   schema records of base_schema.v keep no written form, so the two
   expressions are inputs here, beside the mapping and the instance:
     XF  the mapping's source schema expression, after resolve;
     XI  the instance's schema expression, after resolve.
   Both are values of the type Spec.sigma_check.sch_rx: a schema
   literal as written (rx_lit, holding the record
   Spec.base_transform_shape.sch_xp; CQL: SchExpRaw, compared with
   SchExpRaw.equals) or an expression of another form (rx_other; CQL:
   SchExpSrc for dom_m F, SchExpLit for a constant,...), compared with
   the caller's decider; a literal and another form never compare
   equal (getClass()). The comparison is the Spec.sigma_check.sch_rx_same / sch_rx_sameb, used unchanged: Sigma's
   check (InstExpSigma.type) is written the same way as Pi's.
   The check reads only XF and XI. The answer is ok, or a refusal
   naming XF and XI, in the order of CQL's message.
   Also here: pi_checked, which runs the check first and applies
   pi_inst (pi_inst.v) only to an accepted pair. CQL types the whole
   program (CqlTyping) before any instance is computed
   (InstExpPi.eval0).
   Not here: resolving names to expressions ("Not an instance",
   "Not a mapping", "Unbound..."), and reading CQL's text into sch_xp
   (the caller's); the check that pi allows each option written on it
   ("Option not allowed", CqlTyping; piece base-options-allowed);
   checking the instance (base-instance-check) or the mapping
   (base-mapping-check) themselves; the Pi construction and why it
   stops (pi-inst, pi-stops; "Cannot enumerate" is raised during
   evaluation, inside pi_inst's listing of values); transforms
   (pi-trans).*)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_decide Spec.base_term_type Spec.pi_inst.
From CqlCoq Require Spec.sigma_check.

(* ------------------------------------------------------------------ *)
(* The check.                                                          *)
(* ------------------------------------------------------------------ *)

Section PiCheck.

  (* TE IM OK OV NM RT OX: the types of Spec.sigma_check.sch_rx
     (typeside expressions, imported schema expressions, option names,
     option values, names, raw terms, expressions of other forms). *)
  Variables TE IM OK OV NM RT OX : Type.

  (* Java equals on each of those types. *)
  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.

  Local Abbreviation RX := (Spec.sigma_check.sch_rx TE IM OK OV NM RT OX).

  (* The answer of the check. *)
  Inductive pi_check_result : Type :=
  | pc_ok
  | pc_wrong_schema (dom : RX) (has : RX).
      (* CQL: "domain of mapping is " + t1.first (dom) + " but instance
              has schema " + t0 (has) *)

  (* Accept when the mapping's source schema expression XF and the
     instance's schema expression XI are the same.
     CQL: InstExpPi.type: if (!G.eq(t1.first, t0)) throw... *)
  Definition pi_check (XF XI : RX) : pi_check_result :=
    if Spec.sigma_check.sch_rx_sameb TE_eq_dec IM_eq_dec OK_eq_dec
         OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec XF XI
    then pc_ok
    else pc_wrong_schema XF XI.

End PiCheck.

Arguments pi_check_result TE IM OK OV NM RT OX : clear implicits.
Arguments pc_ok {TE IM OK OV NM RT OX}.
Arguments pc_wrong_schema {TE IM OK OV NM RT OX} dom has.
Arguments pi_check {TE IM OK OV NM RT OX}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  XF XI.

(* ------------------------------------------------------------------ *)
(* Pi behind the check.                                                *)
(* ------------------------------------------------------------------ *)

Section PiChecked.

  Variables TE IM OK OV NM RT OX : Type.
  (* As in pi_inst.v: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of
     the mapping's source (and the kinds of names of the instance's
     schema); En2, Fk2, Att2 those of its target; Gen, Sk the
     generators and labelled nulls of the instance; Cls the external
     classes. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.

  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.

  (* What pi_inst takes, in its order (pi_inst.v). *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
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

  Local Abbreviation RX := (Spec.sigma_check.sch_rx TE IM OK OV NM RT OX).
  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation presI := (inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation colI := (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation decI := (decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj colI).
  Local Abbreviation colY := (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation decY :=
    (decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj colY).
  Local Abbreviation out :=
    (pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation stop :=
    (pi_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).

  (* Pi with its check in front. *)
  Inductive pi_checked_result : Type :=
  | pk_ok (P : out)
      (* the check accepted and pi_inst gave this answer *)
  | pk_wrong_schema (dom : RX) (has : RX)
      (* the check refused; nothing was computed *)
  | pk_pi_stop (why : stop).
      (* the check accepted and pi_inst stopped, for this reason *)

  (* The check first; pi_inst only on an accepted pair. XF and XI are
     the resolved schema expressions of M's source and of IP's schema;
     dI, dY, fuel, size, M, IP as pi_inst takes them.
     CQL: the whole program is typed (CqlTyping, InstExpPi.type) before
     any instance is computed (InstExpPi.eval0). *)
  Definition pi_checked (dI : decI) (dY : decY) (fuel size : nat) (M : mp)
      (IP : presI) (XF XI : RX) : pi_checked_result :=
    match pi_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
            RT_eq_dec OX_eq_dec XF XI with
    | pc_wrong_schema d h => pk_wrong_schema d h
    | pc_ok =>
        match pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                dI dY fuel size M IP with
        | pi_ok P => pk_ok P
        | pi_fail w => pk_pi_stop w
        end
    end.

End PiChecked.

Arguments pi_checked_result
  TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
  : clear implicits.
Arguments pk_ok
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} P.
Arguments pk_wrong_schema
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls}
  dom has.
Arguments pk_pi_stop
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls}
  why.
Arguments pi_checked
  {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
  java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec dI dY fuel size M IP XF XI.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_check.v). Statements only.              *)
(* ------------------------------------------------------------------ *)

(* The check accepts exactly when the two schema expressions are the
   same, and a refusal names the mapping's source expression and the
   instance's schema expression, in that order. *)
Definition pi_check_correct : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (XF XI : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX),
    (pi_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
       RT_eq_dec OX_eq_dec XF XI = pc_ok
     <-> Spec.sigma_check.sch_rx_same XF XI) /\
    (forall d h,
       pi_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
         RT_eq_dec OX_eq_dec XF XI = pc_wrong_schema d h
       <-> (~ Spec.sigma_check.sch_rx_same XF XI /\ d = XF /\ h = XI)).

(* Pi with its check: an answer or a stop comes only from an accepted
   pair, and is then exactly what pi_inst gives; a refusal comes only
   from a pair whose schema expressions differ, and names them. *)
Definition pi_checked_spec : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> obj_verdict)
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
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (XF XI : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX),
    let run :=
      pi_checked TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
        RT_eq_dec OX_eq_dec java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
        Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
        XF XI in
    let pi :=
      pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
        En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP in
    (forall P,
       run = pk_ok P
       <-> (Spec.sigma_check.sch_rx_same XF XI /\ pi = pi_ok P)) /\
    (forall w,
       run = pk_pi_stop w
       <-> (Spec.sigma_check.sch_rx_same XF XI /\ pi = pi_fail w)) /\
    (forall d h,
       run = pk_wrong_schema d h
       <-> (~ Spec.sigma_check.sch_rx_same XF XI /\ d = XF /\ h = XI)).
