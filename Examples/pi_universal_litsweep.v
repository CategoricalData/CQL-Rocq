(* pi-universal: literal sweep.

   Corner attacked: an external type ty' whose class accepts a literal
   (o') but which has no closed term in I, with a typeside equation
   whose ty' variable is on neither side (forall y:ty'. c = d).

   Finding: this corner refutes
   Spec.pi_universal.pi_universal. The input and the proof are in
   Examples/pi_universal_nodup_declare.v (pu_declare_false), on the
   input of Examples/pi_inst_complete_declare.v. This file restates
   it under the sweep's name and lists the facts it rests on, so the
   result compiles on its own and its assumptions are printed here.

   The input (no repeated entity names: S = {s}, T = {t}):
     typeside: types ty, ty'; ty' external, class C, the class test
       accepts only o', the listing is [o'];
       symbols d c: ty, f: ty' -> ty;
       equations in context y: ty':  c = d,  f(y) = c.
     S = {s}.  T = {t; b: t -> ty; forall x:t. b(x) = f(o')}.
     M: s |-> t.  I = {e: s} (no equations, no nulls).
     The literal o' sits in T's schema equation only.
   Pi_M(I) = o0: one row at t, b of that row = d (y(t)'s decider fixes
   ?0.b:= d), po_declared o0 = [] (no free null).
   J = {x: t}; Delta_M(J) = D1: generator (s,0), null ?0.b: ty,
   equation ?0.b = f(o').

   Why it breaks (clause 4, onto, of pu_bijection):
     f1: D1 -> I, (s,0) |-> e, ?0.b |-> c, is pu_flat_valid_tf: its
     one equation c = f(o') is judged by pu_eqI with o' declared (the
     judged term holds it), where c = f(o') is provable.
     The only valid h: J -> Pi_M(I) sends x to the one row, and its
     h^b sends ?0.b to d. pu_flat_same_tf compares d with c by pu_eqI
     with nothing declared (po_declared o0 = [], neither term holds a
     literal); in I's theory ty' has no closed term, so c = d is not
     provable (a two-valued model, pi_inst_complete_declare.not_cd).
     So f1 is no h^b.

   Deciders (pu_decider_right, every accepted js): dIq is asked only
   d = f(o') on I's collage; it is not well sorted at js = [] (o' has no
   sort there), so question_ok excludes it, and it is provable at every
   js holding o'. dYq is asked only b(tt) = d on y(t)'s collage, which
   holds o' in its own equation. Neither is ever asked c = d, the
   question pu_decider_right would force to "did not decide".

   Readings used by each side:
     hypotheses: pu_setting_pi (map_respects_eqs read with plain
       base_decide_sound.provable over T's collage; deciders right for
       every accepted js), pu_setting_J (J's decider never decides);
     conclusion: pu_eqI / pu_sortI = pu_eq_with / pu_sort_with at
       js = po_declared o0 = [] plus the literals of the two judged
       terms only (the per-question reading, not the wide
       lit_provable reading). *)
From CqlCoq Require Import Spec.pi_universal.
From CqlCoq Require Examples.pi_inst_complete_declare Examples.pi_universal_nodup_declare.

(* The facts the refutation rests on, under the sweep's names. *)
Definition litsweep_no_declared := Examples.pi_inst_complete_declare.o0_declared.
Definition litsweep_c_d_unprovable := Examples.pi_inst_complete_declare.not_cd.
Definition litsweep_hypotheses := Examples.pi_universal_nodup_declare.all_hypotheses.
Definition litsweep_f1_valid := Examples.pi_universal_nodup_declare.f1_valid.
Definition litsweep_f1_unreached := Examples.pi_universal_nodup_declare.no_h_for_f1.

Check litsweep_no_declared.
Check litsweep_c_d_unprovable.
Check litsweep_f1_unreached.

(* The statement is false in the corner. *)
Theorem pi_universal_litsweep_false : ~ Spec.pi_universal.pi_universal.
Proof. exact Examples.pi_universal_nodup_declare.pu_declare_false. Qed.

Print Assumptions pi_universal_litsweep_false.
