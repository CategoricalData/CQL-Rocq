(* Piece eval-comp-law, step ecl_o12_o1_eqs. NOT PROVED. The theorem is therefore not stated here.

   Closed (Proofs/eval_comp_law_o12_s_o1_eqs_path.v, no assumptions):
   - o1eqs_ty_none: a side of a type sort reads None in ecl_o12_sem.
   - o1eqs_path: a side of entity sort b read at a row r has a value
                     meeting P b, when every foreign key step carries P.
   - o1eqs_sides: for eq in sch_eqs S of a well-formed S, and the
                     o1_fks premise, either both sides read None, or both
                     read Some zl / Some zr with zl, zr rows of one entity b
                     and both sides of sort s_en b.
   Use: after unfold ecl_o12_o1_eqs; intros (let-binders already reduced),
   apply o1eqs_sides with S:= q_dst Q1 (sch_wf is the 3rd conjunct of
   ecl_query_ok Q1; the fk premise is Hfks specialised to the run). The
   None case closes by rewriting. What is left is zl = zr: two rows of b
   reached from r along the two sides by eval_fk Q1 T A. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_o12_iface.
From CqlCoq Require Import Proofs.eval_comp_law_o12_s_o1_eqs_path.
