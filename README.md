# CQL in Coq

A formalization of the core of CQL (the Categorical Query Language) in Coq
(the Rocq prover): the definitions of typesides, schemas, instances and
transforms, the data migration functors Sigma, Delta and Pi, queries with
eval and co-eval, and proofs of the properties each construction should have.

This is work in progress. The Sigma, Delta and Pi part is the finished part.

## Where to start

| Step | File | What it gives |
|---|---|---|
| 1 | `MainTheorems.v` | The 18 main theorems for Sigma, Delta and Pi in one file, each statement written out in full, with Coq's report that it rests on no axiom. |
| 2 | `READING.md` | The definitions those 18 statements mention, in reading order: about 510 definitions and 7,700 lines, out of about 92,000 lines in `Spec/`. |
| 3 | `Sanity/` | Small computed examples for the main definitions, each asserting a known fact, so a definition can be trusted without reading its code. |
| 4 | This file, below | What is false as first written, what is not proved, and the choices made where the sources left one open. |
| 5 | `STATUS.md` | Every piece, with whether it is proved and whether it was compared with CQL. |

## What is here

| Folder | Contents |
|---|---|
| `Spec/` | Definitions and statements. Each file is one piece: what a construction computes, and the properties claimed for it, written as `Prop`s. Nothing is proved here. |
| `Proofs/` | Proofs of the statements in `Spec/`. `Proofs/x.v` closes the statements of `Spec/x.v`; files named `x_*.v` are its helper lemmas. |
| `Sanity/` | Computed examples about the definitions (step 3 above). |
| `Examples/` | Helper files that build small inputs, and the compiled counterexamples named below. |
| `Show/` | Printing of inputs in CQL syntax, used by the examples. |

Counts: 213 statement files, 815 proof files, about 440,000 lines.

## How to check it

Coq checks every proof by replaying it step by step; a file with a wrong
step does not compile. There are three ways to run that check.

**1. With Docker (nothing to install).**

    docker build -t cql-coq-check .
    docker run --rm cql-coq-check

The image holds Coq 9.3.1 and this repository; running it runs `./check.sh`
(below), which takes about four minutes on 8 cores. Some warnings from
`rocq makefile` come first and are harmless. The last line printed should be

    OK: 18 main theorems, all closed under the global context

**2. With your own Coq.** You need Coq (Rocq) 9.3 with its standard
library 9.2.0 (opam packages `rocq-core` and `rocq-stdlib`; tested with
9.3.0 and 9.3.1), `rocq` on the PATH, and `make`. Then, from the top of the repository:

    ./check.sh

This compiles `MainTheorems.v` and every file it depends on, and asks Coq
of each main theorem which unproved assumptions it rests on. It fails
unless the answer is "none" for all 18. It writes its build files
(`Makefile`, `*.vo`, `build.log`, `main-theorems.log`) into this folder.
Set `JOBS=8` to use eight cores.

**3. Everything.** `check.sh` covers the main theorems only. To compile
all the files, run it once and then:

    make -j8          # about 12 minutes on 8 cores

## Trying it on your own inputs

There is no parser for CQL files here. Inputs are written as Coq terms, with
helper functions that take names as strings. The quickest way in:

1. Run the full build once (way 3 above), then open a file in `Sanity/` in
   your Coq editor, for example `Sanity/sigma_merge.v`, `Sanity/delta_paper.v` or
   `Sanity/pi_product.v`.
2. Each file defines a typeside, schemas, a mapping and an instance with
   `mk_ts`, `mk_sch`, `mk_map` and `mk_inst`, then runs a construction on
   them. Change the inputs, or add your own below.
3. To see a result, write `Compute (...)` around the expression an `Example`
   asserts, for instance `Compute (sgt_show P (sgt dv_def dauto 200 P I)).`
   An `Example` whose input you changed will fail until its expected value is
   updated, which is the point of it.

Two things to know. The helper functions differ a little between Delta, Sigma
and Pi (each comes from `Examples/*_kit.v`; the imports at the top of a
`Sanity/` file say which), so start from the file for the construction you
want. And every run takes a decider and a step limit as arguments (`dauto`
and `200` above): a limit that is too small gives a "stopped" answer, not a
wrong one.

## What "proved" means here

- Every proved statement ends in `Qed` or `Defined`. There is no `Admitted`
  and no `Axiom` or `Parameter` anywhere in the tree.
- For each piece, `Proofs/x.v` has a theorem `<name>_proof : <name>` for each
  statement `<name>` of `Spec/x.v`. `Print Assumptions` on these reports
  "Closed under the global context".
- Some helper files state a step as a `Definition ... : Prop` and take it as
  a hypothesis of a later lemma. Such a step is not an axiom: the closing
  theorem is only proved once every step it uses has been proved. A few
  helper files hold steps from routes that were given up; they should not
  be used by any closing theorem, but this has not been checked file by
  file.
- "Compared with CQL" in `STATUS.md` means that the piece was also run on
  small programs next to the Java implementation of CQL and the answers were
  compared. Those runs are not in this copy.

## Statements that are false as first written

Proving found several statements that were false as first written. Each
has a compiled counterexample. The first form is kept, with a status line at
the top of the file, because other files use its definitions. The
replacement is the statement to read.

| First form | Why it fails | Counterexample | Replacement (proved) |
|---|---|---|---|
| `Spec/pi_universal.v` | A schema with a repeated entity name; also a case with literals | `Examples/pi_universal_dupent_src.v`, `Examples/pi_universal_dupent_dst.v`, `Examples/pi_universal_litsweep.v` | `Spec/pi_universal_nodup.v` |
| `Spec/eval_coeval_chain.v` | The instance is not required to be well formed | `Examples/eval_coeval_chain_atk_lit.v` | `Spec/eval_coeval_chain_wf.v` |
| `Spec/sd_natural.v` (unit square) | A transform may send a labelled null to a literal that no equation of the target mentions | `Proofs/sd_nat_refute_unit.v` | `Spec/sd_natural_lits.v` |
| `Spec/rel_delta_eq_eval.v` (co-eval half) | The two sides read literals in different ways | `Examples/rel_delta_eq_eval_q3_cx_top.v` | not written yet |

## Not proved yet

| Statement | State |
|---|---|
| `Spec/pi_fk_sound.v` | Superseded by `Spec/pi_fk_sound_wide.v`, which is proved. |
| `Spec/eval_inst_valid.v` | `eval_rows_transforms` is proved; `eval_inst_valid` is not. |
| `Spec/eval_adjoint.v` | No proof. The laws likely need to be stated up to isomorphism. |
| `Spec/sort_transport_carriers.v` | No proof, and nothing depends on it. |

Aggregation in queries has definitions and checks (`Spec/eval_agg_*.v`) but
its laws are not stated yet.

## Choices a reader should know about

1. **Literals are read widely.** A literal (an external value of the
   typeside) counts as a term of an instance when the typeside accepts it,
   whether or not an equation of the instance mentions it. Statements that
   depend on this carry `lits` or `wide` in their names. The Java
   implementation behaves this way in some places and not in others.
2. **Sigma has a step bound.** `Spec/sigma_by_chase.v` computes Sigma by a
   bounded saturation and proves that, when it stops within the bound, the
   result is isomorphic to Sigma as defined by the presentation
   (`Spec/sigma_tables.v`). Nothing is claimed for runs that do not stop.
3. **Aggregation** is specified for operations that form a commutative
   monoid, so that the result does not depend on the order of the rows.

## Known loose ends in the comments

Some comments say "see statement.md". That is a per-piece note on
representation choices. Those notes are not in this copy yet.

## Licence

Not chosen yet.
