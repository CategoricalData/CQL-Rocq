# Sanity checks

Small files that run the definitions on inputs whose answers are already known
from the mathematics (the paper or CQL's shipped examples). Every claim is an
`Example ... = <expected value written out>`, proved by `vm_compute; reflexivity`.
There is no `Admitted`, no axiom and no `Parameter`. Each file starts with a short
comment that names the definition, draws the input and says which fact is checked.

The files use the printing helpers in `Examples/*_kit.v`. Those helpers only turn
results into strings. The definitions being checked are all in `Spec/`.

| file | definition | what known fact it checks |
|---|---|---|
| `saturate_talg.v` | saturation, type algebra (`Spec/base_saturate.v`, `Spec/base_talg.v`) | free rows for each `a.f`; rows merge exactly when an equation says so; one type-algebra generator per attribute cell and labelled null; a finite loop model with `g.g = g`; without that equation, saturation stops at its step limit |
| `delta_paper.v` | Delta on instances (`Spec/delta_inst.v`) | the paper's Delta example: the result table is (Noether, HR, 100), (Euclid, HR, 150), (Euclid, Admin, 0) |
| `delta_identity.v` | Delta on instances | Delta along the identity returns the instance's tables; sending two entities to one entity copies its rows, and a foreign key sent to the empty path acts as the identity |
| `sigma_merge.v` | Sigma on instances (`Spec/sigma_tables.v`, `Spec/sigma_pres.v`) | Sigma of a span collapsed to one entity is the pushout (2 rows); Sigma along an inclusion adds new rows and fresh labelled nulls freely; Sigma along the identity returns the instance |
| `sigma_amphibians.v` | Sigma on instances | CQL's amphibians example: sizes 2, 5, 4 and 7 animals (9 minus the 2 merged by the path equation) |
| `sigma_refusals.v` | Sigma, divergence guard (`Spec/base_diverge_guard.v`) | an infinite free model is refused, by the guard or, with the guard off, by the step limit |
| `pi_product.v` | Pi on instances (`Spec/pi_inst.v`) | into one entity, Pi is the limit: product 2 * 3 = 6, product with an empty set = 0, empty product = 1, a pullback; Pi along the identity returns the instance |
| `pi_repr.v` | the representable instance y(en) (`Spec/pi_repr.v`) | Yoneda on the employees schema: the rows are the paths out of en modulo the equations; not an entity is refused; the congruence decider refuses universal equations |
| `sd_unit.v` | unit of Sigma -\| Delta (`Spec/sd_unit.v`) | eta sends each generator to its own copy in Delta(Sigma(I)), and each attribute cell to the matching cell |
| `sd_counit.v` | counit of Sigma -\| Delta (`Spec/sd_counit.v`) | epsilon is the fold map from the disjoint union of the copies onto J |
| `transform_id_comp.v` | identity transform and composition (`Spec/base_transform_id_comp.v`) | the images of id and of t;u; id;t = t = t;id; associativity; composition refused on a mismatched middle instance or a missing image |
| `refusals.v` | Delta, saturation | Delta refuses a mapping missing an entity or foreign key image; saturation refuses an undeclared generator or entity, and reports a refusing decider |

## Building

From the repository root, after the main build:

```
for f in Sanity/*.v; do rocq compile -Q . CqlCoq "$f"; done
```

## What these files do not cover

- `transform_id_comp.v` checks the identity and the composite only. That a
  transform respects equations is the business of `Spec/base_transform_check.v`.
- `sigma_amphibians.v` asserts sizes and tables, not each attribute value.
- No Pi example has an attribute value to search for, so the term-size bound of
  that search is never exercised.
- The readable table in `delta_paper.v` goes through the simplification of the
  type algebra (`Spec/base_talg_simplify.v`) as well as Delta. The raw Delta
  table is asserted separately.
