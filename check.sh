#!/bin/sh
# Build everything MainTheorems.v needs, then check that every main theorem
# is closed (rests on no axiom). Run from the top of the repository.
set -e
{ echo "-Q . CqlCoq"; find * -name '*.v' | sort; } > _CoqProject.all
rocq makefile -f _CoqProject.all -o Makefile
# First everything MainTheorems.v depends on, then MainTheorems.v alone,
# so that main-theorems.log holds the output of that one file only.
make -j"${JOBS:-4}" MainTheorems.vo > build.log 2>&1 || { tail -20 build.log; exit 1; }
rm -f MainTheorems.vo MainTheorems.glob
make MainTheorems.vo > main-theorems.log 2>&1 || { tail -20 main-theorems.log; exit 1; }
want=$(grep -c '^Theorem main_' MainTheorems.v)
closed=$(grep -c 'Closed under the global context' main-theorems.log || true)
if grep -q '^Axioms:' main-theorems.log; then echo "FAIL: a main theorem rests on an axiom"; exit 1; fi
if [ "$closed" -ne "$want" ]; then echo "FAIL: $closed of $want main theorems reported closed"; exit 1; fi
echo "OK: $want main theorems, all closed under the global context"
