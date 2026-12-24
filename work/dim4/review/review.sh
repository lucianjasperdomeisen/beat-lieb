#!/bin/sh
# Second check of ../../magnetic/proof5.tex and ../proof6.tex with programs that share no code with verify3.py.
#   sh review.sh [PYTHON]      PYTHON needs numpy and python-flint, a C++ compiler is also needed.  One process, little memory.
set -e
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); W=$(cd "$HERE/../.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cp "$HERE"/*.py "$HERE"/*.cpp "$T"; cd "$T"; c++ -O2 -std=c++17 -o ff ff.cpp; c++ -O2 -std=c++17 -o op op.cpp
D4="$W/dim4/certs/ineq_41.json|$W/dim4/certs/ineq_42.json|$W/dim4/certs/ineq_43.json|$W/dim4/certs/ineq_44.json"; D3="$W/magnetic/certs/ineq_m1.json|$W/magnetic/certs/ineq_m2.json"
ident() { "$PY" -B ffprep.py "$1" "$2" "$4" > in.txt; printf '%s  ' "$(basename "$1")"; ./ff "$2" "$3" 1 < in.txt; }
echo "1. The identities q(Theta) r = Q + sum lambda G + Omega f, modulo primes, with random matrices"
OLD=$IFS; IFS='|'; for f in $D4; do ident "$f" 536870909 8 "{}"; ident "$f" 536870879 9 "{}"; done; for f in $D3; do ident "$f" 536870909 8 "{'M3':'1/2'}"; ident "$f" 536870879 8 "{'M3':'1/2'}"; done
echo "2. Damaged certificates must be rejected"; "$PY" -B control.py "$W/dim4/certs/ineq_41.json"
echo "3. Conditions (i)-(v) of the certificates, positivity with ball arithmetic"; "$PY" -B cond.py $D4 $D3; IFS=$OLD
echo "4. The inequalities of one variable, ball arithmetic"; "$PY" -B onevar.py "$W"
echo "5. The analysis in d = 4: q(theta) R from the closed formula and from the squares (floating point)"; "$PY" -B op4.py "$W" 2 .5 .25 .25 22 11 6 0
echo "REVIEW: ALL CHECKS FINISHED"
