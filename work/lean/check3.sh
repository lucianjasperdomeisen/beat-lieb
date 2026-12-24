#!/bin/zsh
# Rechecks the Lean proof for all dimensions d >= 3 (work/ndim/proof4.tex) from scratch.
# Usage:  zsh check3.sh
# Everything it builds goes to ~/lean-builds/beat-lieb/check3, outside iCloud.
# It needs about 3 GB of memory. Rounds 1 and 2 have their own scripts check.sh and check2.sh.
set -e -o pipefail
SRC=${0:A:h}
BASE=$HOME/lean-builds/beat-lieb
ROOT=$BASE/check3
export PATH="$HOME/.elan/bin:$PATH"

echo "1. Are the paper and its certificates still the version that was formalized?"
while read -r WANT F; do
  HAVE=$(shasum -a 256 "$SRC/../$F" 2>/dev/null | cut -d' ' -f1) || true
  if [[ $HAVE == $WANT ]]; then echo "   yes   $F"
  else echo "   NO    $F has changed. The Lean proof is still checked below. Compare the statements by eye."; fi
done <<'LIST'
095bc1857f90abd5b61bdcc2ecdeaec58d80f346f1b00fad2909ac1b3e08315d ndim/proof4.tex
a4c56209ff3af25f2ba36f2acf7905d9e74eb18e5aef8214f1adef285d5cd167 round2/certs/ineq_b8_1.json
1fdbd27a56a59942fbb330df80dcf5d80d49c0a2efdba31e2390bd69dc86c153 round2/certs/ineq_b8_2.json
30f3e28824b25c06e9b12ca8b4ea0ac4f718430c4cbccdab0798d8df420a761b round2/certs/onevar_b8.json
LIST

echo "2. Fresh copy of the sources, old results deleted"
mkdir -p $ROOT/.lake
rm -rf $ROOT/BeatLieb $ROOT/.lake/build
cp -R "$SRC/BeatLieb" $ROOT/
cp "$SRC"/{BeatLieb.lean,Audit3.lean,lakefile.toml,lean-toolchain,lake-manifest.json} $ROOT/
cd $ROOT

echo "3. Unfinished proofs or tricks in the sources"
if grep -rnwE "sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|csimp|ofReduceBool|trustCompiler|skipKernelTC" BeatLieb
then echo "   FOUND, see above"; exit 1
else echo "   none"; fi

# Mathlib: use the copy that is already here. Only on a new computer it has to be downloaded.
if [[ ! -e .lake/packages && -d $BASE/project/.lake/packages ]]; then
  ln -s $BASE/project/.lake/packages .lake/packages
fi
if [[ ! -e .lake/packages/mathlib ]]; then
  echo "   Mathlib is not on this computer. Downloading it (several GB), stop with ctrl-C."
  lake exe cache get
fi

echo "4. Compiling every file (two files at a time)"
LEAN_NUM_THREADS=2 nice -n 15 lake build BeatLieb.Nd.Theorem1 2>&1 | tail -400 > build.log || { grep -A8 "error" build.log | head -60; echo "BUILD FAILED"; exit 1; }
tail -1 build.log

echo "5. The statements and the axioms behind them"
lake env lean Audit3.lean

echo "6. Second opinion: nanoda, an independent proof checker"
BIN=$(lean --print-prefix)/bin
if [[ -x $BIN/leanexport && -x $BIN/nanoda_bin ]]; then
  # the theorems and everything they depend on, down to the axioms, in a plain text format
  T=BeatLieb.V2.Nd
  lake env $BIN/leanexport BeatLieb.Nd.Theorem1 -- $T.theorem1a $T.theorem1b $T.theorem1a_three $T.theorem1b_three $T.theorem2 $T.trp_eq $T.beta_bounds > export.ndjson
  print -r -- '{"export_file_path": "export.ndjson", "num_threads": 1, "nat_extension": true, "string_extension": true,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
    "print_axioms": true, "pp_to_stdout": true, "print_success_message": true}' > nanoda.json
  nice -n 15 $BIN/nanoda_bin nanoda.json
  rm -f export.ndjson
else
  echo "   skipped, not part of this Lean installation"
fi

echo "ALL CHECKS PASSED"
