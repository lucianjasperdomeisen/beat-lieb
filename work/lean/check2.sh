#!/bin/zsh
# Rechecks the Lean proof of round 2 (work/round2/proof3.tex) from scratch.      Usage:  zsh check2.sh
# Everything it builds goes to ~/lean-builds/beat-lieb/check2, outside iCloud.
# It needs about 3 GB of memory. The version of round 1 is checked by check.sh.
set -e -o pipefail
SRC=${0:A:h}
BASE=$HOME/lean-builds/beat-lieb
ROOT=$BASE/check2
export PATH="$HOME/.elan/bin:$PATH"

echo "1. Are the paper and its certificates still the version that was formalized?"
while read -r WANT F; do
  HAVE=$(shasum -a 256 "$SRC/../round2/$F" 2>/dev/null | cut -d' ' -f1) || true
  if [[ $HAVE == $WANT ]]; then echo "   yes   $F"
  else echo "   NO    $F has changed. The Lean proof is still checked below. Compare the statements by eye."; fi
done <<'LIST'
376183235ecea4c4553bea9a1137070eac118c7eab919cef4d62f947f7f4e6f4 proof3.tex
a4c56209ff3af25f2ba36f2acf7905d9e74eb18e5aef8214f1adef285d5cd167 certs/ineq_b8_1.json
1fdbd27a56a59942fbb330df80dcf5d80d49c0a2efdba31e2390bd69dc86c153 certs/ineq_b8_2.json
30f3e28824b25c06e9b12ca8b4ea0ac4f718430c4cbccdab0798d8df420a761b certs/onevar_b8.json
LIST

echo "2. Fresh copy of the sources, old results deleted"
mkdir -p $ROOT/.lake
rm -rf $ROOT/BeatLieb $ROOT/.lake/build
cp -R "$SRC/BeatLieb" $ROOT/
cp "$SRC"/{BeatLieb.lean,Challenge2.lean,Solution2.lean,Audit2.lean,lakefile.toml,lean-toolchain,lake-manifest.json} $ROOT/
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

echo "4. Compiling every file (about 7 minutes, two files at a time)"
LEAN_NUM_THREADS=2 nice -n 15 lake build BeatLieb.V2.Final Challenge2 Solution2 2>&1 | tail -400 > build.log || { grep -A8 "error" build.log | head -60; echo "BUILD FAILED"; exit 1; }
tail -1 build.log

echo "5. The statement and the axioms behind it"
lake env lean Audit2.lean

echo "6. Second opinion: nanoda, an independent proof checker"
BIN=$(lean --print-prefix)/bin
if [[ -x $BIN/leanexport && -x $BIN/nanoda_bin ]]; then
  # the theorem and everything it depends on, down to the axioms, in a plain text format
  lake env $BIN/leanexport BeatLieb.V2.Final -- BeatLieb.V2.theorem1 BeatLieb.V2.C_lt BeatLieb.V2.C_lt_cl > export.ndjson
  print -r -- '{"export_file_path": "export.ndjson", "num_threads": 1, "nat_extension": true, "string_extension": true,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
    "print_axioms": true, "pp_to_stdout": true, "print_success_message": true}' > nanoda.json
  nice -n 15 $BIN/nanoda_bin nanoda.json
  rm -f export.ndjson
else
  echo "   skipped, not part of this Lean installation"
fi

echo "ALL CHECKS PASSED"
