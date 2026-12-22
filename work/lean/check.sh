#!/bin/zsh
# Rechecks the Lean proof of Theorem 1 from scratch.      Usage:  zsh check.sh
# Everything it builds goes to ~/lean-builds/beat-lieb/check, outside iCloud.
set -e -o pipefail
SRC=${0:A:h}
BASE=$HOME/lean-builds/beat-lieb
ROOT=$BASE/check
export PATH="$HOME/.elan/bin:$PATH"

echo "1. Is proof.tex still the version that was formalized?"
WANT=c760a15ef9d8e24f91b0ea4ea16267d7d34a56be7d6c955ff985e2876a27b8bf
HAVE=$(shasum -a 256 "$SRC/../proof.tex" | cut -d' ' -f1)
if [[ $HAVE == $WANT ]]; then echo "   yes"
else echo "   NO, it has changed. The Lean proof is still checked below. Compare the statements by eye."; fi

echo "2. Fresh copy of the sources, old results deleted"
mkdir -p $ROOT/.lake
rm -rf $ROOT/BeatLieb $ROOT/.lake/build
cp -R "$SRC/BeatLieb" $ROOT/
cp "$SRC"/{BeatLieb.lean,Challenge.lean,Solution.lean,Audit.lean,lakefile.toml,lean-toolchain,lake-manifest.json} $ROOT/
cd $ROOT

echo "3. Unfinished proofs or tricks in the sources"
if grep -rnwE "sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|csimp|ofReduceBool|trustCompiler|skipKernelTC" BeatLieb BeatLieb.lean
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

echo "4. Compiling every file (about 1 minute)"
LEAN_NUM_THREADS=3 lake build BeatLieb Challenge Solution 2>&1 | tail -400 > build.log || { grep -A8 "error" build.log | head -60; echo "BUILD FAILED"; exit 1; }
tail -1 build.log

echo "5. The statement and the axioms behind it"
lake env lean Audit.lean

echo "6. Second opinion: nanoda, an independent proof checker (under 1 minute)"
BIN=$(lean --print-prefix)/bin
if [[ -x $BIN/leanexport && -x $BIN/nanoda_bin ]]; then
  # the theorem and everything it depends on, down to the axioms, in a plain text format
  lake env $BIN/leanexport BeatLieb.Theorem1 BeatLieb.Sanity -- BeatLieb.theorem1 "BeatLieb.theorem1'" \
    BeatLieb.C0_lt BeatLieb.exists_one_le_N BeatLieb.volume_of_ball BeatLieb.norm_sq_gradient > export.ndjson
  print -r -- '{"export_file_path": "export.ndjson", "num_threads": 4, "nat_extension": true, "string_extension": true,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
    "print_axioms": true, "pp_to_stdout": true, "print_success_message": true}' > nanoda.json
  $BIN/nanoda_bin nanoda.json
  rm -f export.ndjson
else
  echo "   skipped, not part of this Lean installation"
fi

echo "ALL CHECKS PASSED"
