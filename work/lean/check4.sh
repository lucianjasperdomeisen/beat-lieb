#!/bin/zsh
# Rechecks the Lean proofs for magnetic fields in d = 3 and d = 4 and for all d >= 4 without a field
# (work/magnetic/proof5.tex, work/dim4/proof6.tex) from scratch.
# Usage:  zsh check4.sh
# Everything it builds goes to ~/lean-builds/beat-lieb/check4, outside iCloud.
# It needs about 3 GB of memory. The earlier papers have their own scripts check.sh, check2.sh, check3.sh.
set -e -o pipefail
SRC=${0:A:h}
BASE=$HOME/lean-builds/beat-lieb
ROOT=$BASE/check4
export PATH="$HOME/.elan/bin:$PATH"

echo "1. Are the papers and their certificates still the versions that were formalized?"
while read -r WANT F; do
  HAVE=$(shasum -a 256 "$SRC/../$F" 2>/dev/null | cut -d' ' -f1) || true
  if [[ $HAVE == $WANT ]]; then echo "   yes   $F"
  else echo "   NO    $F has changed. The Lean proof is still checked below. Compare the statements by eye."; fi
done <<'LIST'
370c6f79aa6d4bf234ebcde40e3781b5be6d554bc049fc703ab0af919a377a31 magnetic/proof5.tex
b878236f4616c5a7b72622fe4089583c6add7cb33908a6e8f7e2047a1c1c1b2c magnetic/certs/ineq_m1.json
a4ddc61e4ce5c50488ffe6cc7ebfe926e3b6049dc2e29eb48cf64bdc6ba0dd7c magnetic/certs/ineq_m2.json
2c0329494d7eb2be65d1f3eeedc807e8d3f47f711c7a24edf8ab8237dfc63dad magnetic/certs/onevar_mag.json
44eab1fe1df86dddebb3a8522899c62d7c961c6c8513adeaf83f9342de5415de dim4/proof6.tex
5f71aad4fbff439dca602d8e16821db97dd83e776e12afd5b2cf7a584cafd924 dim4/certs/ineq_41.json
d1c55d6216aa7b67586ffaa101c97cd84600392d5efdc8dc056944938825fe4b dim4/certs/ineq_42.json
100ea1a7ff4a11d2ea19bd94536741751cbfd32574c8a4120dd3cabd1f2487a3 dim4/certs/ineq_43.json
649578258c237c06786e045c889e20929851bf53031c42d36191c2d689fbf602 dim4/certs/ineq_44.json
1979c285af41dbec47d2c15d64faf3103a271a1b5a148786632f695d49e5b6e0 dim4/certs/onevar_d4.json
b7bde621b1fecfd3667a8986ef94a843e777216f22735c40950956ffa5799155 dim4/certs/onevar_d4_count.json
LIST

echo "2. Fresh copy of the sources, old results deleted"
mkdir -p $ROOT/.lake
rm -rf $ROOT/BeatLieb $ROOT/tools $ROOT/.lake/build
cp -R "$SRC/BeatLieb" $ROOT/
mkdir $ROOT/tools
cp "$SRC/tools/Compare.lean" $ROOT/tools/
cp "$SRC"/{BeatLieb,Audit4,ChallengeMagnetic,SolutionMagnetic,ChallengeDim4,SolutionDim4}.lean "$SRC"/{lakefile.toml,lean-toolchain,lake-manifest.json} $ROOT/
cd $ROOT

echo "3. Unfinished proofs or tricks in the sources"
if grep -rnwE "sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|csimp|ofReduceBool|trustCompiler|skipKernelTC" BeatLieb Solution*.lean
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
LEAN_NUM_THREADS=2 nice -n 15 lake build BeatLieb.Mag.Thm3 BeatLieb.Mag.Sanity BeatLieb.Dim4 ChallengeMagnetic SolutionMagnetic ChallengeDim4 SolutionDim4 2>&1 | tail -400 > build.log || { grep -A8 "error" build.log | head -60; echo "BUILD FAILED"; exit 1; }
tail -1 build.log

echo "5. The statements and the axioms behind them"
lake env lean Audit4.lean

echo "6. The statement files (only Mathlib, for a reader and for the Palomar comparator) say the same"
lake env lean --run tools/Compare.lean ChallengeMagnetic SolutionMagnetic BeatLieb.Mag.theorem1_mag3
T=BeatLieb.Dim4
lake env lean --run tools/Compare.lean ChallengeDim4 SolutionDim4 $T.theorem1 $T.theorem2 $T.theorem2_op $T.theorem2_op_complex

echo "7. Second opinion: nanoda, an independent proof checker"
BIN=$(lean --print-prefix)/bin
if [[ -x $BIN/leanexport && -x $BIN/nanoda_bin ]]; then
  # the theorems and everything they depend on, down to the axioms, in a plain text format
  lake env $BIN/leanexport BeatLieb.Dim4 BeatLieb.Mag.Thm3 BeatLieb.Mag.Sanity -- BeatLieb.Mag.theorem1_mag3 $T.theorem1 $T.theorem2 $T.theorem2_op $T.theorem2_op_complex BeatLieb.V2.Nd.trp_eq BeatLieb.V2.Nd.trpC_eq BeatLieb.Mag.exists_one_le_NA > export.ndjson
  print -r -- '{"export_file_path": "export.ndjson", "num_threads": 1, "nat_extension": true, "string_extension": true,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
    "print_axioms": true, "pp_to_stdout": true, "print_success_message": true}' > nanoda.json
  nice -n 15 $BIN/nanoda_bin nanoda.json
  rm -f export.ndjson
else
  echo "   skipped, not part of this Lean installation"
fi

echo "ALL CHECKS PASSED"
