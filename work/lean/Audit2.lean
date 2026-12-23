module

public import BeatLieb.V2.Final
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Prints the statement of round 2 and the axioms behind it. Run by `check2.sh`. -/

open Lean

#print BeatLieb.Admissible
#print BeatLieb.N

section
-- shows that the numbers are real numbers (in particular the exponent `3/2`)
set_option pp.numericTypes true
#check @BeatLieb.V2.theorem1
end

#check BeatLieb.V2.C_lt
#check BeatLieb.V2.C_lt_cl

#print axioms BeatLieb.V2.theorem1
#print axioms BeatLieb.V2.C_lt
#print axioms BeatLieb.V2.C_lt_cl

/-- the three standard axioms of Lean -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

-- every definition and theorem of this project uses at most the three standard axioms
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if (`BeatLieb).isPrefixOf env.header.moduleNames[i]! then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        let ax ← collectAxioms c
        unless ax.all (allowed.contains ·) do bad := bad.push c
  if bad.isEmpty && 0 < n then
    logInfo m!"AXIOM CHECK PASSED: all {n} declarations use only {allowed}"
  else
    logError m!"AXIOM CHECK FAILED ({n} declarations): {bad}"
