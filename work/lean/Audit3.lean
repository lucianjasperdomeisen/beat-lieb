module

public import BeatLieb.Nd.Theorem1
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Prints the statements for all dimensions and the axioms behind them. Run by `check3.sh`. -/

open Lean BeatLieb.V2.Nd

#print Admissible
#print N
#print AdmissibleOp
#print NOp
#print trp

section
-- shows that the numbers are real numbers (in particular the exponents)
set_option pp.numericTypes true
#print Lcl
#print beta
#print LaptevWeidl
#check @theorem1a
#check @theorem1b
#check @theorem1a_three
#check @theorem1b_three
#check @theorem2
end

#check @trp_eq
#check beta_bounds
#check @Lcl_zero

#print axioms theorem1a
#print axioms theorem1b
#print axioms theorem1a_three
#print axioms theorem1b_three
#print axioms theorem2
#print axioms trp_eq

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

-- the Lieb–Thirring inequality is an assumption of `theorem1a` and `theorem1b` and is proved nowhere:
-- no declaration has it (possibly after some quantifiers) as its conclusion
run_cmd do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if (`BeatLieb).isPrefixOf env.header.moduleNames[i]! then
      for c in env.header.moduleData[i]!.constNames do
        if let some ci := env.find? c then
          if ci.type.getForallBody.getAppFn.isConstOf ``LaptevWeidl then bad := bad.push c
  logInfo m!"declarations that conclude `LaptevWeidl`: {bad}"
