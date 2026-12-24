module

public import BeatLieb.Dim4
public import BeatLieb.Mag.Thm3
public import BeatLieb.Mag.Sanity
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Prints the statements for magnetic fields (`d = 3, 4`) and for `d ≥ 4` without a field, and the axioms behind
them. Run by `check4.sh`. -/

open Lean

section three
open BeatLieb.Mag
#print IsPotential
#print covD
#print AdmissibleMag
#print NA

-- shows that the numbers are real numbers (in particular the exponent `3/2`)
set_option pp.numericTypes true in
#check @theorem1_mag3
end three

section four
open BeatLieb.Dim4
#print AdmissibleOp
#print NOp
#print trp
#print AdmissibleOpC
#print NOpC
#print trpC
set_option pp.numericTypes true
#print Lcl
#print LaptevWeidl
#check @theorem1
#check @theorem2
#check @theorem2_op
#check @theorem2_op_complex
end four

-- `IsPotential`, `covD`, `AdmissibleMag` and `NA` are the same for `d = 3` and `d = 4`
example : @BeatLieb.Dim4.covD = @BeatLieb.Mag.covD := rfl
example : @BeatLieb.Dim4.AdmissibleMag = @BeatLieb.Mag.AdmissibleMag := rfl
example : @BeatLieb.Dim4.NA = @BeatLieb.Mag.NA := rfl

-- the constants, the traces for an eigenbasis, and a test that the statements are not empty
#check BeatLieb.Mag.D4.beta4_bounds
#check BeatLieb.D4.Nd.beta0_bounds
#check BeatLieb.D4.Nd.Lcl_four
#check @BeatLieb.V2.Nd.trp_eq
#check @BeatLieb.V2.Nd.trpC_eq
#check @BeatLieb.Mag.exists_one_le_NA

#print axioms BeatLieb.Mag.theorem1_mag3
#print axioms BeatLieb.Dim4.theorem1
#print axioms BeatLieb.Dim4.theorem2
#print axioms BeatLieb.Dim4.theorem2_op
#print axioms BeatLieb.Dim4.theorem2_op_complex
#print axioms BeatLieb.V2.Nd.trpC_eq
#print axioms BeatLieb.Mag.exists_one_le_NA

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

-- the Lieb–Thirring inequality is an assumption of the theorems for `d ≥ 5` and is proved nowhere:
-- no declaration has it (possibly after some quantifiers) as its conclusion
run_cmd do
  let env ← getEnv
  let lw : List Name := [``BeatLieb.Dim4.LaptevWeidl, ``BeatLieb.V2.Nd.LaptevWeidlAt, ``BeatLieb.V2.Nd.LaptevWeidl]
  let mut bad : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if (`BeatLieb).isPrefixOf env.header.moduleNames[i]! then
      for c in env.header.moduleData[i]!.constNames do
        if let some ci := env.find? c then
          if lw.any ci.type.getForallBody.getAppFn.isConstOf then bad := bad.push c
  logInfo m!"declarations that conclude the inequality of Laptev and Weidl: {bad}"
