module

public import Lean

/-!
Compares the statements in a challenge file with the theorems that are proved.

    lake env lean --run tools/Compare.lean CHALLENGE SOLUTION THEOREM ...

Both modules are loaded separately. The theorems must have the same type in both, and every definition that the
statements use, directly or through other definitions of the challenge file, must have the same type and the same
value in both.
-/

open Lean

def load (m : Name) : IO Environment := do
  let sys ← findSysroot
  initSearchPath sys (← addSearchPathFromEnv [])
  importModules #[{ module := m }] {} (trustLevel := 0) (loadExts := false) (level := .private)

def modOf (e : Environment) (n : Name) : Name :=
  match e.getModuleIdxFor? n with
  | some i => e.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- type, and value for definitions -/
def same (a b : ConstantInfo) (isMain : Bool) : Bool :=
  a.levelParams.length == b.levelParams.length &&
  a.type == b.type.instantiateLevelParams b.levelParams (a.levelParams.map mkLevelParam) &&
  (isMain || match a, b with
    | .defnInfo x, .defnInfo y =>
      x.value == y.value.instantiateLevelParams b.levelParams (a.levelParams.map mkLevelParam)
    | .thmInfo _, .thmInfo _ => true
    | .inductInfo x, .inductInfo y => x.ctors == y.ctors && x.numParams == y.numParams && x.numIndices == y.numIndices
    | .ctorInfo x, .ctorInfo y => x.numFields == y.numFields && x.cidx == y.cidx
    | .recInfo x, .recInfo y => x.rules.length == y.rules.length
    | .opaqueInfo x, .opaqueInfo y => x.value == y.value
    | _, _ => false)

public def main (args : List String) : IO UInt32 := do
  let (c :: s :: ts) := args.map String.toName | throw (.userError "usage: CHALLENGE SOLUTION THEOREM ...")
  let e ← load c
  let f ← load s
  let mut todo := ts
  let mut done : NameSet := {}
  let mut own : Array Name := #[]
  let mut ok := true
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if done.contains n then continue
    done := done.insert n
    let some a := e.find? n | IO.println s!"NOT IN {c}: {n}"; ok := false; continue
    let some b := f.find? n | IO.println s!"NOT IN {s}: {n}"; ok := false; continue
    if modOf e n != c then
      -- a notion of Lean or Mathlib: it has to come from the same file in both
      unless modOf e n == modOf f n do IO.println s!"DIFFERENT SOURCE: {n}"; ok := false
      continue
    own := own.push n
    unless same a b (ts.contains n) do IO.println s!"DIFFERENT: {n}"; ok := false
    todo := a.type.getUsedConstants.toList ++ todo
    unless ts.contains n do
      if let some v := a.value? then todo := v.getUsedConstants.toList ++ todo
      if let .inductInfo x := a then todo := x.ctors ++ todo
  IO.println s!"{if ok then "same" else "NOT THE SAME"}: {own.toList}"
  return if ok then 0 else 1
