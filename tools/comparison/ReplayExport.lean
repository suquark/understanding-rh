import Lean4Lean.Replay
import LeanExport.Parse

open Lean

/-- Use the Lean4Lean kernel whose primitives match the Lean version of the proof. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected one Lean export file")
  let solution ← IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)
  let root := Name.str (Name.str (Name.str .anonymous "ResidueGrowth") "Grid") "via_integer_test"
  let target := Name.str .anonymous "RiemannHypothesis"
  for (n, ci) in solution.constMap do
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Not a total safe declaration: {n}"
  let ctx : Lean4Lean.Replay.Context := { newConstants := solution.constMap, checkQuot := true }
  let (n, env) ← Lean4Lean.Replay.replay ctx (.empty `CheckExport (stage₁ := false))
  let some (.thmInfo th) := env.constants.find? root
    | throw (IO.userError "Missing result of the kernel replay")
  unless th.type == mkConst target do throw (IO.userError "Unexpected type of the result")
  for name in solution.constMap.keys do
    unless env.contains name do throw (IO.userError s!"Absent after replay: {name}")
  IO.println s!"Lean4Lean replayed {n} declarations, including all {solution.constMap.size} exported constants"
  IO.println s!"Accepted {root} : {target}"
