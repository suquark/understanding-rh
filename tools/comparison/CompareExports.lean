import Lake.Check.Compare
import Lake.Check.Axioms

open Lean Lake.Check

def rootName := `ResidueGrowth.Grid.via_integer_test

def legal : Array Name := #[`propext, `Quot.sound, `Classical.choice]

-- The primitiveTargets list in Lean 4.35.0, Lake/CLI/Check.lean.
def primitives : Array Name := #[
  `Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.div, `Nat.mod, `Nat.beq, `Nat.ble,
  `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight, `String.ofList, `Char.ofNat,
  `List, `eagerReduce, `Nat, `String, `String.mk, `Char, `optParam, `autoParam, `semiOutParam, `outParam]

def exported (path : String) : IO LeanExport.ExportedEnv := do
  IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)

def main (args : List String) : IO Unit := do
  let [c, s] := args | throw <| IO.userError "Expected two export files"
  let challenge ← exported c
  let solution ← exported s
  IO.println s!"Declarations: question {challenge.constOrder.size}, solution {solution.constOrder.size}"
  let targets := #[rootName] ++ legal
  IO.ofExcept <| compareAt challenge solution targets #[] primitives
  IO.println "Lake.Check.compareAt accepted the statement and its dependencies"
  IO.ofExcept <| checkAxioms solution #[rootName] #[] legal
  IO.println "Lake.Check.checkAxioms accepted the solution"
  let some (.thmInfo entry) := solution.constMap[rootName]? |
    throw <| IO.userError "Missing solution theorem"
  unless entry.type == mkConst `RiemannHypothesis do
    throw <| IO.userError "Expected exactly the unqualified proposition"
  for n in #[`RiemannHypothesis, `riemannZeta] do
    let some (.defnInfo info) := challenge.constMap[n]? | throw <| IO.userError s!"Missing {n}"
    unless solution.constMap[n]? == some (.defnInfo info) do
      throw <| IO.userError s!"Definition mismatch for {n}"
    IO.println s!"Same definition: {n}"
  for (ax, _) in usedAxioms solution do
    IO.println s!"Axiom in export: {ax}"
    unless legal.contains ax do throw <| IO.userError s!"Unexpected axiom: {ax}"
  -- Negative controls. The question is not a proof. An extra premise changes the type.
  match checkAxioms challenge #[rootName] #[] legal with
  | .ok _ => throw <| IO.userError "Question accepted as a proof"
  | .error e =>
    unless e.contains "sorryAx" do throw <| IO.userError e
    IO.println "Negative control: the empty proof in the question was rejected"
  let different := mkForall .anonymous .default (mkConst `True) entry.type
  let control := { solution with constMap := solution.constMap.insert rootName (.thmInfo {entry with type := different}) }
  match compareAt challenge control targets #[] primitives with
  | .ok _ => throw <| IO.userError "Different statement accepted"
  | .error e =>
    unless e.contains "statement" do throw <| IO.userError e
    IO.println "Negative control: a theorem with an extra premise was rejected"
  IO.println s!"Exact conclusion: {rootName} : RiemannHypothesis"
