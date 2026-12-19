import RH.Supplement.Certificates.SheetAccess
import RH.Supplement.Certificates.SheetAll
import RH.Supplement.Certificates.SheetUnpack
import RH.Supplement.Extension.PrefixScale
import RH.Supplement.Extension.PrefixWindow
import RH.IntegerTest.FiniteCriterion
import RH.Theorem
import RH.Supplement.Length.LcmCheck
import RH.Supplement.LowDigits.LowReport
import RH.Supplement.Mertens.GrowthReceipt
import RH.Supplement.PrimeOrder.OrderedActual
import RH.Supplement.PrimeOrder.OrderedClock
import RH.Supplement.PrimeOrder.OrderedQueue
import RH.Supplement.Residues.LiftDilation
import RH.Supplement.Residues.LiftLock
import RH.Supplement.Residues.LiftMatrix
import RH.Supplement.Residues.LiftProduct
import RH.Supplement.Residues.LiftWidth
import RH.Supplement.Rows.CaseList
import RH.Supplement.Rows.CellData
import RH.Supplement.Rows.Joined
import RH.Supplement.Rows.QueryRow
import RH.Supplement.Rows.RowProposal
import RH.Supplement.Rows.RowShare
import RH.Supplement.Rows.UpperQuote
import RH.Supplement.Sectors.WireJoint
import RH.Supplement.Sectors.WireReady
import RH.Supplement.Tables.FirmList
import RH.Supplement.Tables.IceMotion
import RH.Supplement.Tables.IceMotionCash
import RH.Supplement.Tables.IceSelect
import RH.Supplement.Tables.IceSelected
import Lean.Compiler.IR.EmitUtil

/-! Read the published interfaces at verification time. No value from this
module is imported by an arithmetic or analytic proof. A failed entry causes
the command to fail, even when all other entry points have compiled. -/
open Lean
namespace Verification.Runtime

private def table (file : String) (header : List String) : IO (Array (List String)) := do
  let rows ← IO.FS.lines ("inventory/" ++ file ++ ".tsv")
  unless rows[0]? == some (String.intercalate "\t" header) do
    throw <| IO.userError s!"bad header in {file}"
  let mut out := #[]
  for line in rows[1:] do
    let fields := line.splitOn "\t"
    unless fields.length == header.length do
      throw <| IO.userError s!"bad record in {file}: {line}"
    out := out.push fields
  return out

set_option maxHeartbeats 12000000 in
run_cmd do
  -- Each row now takes the upper estimate directly from local comparisons.
  -- Pin the four full Lean types on this toolchain.
  -- The first three types use the array obtained by mapping integers into K.
  -- SectorChildren.integer_coeff gives its coefficients for the integer test.
  for (name,expected) in [(``Certified.RationalRead.LocalBound.FiniteDemand.edge,1686523618),
      (``Certified.RationalRead.LocalBound.FiniteDemand.direct_hot,2692425063),
      (``Certified.RationalRead.LocalBound.FiniteDemand.cold_complete,2072358217),
      (``OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness.recover_one,2482038205)] do
    let ci ← getConstInfo name
    unless ci.type.hash == expected do
      throwError "changed price bound at {name} (type hash {ci.type.hash})"
  let env ← getEnv
  let extra ← table "roots" ["module","name","group","purpose"]
  let entry ← table "programs" ["module","name","group","purpose"]
  let allowed ← table "externals" ["name"]
  unless extra.size == 48 && entry.size == 64 do
    throwError "incomplete program inventory"
  -- Preserve the number component of private Lean names. Compare printed
  -- names only when indexing the inventory, and keep the original Name for IR.
  let mut sought : Std.HashMap String String := {}
  for row in extra ++ entry do
    let m := row[0]!
    let n := row[1]!
    if sought.contains n then throwError "duplicate entry {n}"
    sought := sought.insert n m
  let mut found : Std.HashMap String Name := {}
  for h : i in [:env.header.modules.size] do
    let mod := env.header.modules[i].module.toString
    if !mod.startsWith "RH." then continue
    for decl in env.header.moduleData[i]!.constants do
      let txt := decl.name.toString
      if sought[txt]? == some mod then
        found := found.insert txt decl.name
  for row in extra ++ entry do
    unless found.contains row[1]! do
      throwError "missing declared entry {row[1]!} in {row[0]!}"
  let mut todo : Array Name := #[]
  let mut seen : NameSet := {}
  for row in entry do
    let some n := found[row[1]!]? | throwError "missing program {row[1]!}"
    unless seen.contains n do
      seen := seen.insert n
      todo := todo.push n
  let mut i : Nat := 0
  let mut external : Nat := 0
  while i < todo.size do
    let n := todo[i]!
    i := i+1
    if (`Classical).isPrefixOf n || (`Real).isPrefixOf n then
      throwError "non-numerical reference {n}"
    let some d := IR.findEnvDecl env n | throwError "no executable code for {n}"
    match d with
    | .extern .. =>
      unless allowed.any (fun r => r[0]! == n.toString) do
        throwError "unknown external {n}"
      external := external + 1
    | _ => pure ()
    for m in IR.collectUsedDecls env [d] do
      unless seen.contains m do
        seen := seen.insert m
        todo := todo.push m
  logInfo m!"Programs {entry.size}, registered roots {extra.size}, IR closure {todo.size}, externals {external}"

end Verification.Runtime
