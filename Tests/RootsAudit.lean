import RH.RampMainSingle
import RH.RampWitness
import Lean.Util.FoldConsts

open OAI.NumberTheory.ExtendedRiemannHypothesis

#check RampSingleBand.from_binary_tables
#check RampSingleBand.checked
#check Disk.Binary.shifted_prime_bins
#check Disk.Binary.ordinary_prime_bins
#print axioms RampSingleBand.from_binary_tables
#print axioms RampSingleBand.checked
#print axioms Disk.Binary.shifted_prime_bins
#print axioms Disk.Binary.ordinary_prime_bins

open Lean in
set_option maxHeartbeats 160000000 in
run_cmd do
  let env ← getEnv
  let uses := env.header.moduleNames.filter fun m => m.toString.contains "PowerSeries"
  logInfo m!"Modules containing PowerSeries in their names in the complete import graph: {uses.size}"
  for m in uses do logInfo m!" {m}"
  let names := [``RampSingleBand.from_binary_tables,``RampSingleBand.checked,
                ``Disk.Binary.shifted_prime_bins,``Disk.Binary.ordinary_prime_bins]
  let mandatory := [``RampSingleBand.checked_at, ``RampTags.direct_background,
    ``Bose.Paper.finite_lower, ``Bose.Paper.finite_upper, ``Bose.Paper.finite_free,
    ``Score.Box.system_price, ``PowerProjection.read_dvd,
    ``PowerProjection.read_shift,
    ``PowerProjection.read_payable,
    ``PowerProjection.shifted_payable,
    ``PowerProjection.power_eq,
    ``PowerProjection.row_eq,
    ``PowerProjection.power_both,
    ``PowerProjection.row_both,
    ``PowerProjection.undo,
    ``PowerProjection.J_zero,
    ``Score.Pays.rename, ``Signal.atLabel, ``Bose.graded, ``Bose.fire_increment,
    ``Bose.shift_table, ``Slices.collectRight, ``UniformDigits.BinomialRead.Columns.compare,
    ``UniformDigits.BinomialRead.high_list, ``UniformDigits.BinomialRead.low_list,
    ``UniformDigits.BinaryMesh.nearby, ``UniformDigits.BinarySquare.Grid.horizontal,
    ``UniformDigits.Whole.width_difference, ``UniformDigits.BinaryBound.subset_bounds]
  let mut combined : NameSet := {}
  for n in names do
    let mut count : Nat := 0
    let mut seen : NameSet := {}
    let mut todo := #[n]
    while !todo.isEmpty do
      let curr := todo.back!
      todo := todo.pop
      if seen.contains curr then continue
      if curr == `sorryAx || (`PowerSeries).isPrefixOf curr || (`MvPowerSeries).isPrefixOf curr then
        throwError "unexpected dependency {curr} in {n}"
      if n != ``RampSingleBand.from_binary_tables &&
        (curr == ``RampSingleBand.from_binary_tables || curr == `RiemannHypothesis) then
        throwError "unexpected RH dependency in {n}"
      seen := seen.insert curr
      let some idx := env.getModuleIdxFor? curr | continue
      let owner := env.header.moduleNames[idx.toNat]!
      unless (`RH).isPrefixOf owner do continue
      combined := combined.insert curr
      count := count + 1
      let some d := env.find? curr | throwError "missing {curr}"
      let mut ds := d.type.getUsedConstantsAsSet
      match d with
      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
        let some b := d.value? (allowOpaque := true) | throwError "no proof {curr}"
        ds := ds.union b.getUsedConstantsAsSet
      | _ => _root_.Pure.pure ()
      for dep in ds do
        unless seen.contains dep do todo := todo.push dep
    for dep in seen.toList do
      if (`OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Rot).isPrefixOf dep ||
         (`OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Cycles).isPrefixOf dep then
        throwError "obsolete divisibility proof {dep} reached by {n}"
    let missing := mandatory.filter fun dep => !seen.contains dep
    if !missing.isEmpty then throwError "{n} omits {missing}"
    let some decl := env.find? n | throwError "missing origin {n}"
    logInfo m!"{n} reaches all {mandatory.length} specified declarations"
    logInfo m!"CHECK {n} {count} {decl.type.hash} {(decl.value? (allowOpaque := true)).get!.hash}"
  logInfo m!"COMBINED {combined.size}"
