import RH.RampMainSingle
import RH.RampWitness
import Lean.Util.FoldConsts
import Lean.Elab.Command

open Lean

example : RiemannHypothesis := RampSingleBand.from_binary_tables
example : Disk.Binary.IntegerCriterion := RampSingleBand.checked

#print axioms UniformDigits.BinarySquare.Scheme.difference
#print axioms UniformDigits.BinarySquare.Profile.output_strict
#print axioms UniformDigits.BinarySquare.Sources.left_above
#print axioms UniformDigits.BinarySquare.Scheme.paired
#print axioms UniformDigits.Whole.selected_reads
#print axioms UniformDigits.Whole.raw_more_cert
#print axioms RampSingleBand.from_binary_tables
#print axioms RampSingleBand.checked
#print axioms Disk.Binary.shifted_prime_bins
#print axioms Disk.Binary.ordinary_prime_bins

/- Follow all local proof bodies and types, including the two paths
from the integer criterion to rational interval witnesses. -/
set_option maxHeartbeats 47000000 in
run_cmd do
  let env ← getEnv
  for name in [`UniformDigits.BinarySquare.Sources.bits,`UniformDigits.BinarySquare.Scheme.first_error,
      `UniformDigits.BinarySquare.Scheme.second_error,`UniformDigits.BinarySquare.Scheme.square_gap,
      `UniformDigits.BinarySquare.Scheme.square_identity,`UniformDigits.BinarySquare.Scheme.recovery,
      `UniformDigits.BinarySquare.Cut.formal,`UniformDigits.BinarySquare.Movement.boost,
      `UniformDigits.BinarySquare.Profile.close_boost] do
    if env.contains name then throwError "former declaration {name} is present"
  let mut joint : NameSet := {}
  for root in #[``RampSingleBand.from_binary_tables, ``RampSingleBand.checked_at, ``Disk.Binary.ordinary_prime_bins,``Disk.Binary.shifted_prime_bins] do
    let mut todo := #[root]
    let mut seen : NameSet := {}
    let mut nodes : NameSet := {}
    let mut modules : NameSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some ix := env.getModuleIdxFor? n then
        let owner := env.header.moduleNames[ix.toNat]!
        unless (`RH).isPrefixOf owner do continue
        modules := modules.insert owner
      let some d := env.find? n | throwError "unknown {n}"
      if d.isPartial || d.isUnsafe then throwError "unsafe dependency {n}"
      nodes := nodes.insert n
      joint := joint.insert n
      let mut deps := d.type.getUsedConstantsAsSet
      match d with
      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
        let some b := d.value? (allowOpaque := true) | throwError "no body {n}"
        deps := deps.union b.getUsedConstantsAsSet
      | _ => _root_.Pure.pure ()
      for dep in deps do
        unless seen.contains dep do todo := todo.push dep
    for forbidden in [`sorryAx, `UniformDigits.BinarySquare.Profile.convex,
        `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis] do
      if seen.contains forbidden then throwError "forbidden dependency {forbidden}"
    if root != ``RampSingleBand.from_binary_tables && (seen.contains `RiemannHypothesis || seen.contains ``RampSingleBand.from_binary_tables) then
      throwError "uses RH {root}"
    for need in #[`RampSingleBand.checked_at,
        `UniformDigits.Whole.from_bits,
        `UniformDigits.Whole.step,
        `UniformDigits.Whole.raw_more_cert,
        `UniformDigits.Whole.RawDepth.tables,
        `UniformDigits.BinaryDepth.Slice.ofGeometry,
        `UniformDigits.Whole.selected_reads,
        `UniformDigits.BinaryDepth.Tables.selected_eq,
        `UniformDigits.BinaryDepth.Fans.target,
        `UniformDigits.BinarySquare.Scheme.paired,
        `UniformDigits.BinarySquare.Fan.as_product,
        `UniformDigits.BinarySquare.Sources.permuted_sq,
        `UniformDigits.BinarySquare.Profile.error_product,
        `UniformDigits.BinarySquare.Profile.close_good,
        `UniformDigits.BinarySquare.Sources.baseline,
        `UniformDigits.BinarySquare.Sources.inverse_low,
        `UniformDigits.BinarySquare.Cut.star_gap,
        `UniformDigits.BinarySquare.Movement.good,
        `UniformDigits.BinarySquare.Scheme.difference,
        `UniformDigits.BinarySquare.Profile.output_strict,
        `UniformDigits.BinarySquare.Sources.left_above,
        `UniformDigits.BinaryAccount.strip_loss,
        `UniformDigits.Whole.Endpoint.at_one,
        `UniformDigits.Whole.append_bit,
        `UniformDigits.Whole.corrected_term, `UniformDigits.Whole.digit_cut,
        `UniformDigits.Whole.bit_of_total, `UniformDigits.Whole.actual_word,
        `UniformDigits.Whole.adjustment_free, `UniformDigits.Whole.read_all] do
      unless nodes.contains need do throwError "Not reached: {root} {need}"
    for dropped in #[`UniformDigits.Whole.radix, `UniformDigits.Whole.write_update,
        `UniformDigits.Whole.actual_bit, `UniformDigits.Whole.complete,
        `UniformDigits.Whole.complete_paper, `UniformDigits.BinarySquare.Scheme.good,
        `UniformDigits.BinarySquare.Scheme.nonnegative_strict,
        `UniformDigits.BinarySquare.Scheme.strictdepth,
        `UniformDigits.BinarySquare.Profile.improved_le,
        `UniformDigits.BinarySquare.Sources.a_above,
        `UniformDigits.BinarySquare.Scheme.strict_depth,
        `UniformDigits.BinarySquare.Profile.base_strict] do
      if env.contains dropped then throwError "Still present: {dropped}"
    logInfo m!"{root}, {nodes.toList.length} project declarations in {modules.toList.length} modules, checked required/dropped declarations"
  logInfo m!"joint {joint.toList.length}"

#print axioms RampSingleBand.checked_at
#check RampSingleBand.from_binary_tables
