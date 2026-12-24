import RH.Primes.Tests.WholeEnd
import Lean.Util.FoldConsts
import Lean.Elab.Command

open Lean

/-! Check the proof path from the arithmetic test to the common cutoff.
Only constants from the modules on that path are expanded here. -/
run_cmd do
  let env ← getEnv
  let mods := #[`RH.Primes.Tests.WholeEnd, `RH.Bounds.PrimePowers.Schedule.WholeEndUpper,
    `RH.Bounds.PrimePowers.Readout.SingleShared, `RH.Bounds.PrimePowers.Readout.SinglePlan,
    `RH.Bounds.PrimePowers.Readout.BinaryShared, `RH.Bounds.PrimePowers.Readout.SingleIncome,
    `RH.Bounds.PrimePowers.Readout.SingleLines, `RH.Bounds.PrimePowers.Readout.SingleSensor,
    `RH.Bounds.PrimePowers.Sector.SectorLow, `RH.Bounds.PrimePowers.Low.BinarySensorDepthScale,
    `RH.Digits.Labels.SingleBand, `RH.Digits.Labels.BinaryAnglesAll]
  let mut seen : NameSet := {}
  let mut queue := #[`UniformDigits.Whole.checked_at]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    if !mods.contains env.header.moduleNames[idx.toNat]! then continue
    let some c := env.find? n | throwError "unavailable {n}"
    let mut deps := c.type.getUsedConstantsAsSet
    if let some b := c.value? (allowOpaque := true) then
      deps := deps.union b.getUsedConstantsAsSet
    for k in deps do
      if k == `sorryAx then throwError "hole in {n}"
      queue := queue.push k
  for n in [`UniformDigits.Whole.End.Single.no_initial,
      `UniformDigits.Whole.End.Single.shared, `UniformDigits.Whole.End.Single.row_count,
      `UniformDigits.Whole.End.Single.interval_count, `UniformDigits.Whole.End.Single.plan,
      `UniformDigits.Whole.End.Single.lines, `UniformDigits.Whole.End.Single.first,
      `UniformDigits.Whole.End.Single.at_sensor, `UniformDigits.Whole.End.Single.left,
      `UniformDigits.BinaryAngles.signal_count, `UniformDigits.BinaryAngles.bottom_left,
      `UniformDigits.BinaryAngles.bottom_card, `UniformDigits.BinomialRead.shared,
      `UniformDigits.BinomialRead.Intervals.validCut,
      `Certified.RationalRead.LocalBound.FiniteDemand.by_signal,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.BinarySensorDepth.log_room] do
    unless seen.contains n do throwError "unreached {n}"
    logInfo m!"reachable {n}"
  for n in [`UniformDigits.Whole.End.Simple.upper, `UniformDigits.Whole.End.Simple.row_count,
      `UniformDigits.Whole.End.Simple.shared,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness.BinaryExtract.Ticket.Poly.shared,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.BinarySensorDepth.Ready.lowOK,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.BinarySensorDepth.layer,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.LowOK,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.Low.budget,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness.BinaryExtract.Ticket.Dense.Narrow,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness.BinaryExtract.Ticket.Dense.lower_band,
      `OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness.BinaryExtract.Ticket.Dense.broad] do
    if env.contains n then throwError "old declaration still present {n}"

#print axioms UniformDigits.Whole.checked_at
#print axioms UniformDigits.Whole.End.Single.shared
