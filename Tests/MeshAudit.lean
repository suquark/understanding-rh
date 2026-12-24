import RH.RampMainSingle
import RH.RampWitness
import Lean.Util.FoldConsts
import Lean.Elab.Command

open Lean Lean.Elab.Command

run_cmd do
  let env ← getEnv
  for n in [`BinaryExchange.slopes,
      `BinaryExchange.slopes_nonneg,
      `BinaryExchange.total,
      `BinaryExchange.total_nonneg,
      `BinaryExchange.line_move,
      `BinaryExchange.move,
      `RampSingleBand.install_direct, `RampTicket.auxiliary, `RampSingleBand.stepOfRows, `RampWindow.centers_read, `RampWindow.rowShift] do
    if env.contains n then throwError "retired declaration still imported {n}"
    logInfo m!"absent {n}"
  for origin in [``RampSingleBand.checked_at,
      ``RampSingleBand.checked,
      ``RampSingleBand.from_binary_tables,
      ``Disk.Binary.shifted_prime_bins,
      ``Disk.Binary.ordinary_prime_bins] do
    let mut seen : NameSet := {}
    let mut queue := #[origin]
    let mut i := 0
    while i < queue.size do
      let n := queue[i]!
      i := i + 1
      if seen.contains n then continue
      seen := seen.insert n
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx.toNat]!
      if [`Lean,`Std,`Mathlib,`Init,`Batteries,`Qq,`Aesop].contains mod.getRoot then continue
      let some c := env.find? n | throwError "unavailable {n}"
      let mut deps := c.type.getUsedConstantsAsSet
      if let some b := c.value? (allowOpaque := true) then
        deps := deps.union b.getUsedConstantsAsSet
      for k in deps do
        if k == `sorryAx then throwError "hole in {n}"
        queue := queue.push k
    logInfo m!"checked {origin}"
    let check (n : Name) (want : Bool) : CommandElabM Unit := do
      unless seen.contains n == want do throwError "unexpected dependency {origin} -> {n}"
      logInfo m!"  reachable {want}  {n}"
    for n in [``RampSingleBand.stepOfGaps,
      ``RampTicket.Step.ticket,
      ``RampTicket.Step.table,
      ``RampTicket.tolerance_step,
      ``Disk.Binary.Sensor.keptBand_length,
      ``Disk.Binary.Sensor.keptBand_old,
      ``RampSingleBand.checked_at,
      ``RampSingleBand.install_binomial,
      ``RampSingleBand.arithmetic_rows,
      ``UniformDigits.BinomialRead.Rows.fit,
      ``UniformDigits.BinomialRead.Rows.install,
      ``UniformDigits.BinomialRead.Rows.sweep,
      ``UniformDigits.BinaryAngles.bottom_ratio, ``UniformDigits.Whole.End.Single.nearby,
      ``RampWindow.Wide.scan_price,
      ``RampWindow.Wide.scale_x,
      ``RampWindow.Wide.gap_initial,
      ``Disk.Binary.failed_upper,
      ``RampTicket.readRatio_le,
      ``RampWindow.Wide.sound,
      ``RampWindow.Wide.gap_print,
      ``RampWindow.Wide.spacing_spec,
      ``RampWindow.Wide.stops,
      ``Disk.Binary.checkScale_iff,
      ``Disk.Binary.failed,
      ``Disk.Binary.failedRatio,
      ``Disk.Binary.gaps,
      ``Disk.Binary.passAt] do check n true
    for n in [`BinaryExchange.slopes,
      `BinaryExchange.slopes_nonneg,
      `BinaryExchange.total,
      `BinaryExchange.total_nonneg,
      `BinaryExchange.line_move,
      `BinaryExchange.move,
      `RampSingleBand.install_direct, `RampTicket.auxiliary, `RampSingleBand.stepOfRows, `RampWindow.centers_read, `RampWindow.rowShift] do check n false
    if origin != ``RampSingleBand.from_binary_tables then
      check ``RampSingleBand.from_binary_tables false
    if origin == ``Disk.Binary.shifted_prime_bins || origin == ``Disk.Binary.ordinary_prime_bins then
      check ``Disk.Binary.firstWitness true

#print axioms RampSingleBand.checked_at
#print axioms RampSingleBand.checked
#print axioms RampSingleBand.from_binary_tables
#print axioms Disk.Binary.shifted_prime_bins
#print axioms Disk.Binary.ordinary_prime_bins
#print axioms RampSingleBand.stepOfGaps
#print axioms RampTicket.Step.ticket
#print axioms RampTicket.Step.table
#print axioms RampTicket.tolerance_step
#print axioms Disk.Binary.Sensor.keptBand_length
#print axioms Disk.Binary.Sensor.keptBand_old
