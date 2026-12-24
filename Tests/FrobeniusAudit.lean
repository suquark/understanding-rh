import RH.RampMainSingle
import RH.Digits.Residues.Propagation.DemandRowCompletion
import RH.Digits.Residues.Access.CopyAt
import RH.Coefficients.Weights.FireTap
import RH.Digits.Residues.Access.FrobeniusBand
import Lean.Util.FoldConsts
import Lean.Elab.Command

open Lean
/-! Follow both changed proof paths. The root is the actual ordinary
Riemann hypothesis theorem. Expand the RH modules and stop at external declarations. -/
run_cmd do
  let env ← getEnv
  let mods := #[`RH]
  let mut queue := #[`RampSingleBand.from_binary_tables]
  let mut seen : NameSet := {}
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    if !mods.any (fun m => m.isPrefixOf env.header.moduleNames[idx.toNat]!) then continue
    let some d := env.find? n | throwError "inaccessible declaration {n}"
    let mut deps := d.type.getUsedConstantsAsSet
    if let some b := d.value? (allowOpaque := true) then
      deps := deps.union b.getUsedConstantsAsSet
    for k in deps do
      if k == `sorryAx then throwError "proof hole in {n}"
      queue := queue.push k
  let proj := `OAI.NumberTheory.ExtendedRiemannHypothesis
  for n in [`RampSingleBand.checked,`UniformDigits.Whole.checked_at,
      `UniformDigits.Whole.from_bits,`UniformDigits.Whole.Endpoint.compare_scaled,
      `UniformDigits.Whole.End.Single.recovery, `UniformDigits.BinomialRead.Rows.read_price,
      `UniformDigits.BinomialRead.Rows.total_diff, `UniformDigits.BinomialRead.Rows.sweep,
      `UniformDigits.BinomialRead.Rows.fit, `UniformDigits.BinomialRead.Columns.truncated,
      `UniformDigits.BinomialRead.Columns.compare, `UniformDigits.BinomialRead.digit_mod,
      `UniformDigits.BinomialRead.split_taps, `UniformDigits.BinomialRead.Intervals.neighbor, `UniformDigits.BinomialRead.Wire.auxiliary,
      `UniformDigits.BinomialRead.Columns.Fits.copy, `UniformDigits.BinomialRead.Columns.Fits.powers,
      `UniformDigits.BinomialRead.Columns.omit_rows, `ArcCost.concrete, `ArcCost.onLine,
      `ArcCost.Axis.place, `ArcCost.Axis.lift_read, `ArcCost.Axis.halve,
      proj ++ `Probes.Rows.completion, proj ++ `Bose.Read.frob,
      proj ++ `Bose.fire_tap, `ArcCost.cover_band,
      proj ++ `BoseInsertion.Cook.spread_cost_insertion, proj ++ `BoseInsertion.Cook.taps,
      proj ++ `Bose.fire_increment, proj ++ `Bose.fire_face, proj ++ `Bose.fire_shift,
      proj ++ `PriceDescent.Window.Family.local_copy] do
    unless seen.contains n do throwError "unreached {n}"
    logInfo m!"reachable {n}"
  for n in [`ArcCost.Facets, proj ++ `PriceDescent.Window.Family.local_frob, proj ++ `PriceDescent.Window.Family.copy_disks,
      proj ++ `Bose.fire_tap_radius, proj ++ `Bose.Read.dilates, proj ++ `FrobCover,
      proj ++ `Thermal.Witness.BinaryExtract.Held.digit_step,
      proj ++ `Thermal.Witness.BinaryExtract.Ticket.Dense.fits_of,
      proj ++ `Thermal.Witness.BinaryWitt.witt_reduction,
      proj ++ `Activation.Extraction.dilation_cut, proj ++ `Primes.Band.Covers.eventually,
      proj ++ `Bose.fire_band, proj ++ `BoseInsertion.Cook.Keeps,
      proj ++ `Bose.later_clip, proj ++ `Bose.later_last,
      `ArcCost.one_band,`ArcCost.dilation,proj ++ `Bose.clipped_apply,
      proj ++ `Bose.fire_copy, proj ++ `Bose.fire_clip,
      proj ++ `BoseInsertion.Cook.taps_kept,proj ++ `Bose.fire_layers,
      proj ++ `Bose.frob_cancel,proj ++ `Bose.frob_face,proj ++ `Bose.fire_retain,
      proj ++ `Probes.Rows.batch_cover, proj ++ `Probes.Rows.finite_cover,
      proj ++ `Probes.shell_cover, proj ++ `PriceDescent.Window.Family.TapPaid,
      proj ++ `PriceDescent.Window.Family.mask_frob, proj ++ `BoseInsertion.Cook.insertion] do
    if env.contains n then throwError "obsolete declaration {n}"

#print axioms RampSingleBand.from_binary_tables
#print axioms RampSingleBand.checked
#print axioms ArcCost.cover_band
#print axioms UniformDigits.BinomialRead.Columns.Fits.copy
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows.completion
