import RH.Bounds.PrimePowers.Transfer.TermHot
import RH.Bounds.PrimePowers.Balance.TermLocalPair
import RH.Bounds.PrimePowers.Readout.BinaryReadPrice
import RH.Coefficients.Net.NetMiddle
import RH.Bounds.Cold.IceWidth
import RH.Digits.Correction.BinaryReadCost
import RH.Digits.Residues.Propagation.DemandRowCompletion
import RH.Digits.Residues.Propagation.URates
import RH.Digits.Residues.Access.CopyAt
import RH.Coefficients.Weights.FireVariable
import Lean.Elab.Command
import Lean.Util.FoldConsts

open Lean
open OAI.NumberTheory.ExtendedRiemannHypothesis

/-! The dynamic subset law must be available before the Euclidean normalization.
The established estimates then specialize at the actual two columns and at
the settled residue family. Inspect proof bodies as well as theorem types. -/
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let p := `OAI.NumberTheory.ExtendedRiemannHypothesis
  let s := `Certified.RationalRead.LocalBound.FiniteDemand
  let b := p ++ `Bose
  let c := p ++ `BoseInsertion.Cook
  let f := p ++ `PriceDescent.Window.Family
  let i := p ++ `PriceDescent.Window.Ice
  let k := p ++ `Bose.Net
  let d := `UniformDigits.BinomialRead
  let e := p ++ `Probes.Rows
  let dynamic := f ++ `subset_law
  let roots := [
    (`RampGeo.Split.local_pair, [`RampTags.direct_onTask, `RampTags.direct_with_base]),
    (dynamic, [f ++ `convexWithin, c ++ `compare_subsets, c ++ `intrinsic, c ++ `compare_selections,
      c ++ `wire_rows, b ++ `fire_model_wire_rows]),
    (`RampTags.direct_with_base, [`RampTags.direct_background, k ++ `middle, k ++ `prepare,
      k ++ `Book.read, k ++ `Board.works, k ++ `Board.combine_bound,
      k ++ `Board.Bound.joint, k ++ `Board.terminal, p ++ `Score.Box.system_price,
      `PowerProjection.read_dvd,
      `PowerProjection.read_shift,
      `PowerProjection.read_payable,
      `PowerProjection.shifted_payable,
      `PowerProjection.power_eq,
      `PowerProjection.row_eq,
      `PowerProjection.power_both,
      `PowerProjection.row_both,
      `PowerProjection.undo,
      `PowerProjection.J_zero,
      b ++ `Paper.finite_lower, b ++ `Paper.finite_free, c ++ `intrinsic,
      c ++ `compare_hinges, c ++ `compare_hinges_by, c ++ `intrinsic_fixed,
      s ++ `Probe.varying, s ++ `TrivialFamily.along, s ++ `TrivialFamily.column]),
    (s ++ `Visit.Sheet.residue, [s ++ `Visit.Sheet.family, s ++ `Probe.varying]),
    (i ++ `width_reading, [i ++ `channel, i ++ `calibrated, i ++ `flat_local, i ++ `width_eq]),
    (i ++ `copying, [`Certified.Watch.Width.exposure_of_copy, i ++ `calibrated]),
    (i ++ `exact_header, [i ++ `copying, i ++ `width_reading, `Certified.Watch.Width.gain_of_exposure,
      `Certified.Watch.Width.upper, `Certified.Watch.Width.lower]),
    (i ++ `under_masks, [b ++ `Paper.finite_lower, i ++ `calibrated]),
    (`UniformDigits.Straight.segment_sum,[`UniformDigits.Line.meet, `UniformDigits.Line.deduct,
      `UniformDigits.Line.send, `UniformDigits.Straight.at_left, `UniformDigits.Straight.at_middle,
      `UniformDigits.Line.onLine, `UniformDigits.Line.wire, `UniformDigits.Line.transmit,
      `UniformDigits.Line.telescope, `UniformDigits.Straight.edgePoint, i ++ `width_reading]),
    (e ++ `upper, [b ++ `Paper.finite_upper, i ++ `calibrated]),
    (e ++ `completion, [`ArcCost.cover_band, `ArcCost.concrete, d ++ `Columns.Fits.copy, d ++ `Columns.Fits.powers,
      d ++ `Columns.omit_rows, b ++ `fire_tap, c ++ `taps, i ++ `calibrated]),
    (d ++ `Columns.compare,[d ++ `Columns.Compatible.single,d ++ `Columns.price,
      d ++ `Columns.convolution,f ++ `graded_transform]),
    (d ++ `Columns.output_copy,[d ++ `Columns.truncated, f ++ `local_copy, d ++ `Columns.Fits.copy, b ++ `fire_tap]),
    (d ++ `Rows.read_price,[d ++ `Rows.sweep, d ++ `Rows.total_diff, d ++ `Columns.compare,
      d ++ `Columns.output_copy, b ++ `Paper.finite_lower, i ++ `calibrated])]
  for (root, expected) in roots do
    let some rootDecl := env.find? root | throwError "missing {root}"
    if rootDecl.type.getUsedConstantsAsSet.contains (f ++ `Calibrated) then
      throwError "unexpected explicit calibration at {root}"
    let mut seen : NameSet := {}
    let mut prior : NameMap Name := {}
    let mut queue := #[root]
    let mut cursor := 0
    while cursor < queue.size do
      let name := queue[cursor]!
      cursor := cursor+1
      if seen.contains name then continue
      seen := seen.insert name
      let some idx := env.getModuleIdxFor? name | continue
      let mod := env.header.moduleNames[idx.toNat]!
      unless (`RH).isPrefixOf mod do continue
      let some decl := env.find? name | throwError "unknown declaration {name}"
      let mut deps := decl.type.getUsedConstantsAsSet
      if let some body := decl.value? (allowOpaque := true) then
        deps := deps.union body.getUsedConstantsAsSet
      for dep in deps do
        if dep == `sorryAx then throwError "hole in {name}"
        if !(prior.contains dep) then prior := prior.insert dep name
        queue := queue.push dep
    for step in expected do
      unless seen.contains step do throwError "{root} does not reach {step}"
      logInfo m!"{root} reaches {step}"
    if root == `UniformDigits.Straight.segment_sum then
      for n in [b ++ `fire_tap,b ++ `fire_increment,b ++ `Paper.finite_lower,
          p ++ `finite_hinge_bounds, p ++ `quote, `ArcCost.radial_bound, e ++ `completion,
          p ++ `Marginal.maskCost_marginal_paired, i ++ `copying, i ++ `exact_header,
          i ++ `center_copies_width, `Certified.Watch.Direct.reveal_cell,
          `Certified.Watch.Width.exposure_of_copy, `PlanarPrice.pair] do
        if seen.contains n then throwError "line recovery still depends on {n}"
    if root == d ++ `Rows.read_price || root == e ++ `completion then
      for n in [f ++ `local_frob, f ++ `copy_disks, `ArcCost.trim_band, d ++ `pay_bit] do
        if seen.contains n then throwError "{root} still reaches {n}"
    if root == dynamic then
      let mut n := f ++ `Calibrated
      if seen.contains n then
        let mut path := [n]
        while n != root do
          let some parent := prior.find? n | throwError "lost path to {n}"
          n := parent
          path := n :: path
        logInfo m!"trace to definition {path}"
      for barred in [c ++ `intrinsic_fixed, b ++ `fire_model_wire, f ++ `fixedWire,
          c ++ `copy_row, c ++ `scalar_gap, `PlanarPrice.pair, `PlanarPrice.gain, `Certified.Watch.trial_label,
          `OAI.NumberTheory.Transcendence.Tensor.Flat.width] do
        if seen.contains barred then throwError "{root} uses {barred}"
        logInfo m!"{root} avoids {barred}"

#print axioms PriceDescent.Window.Family.subset_law
#print axioms RampTags.direct_with_base
#print axioms RampTags.direct_onTask
#print axioms RampGeo.Split.local_pair
#print axioms Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet.residue
#print axioms PriceDescent.Window.Ice.width_reading
#print axioms PriceDescent.Window.Ice.copying
#print axioms PriceDescent.Window.Ice.exact_header
#print axioms PriceDescent.Window.Ice.under_masks
#print axioms UniformDigits.Line.onLine
#print axioms UniformDigits.Straight.along_order
#print axioms UniformDigits.Line.meet
#print axioms UniformDigits.Straight.segment_sum
#print axioms Probes.Rows.completion
#print axioms UniformDigits.BinomialRead.Columns.compare
#print axioms UniformDigits.BinomialRead.Columns.output_copy
#print axioms UniformDigits.BinomialRead.Rows.read_price
