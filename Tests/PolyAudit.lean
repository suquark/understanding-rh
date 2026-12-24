import RH.Bounds.PrimePowers.Readout.BinaryReadPrice
import Tests.Support.Comparison
import RH.Bounds.PrimePowers.Transfer.TermHot
import RH.Bounds.PrimePowers.Balance.UnitedJointScore
import RH.Bounds.PrimePowers.Schedule.TermRelay
import RH.Digits.Correction.BinaryReadCost
import RH.Digits.Recovery.BinomialPrice
import RH.Digits.Recovery.PaymentEnd
import RH.Digits.Residues.Propagation.DemandRowCompletion
import RH.Digits.Residues.Propagation.UMix
import Lean.Util.FoldConsts
open OAI.NumberTheory.ExtendedRiemannHypothesis

-- Concrete coefficient identities at both interfaces.
example {R L X : Type} [CommRing R] (T : Bose R L X) (t : ℝ)
    (l : L) (d : Graded.Deg X T.I) :
    (T.graded t).coeff l d = (T.powers d.2 l).coeff d.1 := rfl

example {K X Y : Type} [CommSemiring K]
    (p : MvPolynomial (X ⊕ Y) K) (d : X →₀ ℕ) (e : Y →₀ ℕ) :
    p.coeff (d.sumElim e) = ((Slices.collectRight p).coeff e).coeff d :=
  Slices.coeff_flat p d e

#check Bose.graded
#check PriceDescent.Window.Family.readout
#check Score.Pays
#check Bose.shift_table
#check Score.Box.grid_paid
#print axioms Bose.graded_map_coeff
#print axioms Bose.fire_increment
#print axioms Score.Box.system_price
#print axioms RampTags.direct_background
#print axioms RampTerminal.relay
#print axioms RampGeo.Split.original_eq
#print axioms UniformDigits.BinaryRead.Available.both_sides
#print axioms UniformDigits.BinaryRead.Available.by_order
#print axioms UniformDigits.BinomialRead.compare
#print axioms UniformDigits.BinomialRead.Rows.read_price
#print axioms UniformDigits.BinomialRead.incompatible
#print axioms Probes.Rows.completion
#print axioms Probes.Rows.mix_views
#print axioms UniformDigits.BinomialRead.measured_eq
#print axioms UniformDigits.BinomialRead.high_list
#print axioms UniformDigits.BinomialRead.low_list

open Lean in
set_option maxHeartbeats 70000000 in
run_cmd do
  let env ← getEnv
  let p := `OAI.NumberTheory.ExtendedRiemannHypothesis
  let retired := [`RH.Coefficients.Bose.Weight,`RH.Coefficients.Exchange.SeriesBlocks,
    `RH.Coefficients.Phase.Phase,`RH.Coefficients.Score.RawSeries,
    `RH.Coefficients.Payments.SectorWeighted,`RH.Coefficients.Payments.SectorWeightRules,
    `RH.Geometry.Sharing.Bounds.PaperBoseEquiv,`RH.Geometry.Sharing.Models.PaperReindex]
  for m in retired do
    if env.header.moduleNames.contains m then throwError "retained module {m}"
  for n in [`BoseWeight,`Bose.Paper.WRead,`Bose.hotGrid,`Bose.hotEntry,
      `Bose.weighted_shift_table,`Bose.plainSeries,`LocalData.image,`Bose.reader_equiv,
      `Bose.Paper.weight_lower,`Bose.Paper.weight_upper,`Bose.Paper.weight_free] do
    if env.contains (p ++ n) then throwError "unexpected constant {p ++ n}"
  logInfo m!"All {retired.length} retired source modules are absent."
  let uses := env.header.moduleNames.filter fun m => m.toString.contains "PowerSeries"
  logInfo m!"External modules with PowerSeries in their names: {uses.size}."
  let roots : Array (Name × List Name) := #[
    (``RampTags.direct_background,
      [``Bose.Paper.finite_upper,``Bose.Paper.finite_lower,``Bose.Paper.finite_free,
       ``Bose.fire_increment,``Bose.fire_face,``Bose.plain_face,``Bose.fire_shift,
       ``Bose.shift_table,``Bose.table_of_embed,``Slices.coeff_flat,``Slices.collectRight,
       ``Score.Box.system_price,``Score.Box.grid_price,``Score.Box.grid_paid,
       ``Score.Box.grid_zero,``PowerProjection.read_dvd,
       ``PowerProjection.read_shift,
       ``PowerProjection.read_payable,
       ``PowerProjection.shifted_payable,
       ``PowerProjection.power_eq,
       ``PowerProjection.row_eq,
       ``PowerProjection.power_both,
       ``PowerProjection.row_both,
       ``PowerProjection.undo,
       ``PowerProjection.J_zero,``Score.Pays.rename,``Signal.atLabel,``Bose.graded]),
    (``UniformDigits.BinomialRead.Rows.read_price,
      [``Bose.Paper.finite_lower,``UniformDigits.BinomialRead.Columns.compare,
       ``UniformDigits.BinomialRead.Columns.output_copy,``PriceDescent.Window.Family.local_copy,``Bose.graded]),
    (``Probes.Rows.completion,
      [``UniformDigits.BinomialRead.Columns.Fits.copy,``UniformDigits.BinomialRead.Columns.omit_rows,``Bose.fire_tap,``Bose.fire_increment]),
    (``UniformDigits.BinaryRead.Available.both_sides,
      [``UniformDigits.Straight.segment_sum,``UniformDigits.Straight.at_left,``UniformDigits.Line.deduct]),
    (``UniformDigits.BinaryRead.Available.by_order,
      [``UniformDigits.Straight.along_order,``UniformDigits.Straight.left_term,``UniformDigits.Line.partial_sum]),
    (``RampTerminal.relay, [``Bose.graded]),
    (``UniformDigits.BinomialRead.incompatible,[``Bose.graded])]
  for (entry,required) in roots do
    let mut todo := #[entry]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      if [`sorryAx,`RiemannHypothesis].contains n || (`PowerSeries).isPrefixOf n ||
          (`MvPowerSeries).isPrefixOf n then throwError "unexpected dependency {n}"
      let some idx := env.getModuleIdxFor? n | continue
      let owner := env.header.moduleNames[idx.toNat]!
      unless (`RH).isPrefixOf owner do continue
      seen := seen.insert n
      let some d := env.find? n | throwError "missing declaration {n}"
      if d.isUnsafe || d.isPartial then throwError "unsafe declaration {n}"
      let mut deps := d.type.getUsedConstantsAsSet
      match d with
      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
        let some v := d.value? (allowOpaque := true) | throwError "no proof body {n}"
        deps := deps.union v.getUsedConstantsAsSet
      | _ => _root_.Pure.pure ()
      for dep in deps do
        unless seen.contains dep do todo := todo.push dep
    for n in required do
      unless seen.contains n do throwError "failed reach at {entry} to {n}"
    logInfo m!"{entry} reaches {seen.size} RH declarations and all {required.length} requested links"
