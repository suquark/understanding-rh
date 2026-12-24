import Tests.Support.BinaryOutput
import RH.RampMainSingle
import RH.RampWitness
import Lean.Util.FoldConsts

open Lean
open OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open UniformDigits.BinomialRead

/- Traverse the actual proof bodies of the arithmetic and analytic endpoints,
including opaque declarations. The first theorem still assumes the lower
bound, so only the remaining four must also construct that bound. -/
example : Disk.Binary.IntegerCriterion := RampSingleBand.checked
example : RiemannHypothesis := RampSingleBand.from_binary_tables
example (v : UniformDigits.OneParameters.Input) (n : ℕ) :
    UniformDigits.BinaryFanPaid.budget v n =
      n * (32 * (v.m:ℝ) + (v.m:ℝ)^10) * (v.e * Real.log 2) := rfl

open OAI.NumberTheory.ExtendedRiemannHypothesis
example : outputSite = (1/16:ℝ) • axis := rfl
-- Each auxiliary signal uses a single arithmetic row per interval,
-- regardless of its bit count. Each output bit uses a single mask.
open NumberField in
example {ι L : Type} [Fintype ι] (A : ι → Intervals) (x : ι → L → ℤ) :
    Fintype.card (inputs A x).I = ∑ i, (A i).B.card := by
  change Fintype.card (Σ i, (A i).Key) = _
  simp only [Fintype.card_sigma, Intervals.Key,Fintype.card_coe,Primes.Band.card]
example {ι : Type} (A : ι → Intervals) (n w : ℕ) (r : Fin n) (j : Fin w) :
    Fintype.card (Rows.Keys A n w (.inr (r,j))) = 1 := by
  change Fintype.card Unit = 1
  exact Fintype.card_unit
example {ι : Type} [Fintype ι] (A : ι → Intervals) (n w : ℕ) :
    Fintype.card (Rows.Index A n w) = (∑ i, (A i).e * (A i).B.card) + n*w := by
  change Fintype.card (Σ i, Rows.Keys A n w i) = _
  rw [Fintype.card_sigma (α := Rows.Keys A n w), Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [Rows.Keys,Intervals.Key,Primes.Band.card]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (A i).e * (A i).B.intervals.card =
      ∑ _ : Fin (A i).e, (A i).B.intervals.card by simp]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe _)

#print axioms UniformDigits.Whole.End.Single.interval_count
#print axioms UniformDigits.Whole.End.Single.row_count

-- At the target slope 1/16 the two inequalities meet on the
-- closed interval [s/12,s/4]. Positivity has one strict endpoint.
example (H : ℕ) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) :
    let t := (outputMask H).profile P
    let s := RampBand.seed H
    (P 0/16 ≤ t ↔ s/12 ≤ P 0 ∧ P 0 ≤ s/4) ∧
      (0 < t ↔ s/16 < P 0) := by
  dsimp only
  rw [outputMask_apply,le_min_iff,lt_min_iff]
  have hp := RampBand.seed_pos H
  constructor
  · constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]
  · constructor
    · rintro ⟨a,_⟩
      linarith only [a]
    · intro a
      constructor <;> linarith only [a,hp]
example (N : ℕ) :
    (Cell.hull {UniformDigits.Whole.xMinus N, axis}).width -
      (Cell.hull {UniformDigits.Whole.xMinus N, outputSite}).width ≤ 15/32 :=
  UniformDigits.Whole.complete_width N

set_option maxHeartbeats 140000000 in
run_cmd do
  let env ← getEnv
  let pre := `OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness.BinaryExtract
  let retired := [`Request.HeldBill,`Request.billed_of_fits,`Request.signal,
    `complete_bit,`quote_cover,`Ticket.Chart.owed,`Ticket.Chart.fullRead,
    `Ticket.Chart.poly_joint,`Ticket.Poly.supplement,`Ticket.Poly.known,`Ticket.Poly.split]
  -- The decision and the witnesses share endpoint comparisons. Every
  -- root must use the exact failure length, including the equality with
  -- the measure after removing the single possible left endpoint.
  let exactGaps := [
    ``Disk.Binary.endpoint, ``Disk.Binary.endpoint_cast, ``Disk.Binary.endpoint_mark,
    ``Disk.Binary.marks, ``Disk.Binary.mem_selected, ``Disk.Binary.rationalPrimes,
    ``Disk.Binary.rationalPrimes_ok, ``Disk.Binary.passAt, ``Disk.Binary.passAt_iff,
    ``Disk.Binary.cutMarks, ``Disk.Binary.gaps, ``Disk.Binary.mem_gaps, ``Disk.Binary.gaps_sep,
    ``Disk.Binary.gaps_card, ``Disk.Binary.gaps_cover, ``Disk.Binary.lower_mark,
    ``Disk.Binary.upper_mark, ``Disk.Binary.mark_cut, ``Disk.Binary.marks_card,
    ``Disk.Binary.raw_marks_card, ``Disk.Binary.selected_on_gap_of,
    ``Disk.Binary.selected_on_gap, ``Disk.Binary.failed, ``Disk.Binary.mem_failed,
    ``Disk.Binary.failed_bounds, ``Disk.Binary.failed_sep, ``Disk.Binary.failed_clear,
    ``Disk.Binary.failed_count, ``Disk.Binary.failed_pos, ``Disk.Binary.logGap,
    ``Disk.Binary.logGap_iff, ``Disk.Binary.bad_sdiff, ``Disk.Binary.bad_length,
    ``Disk.Binary.failedRatio, ``Disk.Binary.failedRatio_pos, ``Disk.Binary.failedRatio_log,
    ``Disk.Binary.belowPow, ``Disk.Binary.belowPow_ok, ``Disk.Binary.checkShift,
    ``Disk.Binary.checkShift_iff, ``Disk.Binary.shifts, ``Disk.Binary.shifts_valid,
    ``Disk.Binary.shifts_all, ``Disk.Binary.checkScale, ``Disk.Binary.checkScale_iff,
    ``Disk.Binary.short_window]
  -- One tent per exact failed interval. The second read uses the
  -- retained middle interval of that tent at all nearby scan points.
  let gaps := [
    ``Disk.Binary.Intervals.count_le_cube, ``Disk.Binary.Intervals.count_le, ``Disk.Binary.failed_nonempty,
    ``Disk.Binary.failed_upper, ``Disk.Binary.Intervals.full, ``RampWindow.Wide.gapTable,
    ``RampWindow.Wide.gapBand, ``RampWindow.Wide.gap_print, ``RampWindow.Wide.gap_record,
    ``RampWindow.Wide.gap_card, ``RampWindow.Wide.gap_length, ``RampWindow.Wide.gap_mass,
    ``RampWindow.Wide.gap_initial, ``Disk.Binary.Intervals.regular, ``Disk.Binary.Sensor.beta_lt,
    ``Disk.Binary.Sensor.center_beta, ``Disk.Binary.Intervals.printedBand,
    ``Disk.Binary.Sensor.inside, ``Disk.Binary.Sensor.keptBand,
    ``Disk.Binary.Sensor.keptBand_card, ``Disk.Binary.Sensor.keptBand_length,
    ``Disk.Binary.Sensor.keptBand_mem, ``Disk.Binary.Sensor.keptBand_old,
    ``RampTicket.readRatio_le]
  -- The stopping test is an integer prefix scan. Its soundness
  -- controls every open interval used in the two mass estimates.
  let mass := [
    ``RampWindow.Wide.M, ``RampWindow.Wide.M_large, ``RampWindow.Wide.offset,
    ``RampWindow.Wide.depth, ``RampWindow.Wide.unit, ``RampWindow.Wide.left,
    ``RampWindow.Wide.right, ``RampWindow.Wide.fits, ``RampWindow.Wide.left_eq,
    ``RampWindow.Wide.right_eq, ``RampWindow.Wide.block, ``RampWindow.Wide.mem_block,
    ``RampWindow.Wide.between, ``RampWindow.Wide.mem_between, ``RampWindow.Wide.Passed,
    ``RampWindow.Wide.keep, ``RampWindow.Wide.keep_nonneg, ``RampWindow.Wide.primeProduct,
    ``RampWindow.Wide.checkCell, ``RampWindow.Wide.checkCell_iff, ``RampWindow.Wide.row,
    ``RampWindow.Wide.scan, ``RampWindow.Wide.test, ``RampWindow.Wide.test_iff, ``RampWindow.Wide.sound,
    ``RampWindow.Wide.stops, ``RampWindow.Wide.succeeds, ``RampWindow.Wide.spacing,
    ``RampWindow.Wide.spacing_spec, ``RampWindow.Wide.scale_x, ``RampWindow.Wide.scan_mass,
    ``UniformDigits.OneBox.Layout.narrow, ``RampWindow.Wide.scan_loss, ``RampWindow.Wide.scan_price,
    ``RampSingleBand.stepOfGaps, ``RampTicket.readRatio, ``RampTicket.readRatio_gt,
    ``RampTicket.tolerance_step]
  let rows := [
    ``Disk.Binary.Sensor.first_window,
    ``Disk.Binary.Sensor.first_back_strong, ``Disk.Binary.Sensor.first_back,
    ``Disk.Binary.Sensor.span_le, ``Disk.Binary.Initial.range, ``Disk.Binary.Initial.fixed,
    ``Disk.Binary.Initial.card, ``RampGeo.paired, ``RampTicket.Step.boost,
    ``RampTicket.Step.old_read, ``RampTicket.Step.separate, ``RampTicket.Step.mass,
    ``RampTicket.Step.table, ``RampTicket.Step.certified, ``RampTicket.Step.ticket,
    ``RampGeo.launch, ``RampSingleBand.terminal_reserve, ``RampSingleBand.terminal_ratio,
    ``RampSingleBand.arithmetic_rows, ``RampSingleBand.install_binomial, ``RampTicket.stage]
  -- The same binomial values are read at the two prices. Check
  -- the translated polynomial, the local masks and the paired sector.
  let digits := [
    ``UniformDigits.BinomialRead.poly, ``UniformDigits.BinomialRead.poly_zero, ``UniformDigits.BinomialRead.poly_degree, ``UniformDigits.BinomialRead.eval_poly, ``UniformDigits.BinomialRead.split, ``UniformDigits.BinomialRead.digit, ``UniformDigits.BinomialRead.lucas, ``UniformDigits.BinomialRead.digit_mod,
    ``UniformDigits.BinomialRead.column, ``UniformDigits.BinomialRead.assemble, ``UniformDigits.BinomialRead.all_low, ``UniformDigits.BinomialRead.letters, ``UniformDigits.BinomialRead.mask_map, ``UniformDigits.BinomialRead.Columns.truncated, ``UniformDigits.BinomialRead.Columns.output_copy,
    ``UniformDigits.BinomialRead.power_at, ``UniformDigits.BinomialRead.head_at, ``UniformDigits.BinomialRead.tail_at, ``UniformDigits.BinomialRead.split_taps, ``UniformDigits.BinomialRead.from_sensor, ``UniformDigits.BinomialRead.of_sensor, ``UniformDigits.BinomialRead.read_mask,
    ``UniformDigits.BinomialRead.measured_eq, ``UniformDigits.BinomialRead.use_aux, ``UniformDigits.BinomialRead.use_output, ``UniformDigits.BinomialRead.paid, ``UniformDigits.BinomialRead.Columns.compare, ``UniformDigits.BinomialRead.Columns.convolution, ``UniformDigits.BinomialRead.Columns.Compatible.single,
    ``UniformDigits.BinomialRead.same_sector, ``UniformDigits.BinomialRead.expand_bose, ``UniformDigits.BinomialRead.Columns.grade_id, ``UniformDigits.BinomialRead.center_costs, ``UniformDigits.BinomialRead.high_list, ``UniformDigits.BinomialRead.low_list, ``UniformDigits.BinomialRead.incompatible]
  let intervals := [
    ``UniformDigits.BinomialRead.Intervals.front, ``UniformDigits.BinomialRead.Intervals.back, ``UniformDigits.BinomialRead.Intervals.neighbor, ``UniformDigits.BinomialRead.Intervals.joined, ``UniformDigits.BinomialRead.Intervals.lengths,
    ``UniformDigits.BinomialRead.Intervals.inside, ``UniformDigits.BinomialRead.Intervals.cost, ``UniformDigits.BinomialRead.Intervals.single, ``UniformDigits.BinomialRead.Intervals.excess, ``UniformDigits.BinomialRead.Intervals.gap,
    ``UniformDigits.BinomialRead.Intervals.credit, ``UniformDigits.BinomialRead.Wire.auxiliary, ``UniformDigits.BinomialRead.Intervals.cap, ``UniformDigits.BinomialRead.Intervals.limit,
    ``UniformDigits.BinomialRead.Columns.kernel_pure, ``UniformDigits.BinomialRead.Columns.price, ``UniformDigits.BinomialRead.Rows.reserve_le,
    ``UniformDigits.BinomialRead.outputMask, ``UniformDigits.BinomialRead.output_wire, ``UniformDigits.BinomialRead.Intervals.bit_wire, ``UniformDigits.BinomialRead.Translation.reader, ``UniformDigits.BinomialRead.ramp_room, ``UniformDigits.BinomialRead.ramp_fit, ``UniformDigits.BinomialRead.ramp,
    ``UniformDigits.BinomialRead.Rows.mask, ``UniformDigits.BinomialRead.Rows.signal, ``UniformDigits.BinomialRead.Rows.number, ``UniformDigits.BinomialRead.Rows.fit, ``UniformDigits.BinomialRead.Rows.install, ``UniformDigits.BinomialRead.Rows.sweep,
    ``UniformDigits.BinomialRead.Rows.read_price, ``UniformDigits.BinomialRead.Rows.total_diff, ``UniformDigits.BinomialRead.Rows.full_eq, ``UniformDigits.BinomialRead.Rows.targets]
  let base := exactGaps ++ gaps ++ mass ++ rows ++ digits ++ intervals ++ [
    ``UniformDigits.Whole.End.Single.no_initial, ``UniformDigits.Whole.End.Single.lines,
    ``UniformDigits.Whole.End.Single.shared, ``UniformDigits.Whole.End.Single.charge,
    ``UniformDigits.Whole.End.Single.recovery, ``UniformDigits.Whole.End.Single.excess,
    ``UniformDigits.Whole.End.Single.row_count, ``UniformDigits.Whole.End.Single.interval_count,
    ``UniformDigits.Whole.End.Single.plan, ``UniformDigits.Whole.End.Single.first,
    ``UniformDigits.Whole.End.Single.at_sensor, ``UniformDigits.Whole.End.Single.nearby,
    ``UniformDigits.Whole.End.x, ``UniformDigits.Whole.End.x_left, ``UniformDigits.BinaryView.signal_left,
    ``UniformDigits.BinaryAngles.signal_count, ``UniformDigits.BinaryAngles.bottom_card,
    ``UniformDigits.BinaryAngles.bottom_covers, ``UniformDigits.BinaryAngles.bottom_ratio,
    ``UniformDigits.BinaryRead.speed, ``UniformDigits.BinaryFanPaid.budget,
    ``UniformDigits.Weight.Holds.strip_of_band, ``UniformDigits.BinomialRead.shared,
    ``UniformDigits.BinomialRead.initial, ``UniformDigits.BinaryAngles.bottom_fundamental,
    ``UniformDigits.BinaryAngles.bottom_top, ``RampTicket.slack,
    ``OAI.NumberTheory.ExtendedRiemannHypothesis.outputSite]
  -- Reject a retired module even when no theorem below calls it.
  let oldModules := #[
    `RH.Digits.Labels.OneBand,
    `RH.Bounds.PrimePowers.Sensors.WideMargin,
    `RH.Coefficients.Sectors.HeatLayers,
    `RH.Bounds.PrimePowers.Low.BinarySensorDepthLayers,
    `RH.Bounds.PrimePowers.Sensors.LogInterval,
    `RH.Digits.Assembly.WholeTransfer,
    `RH.Digits.Assembly.WholeTransferLabels,
    `RH.Digits.Assembly.WholeTransferTable,
    `RH.Digits.Arithmetic.RatBlock,
    `RH.Digits.Comparison.LowSignal,
    `RH.Digits.Labels.BinaryAnglesBase,
    `RH.Bounds.PrimePowers.Low.WholeEndLow,
    `RH.Bounds.PrimePowers.Readout.DenseFit,
    `RH.Bounds.PrimePowers.Readout.DenseLoadRadius,
    `RH.Bounds.PrimePowers.Readout.DenseOutput,
    `RH.Bounds.PrimePowers.Readout.TicketBand,
    `RH.Bounds.PrimePowers.Readout.TicketBudget,
    `RH.Bounds.PrimePowers.Readout.TicketCover,
    `RH.Bounds.PrimePowers.Readout.TicketFirst,
    `RH.Bounds.PrimePowers.Readout.TicketGrid,
    `RH.Bounds.PrimePowers.Readout.TicketPiece,
    `RH.Bounds.PrimePowers.Readout.TicketShift,
    `RH.Bounds.PrimePowers.Readout.WholeEndGrid,
    `RH.Bounds.PrimePowers.Schedule.RampMainDirect,
    `RH.Bounds.PrimePowers.Sensors.RampTicketCover,
    `RH.Digits.Recovery.BinaryExtractAll,
    `RH.Digits.Recovery.BinaryExtractBlock,
    `RH.Digits.Recovery.BinaryExtractPoly,
    `RH.Digits.Carries.WholePrior,
    `RH.Digits.Recovery.BinaryExtractRead,
    `RH.Digits.Recovery.BinaryExtractRef,
    `RH.Digits.Recovery.BinaryListsMatch,
    `RH.Digits.Recovery.BinaryListsSigns,
    `RH.Digits.Recovery.RampReadGrid,
    `RH.Digits.Recovery.TicketBit,
    `RH.Digits.Recovery.TicketQuote,
    `RH.Digits.Recovery.TicketScan,
    `RH.Digits.Recovery.Witt.BinaryWitt,
    `RH.Digits.Recovery.Witt.BinaryWittBase,
    `RH.Digits.Recovery.Witt.BinaryWittCoefficients,
    `RH.Digits.Recovery.Witt.BinaryWittFormula,
    `RH.Digits.Recovery.Witt.BinaryWittMatrix,
    `RH.Digits.Recovery.Witt.BinaryWittProduct,
    `RH.Digits.Recovery.Witt.BinaryWittReduction,
    `RH.Digits.Recovery.Witt.Delta,
    `RH.Digits.Recovery.Witt.DeltaWeight,
    `RH.Prices.Places.Columns.OffsetArithmetic]
  for mod in oldModules do
    if env.header.moduleNames.contains mod then throwError "unexpected old module {mod}"
  for root in [``UniformDigits.Whole.checked_at, ``RampSingleBand.checked,
      ``Disk.Binary.shifted_prime_bins, ``Disk.Binary.ordinary_prime_bins,
      ``RampSingleBand.from_binary_tables] do
    let lower := if root == ``UniformDigits.Whole.checked_at then [] else
      [``UniformDigits.Whole.RawDepth.tables,
        ``UniformDigits.Whole.selected_reads,
        ``UniformDigits.Whole.endpoint,
        ``ShareTransfer.pair_sep,
        ``Probes.Rows.mix_views,
        ``Probes.Rows.scale_views,
        ``UniformDigits.Whole.Paid.reduce_center, ``UniformDigits.Whole.copy_price,
        ``UniformDigits.Whole.Paid.lift_upper, ``UniformDigits.Whole.Paid.lift_mirror,
        ``UniformDigits.Whole.Paid.pair_charge, ``UniformDigits.BinaryInitial.Paid.pair,
        ``UniformDigits.Whole.twoCopies_lower, ``UniformDigits.Whole.twoCopies_upper,
        ``UniformDigits.Whole.splitHeight, ``UniformDigits.Whole.Endpoint.cert_pull,
        ``UniformDigits.Whole.held_upperBit, ``UniformDigits.Whole.carry_update,
        ``UniformDigits.Whole.cut, ``UniformDigits.Whole.append_bit,
        ``UniformDigits.Whole.adjustment_free, ``UniformDigits.Whole.stage_right,
        ``UniformDigits.Whole.bit_of_total, ``UniformDigits.Whole.digit_cut,
        ``UniformDigits.Whole.read_price, ``UniformDigits.Whole.decode_U,
        ``UniformDigits.Whole.read_all, ``UniformDigits.Whole.middle_held,
        ``UniformDigits.Whole.k_parts, ``UniformDigits.Whole.quotientLow_range,
        ``UniformDigits.Whole.carryCode_range, ``UniformDigits.Whole.upper_reserve_paper,
        ``UniformDigits.Whole.digit_bound,
        ``UniformDigits.Whole.Endpoint.cert_carry,
        ``ShareTransfer.images,
        ``ShareTransfer.known,
        ``ShareTransfer.convex,
        ``Certified.Watch.Direct.exposure,
        ``ShareTransfer.carry,
        ``ShareTransfer.injection_lower,
        ``BinaryExplicit.DirectList.row_price,
        ``BinaryExplicit.DirectList.translate_res,
        ``BinaryExplicit.DirectList.one_list,
        ``UniformDigits.Whole.Endpoint.at_one,
        ``UniformDigits.Whole.Endpoint.compare_scaled,
        ``UniformDigits.Whole.from_bits, ``UniformDigits.Weight.Holds.read_residue,
        ``UniformDigits.Whole.checked_at, ``UniformDigits.OneHold.binary_pad_cover, ``UniformDigits.Whole.complete_width]
    let other := [``UniformDigits.Weight.Program.run,``UniformDigits.Weight.Table.rawTerms,
        ``UniformDigits.Weight.Table.stageInput,``UniformDigits.Weight.Table.rawView,
        ``UniformDigits.Weight.Table.rawMore,``UniformDigits.Weight.Holds.read_residue,
        ``UniformDigits.Weight.Holds.strip_of_band,``UniformDigits.Whole.from_bits,
        ``UniformDigits.Whole.Tag.pair_of_band, ``Rows.full_eq, ``Rows.targets,
        ``UniformDigits.BinaryFanPaid.pads, ``UniformDigits.BinaryFanPaid.inputs,
        ``UniformDigits.BinaryFanPaid.left_subset, ``UniformDigits.BinaryFanPaid.right_subset,
        ``UniformDigits.BinaryFanPaid.total_speed, ``UniformDigits.BinaryInitial.Extends.pull,
        ``UniformDigits.BinaryView.retain, ``UniformDigits.BinaryView.omitted_packet,
        ``UniformDigits.BinaryView.missing_held, ``UniformDigits.Whole.read_raw,
        ``UniformDigits.OnePeriod.block_ok,``UniformDigits.OnePeriod.wire_at_height,``BinaryExplicit.Comm.direct,``BinaryExplicit.Comm.single,``RampTerminal.schedule,``RampTerminal.active]
    -- checkScale_iff and bad_length are already needed to prove the
    -- integer decision. Only its consumers may invoke checkScale_sound.
    let consumer := [``Disk.Binary.checkScale_sound]
    let search := [
      ``Disk.Binary.representative, ``Disk.Binary.probePoints, ``Disk.Binary.firstTrue,
      ``Disk.Binary.firstTrue_iff, ``Disk.Binary.firstWitness, ``Disk.Binary.firstWitness_iff,
      ``Disk.Binary.firstWitness_spec, ``Disk.Binary.firstWitness_none, ``Disk.Binary.binWitness,
      ``Disk.Binary.binWitness_none, ``Disk.Binary.binFailures, ``Disk.Binary.binFailures_length,
      ``Disk.Binary.binAnswers, ``Disk.Binary.binAnswers_get, ``Disk.Binary.binAnswers_count,
      ``Disk.Binary.fraction_of_failures, ``Disk.Binary.binWitness_good,
      ``Disk.Binary.all_selected, ``Disk.Binary.requestedJ, ``Disk.Binary.requestedA,
      ``Disk.Binary.requested_start, ``Disk.Binary.explicitPower, ``Disk.Binary.explicitX,
      ``Disk.Binary.explicitAnswers, ``Disk.Binary.explicit_prime_bins]
    let poles := [
      ``Disk.Binary.smooth_window, ``Disk.Binary.moment_pass, ``Disk.Binary.moment_vector,
      ``Disk.Binary.jointSample, ``Disk.Binary.jointSample_ok, ``Disk.Binary.degree_block_at,
      ``Disk.Binary.degree_turn, ``Disk.Binary.blockSize, ``Disk.Binary.blockSize_room,
      ``Disk.Binary.blockSize_large, ``Disk.Binary.BlockAt, ``Disk.Binary.pole_bound_samples,
      ``Disk.Binary.pole_bound_block, ``Disk.Binary.blocks_of_integer, ``Disk.cut_deriv,
      ``Disk.atom_tilt, ``Disk.win_at, ``Disk.tail,
      ``Disk.PrimePoles.phase_formula, ``Disk.PrimePoles.Pair.oscillation, ``Disk.PrimePoles.translated_bound,
      ``Disk.Binary.integer_pole_bound,
      ``Disk.PrimeRadius.split_correction, ``Disk.PrimeRadius.continued_series,
      ``Disk.PrimeRadius.radius_of_clear, ``Disk.PrimeRadius.radius_upper,
      ``Disk.PrimeRadius.radius_witness, ``Disk.PrimeRadius.distance_formula,
      ``Disk.PrimeRadius.radius_distance, ``Disk.Binary.radius_bound, ``Disk.Binary.rh_of_integer]
    let conditional := root == ``UniformDigits.Whole.checked_at
    let arithmetic := conditional || root == ``RampSingleBand.checked
    let witness := [``Disk.Binary.shifted_prime_bins, ``Disk.Binary.ordinary_prime_bins].contains root
    let rh := root == ``RampSingleBand.from_binary_tables
    let cofinal := [``RampSingleBand.checked, ``Disk.Binary.IntegerCriterion]
    let required := (base ++ lower ++
      (if conditional then [] else ``RampSingleBand.checked_at :: other) ++
      (if arithmetic then [] else consumer) ++
      (if witness then search else []) ++ (if rh then poles else []) ++
      (if rh || root == ``RampSingleBand.checked then cofinal else []) ++
      (if root == ``Disk.Binary.ordinary_prime_bins then
        [``Disk.Binary.explicit_unshifted, ``Disk.Binary.unshifted_cells] else [])).eraseDups
    let mut seen : NameSet := {}
    let mut axioms : NameSet := {}
    let mut stack := #[root]
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      if seen.contains n then continue
      if (`RampWindow).isPrefixOf n && !(`RampWindow.Wide).isPrefixOf n then
        throwError "{root} still uses a retired grid or block declaration {n}"
      if [pre, `OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness.BinaryWitt,
          `UniformDigits.DigitDelta, `UniformDigits.DigitDeltaWeight,
          `UniformDigits.Whole.End.Simple].any (·.isPrefixOf n) then
        throwError "{root} uses an old row or digit proof {n}"
      seen := seen.insert n
      let some d := env.find? n | throwError "missing declaration {n}"
      if d.isUnsafe || d.isPartial then throwError "non-total {n}"
      match d with
      | .axiomInfo _ =>
        unless [`propext, `Classical.choice, `Quot.sound].contains n do
          throwError "unexpected axiom {n}"
        axioms := axioms.insert n
      | .thmInfo _ | .opaqueInfo _ | .defnInfo _ =>
        if (d.value? (allowOpaque := true)).isNone then throwError "missing body {n}"
      | _ => Pure.pure ()
      if d.type.isConstOf `RiemannHypothesis && n != root then
        throwError "{root} uses a previously proved RH theorem {n}"
      for m in d.getUsedConstantsAsSet.toList do
        unless seen.contains m do stack := stack.push m
    if arithmetic && consumer.any seen.contains then
      throwError "{root} depends on the consumer of the integer decision"
    if !witness && search.any seen.contains then
      throwError "{root} depends on the rational witness search"
    if !rh && poles.any seen.contains then
      throwError "{root} depends on the analytic passage to poles"
    if (conditional || witness) && cofinal.any seen.contains then
      throwError "{root} uses an eventual bound instead of the fixed exponent"
    if conditional && seen.contains ``UniformDigits.Whole.from_bits then
      throwError "{root} uses the lower bound it should take as an argument"
    if root != ``Disk.Binary.ordinary_prime_bins &&
        [``Disk.Binary.explicit_unshifted, ``Disk.Binary.unshifted_cells].any seen.contains then
      throwError "{root} uses the unshifted specialization"
    for n in [`RampBand.firstFrom, `RampBand.firstFrom_spec,
        `RampSingleBand.from_passed, `RampSingleBand.stepOfRows] do
      if seen.contains n then throwError "{root} still depends on {n}"
    if seen.contains `UniformDigits.Whole.End.encode then throwError "assignment encoding entered the calculation"
    let missing := required.filter (fun name => !seen.contains name)
    unless missing.isEmpty do throwError "{root} does not use {missing}"
    for name in retired ++ [`Ticket.CellData.pad, `Ticket.CellData.poly, `Ticket.CellData.tent] do
      if seen.contains (pre ++ name) then throwError "{root} still uses {name}"
    for unused in [`Disk.Binary.Mix.weighted_length, `Disk.Binary.moments_length_at, `Disk.Binary.common_shifts,
        `Disk.Binary.peak_group_at, `Disk.Binary.phaseShift, `Disk.Binary.phase_pick,
        `Disk.Binary.pole_bound_frequent, `Disk.Binary.peaks_of_integer, `Disk.Binary.PeakAt,
        `Disk.Binary.FrequentPeakBound, `Disk.Binary.window, `Disk.Binary.bad_iff,
        `Disk.atom_add, `Disk.add_cut, `Disk.mass,
        `Disk.two_sides, `Disk.log_small, `Disk.tail_exp,
        `UniformDigits.BinaryFanPaid.seed_le,
        `UniformDigits.Whole.Paid.lift_initial,
        `UniformDigits.Whole.Paid.liftDiff,
        `UniformDigits.Whole.reading,
        `UniformDigits.Whole.read_end,
        `UniformDigits.Whole.priorView,
        `UniformDigits.Whole.prior_price,
        `UniformDigits.BinaryInitial.Paid.initial,
        `UniformDigits.BinaryInitial.Adjoin,
        `UniformDigits.BinaryInitial.Adjoin.join,
        `UniformDigits.BinaryInitial.extends_iff,
        `UniformDigits.BinaryInitial.closed_upper,
        `UniformDigits.BinaryInitial.integer_upper,
        `UniformDigits.BinaryInitial.fan_upper,
        `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice.maskCost,
        `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice.maskCost_nonneg,
        `ShareTransfer.read_price, `UniformDigits.Whole.Endpoint.shares_free, `UniformDigits.Whole.Endpoint.cert_read,
        `UniformDigits.Whole.Endpoint.wall_read, `UniformDigits.Whole.Paid.initial,
        `UniformDigits.Whole.Paid.mirror, `UniformDigits.Whole.C, `UniformDigits.Whole.combine,
        `UniformDigits.Whole.transfer, `UniformDigits.Whole.pair_transfer,
        `UniformDigits.Whole.written_sum, `UniformDigits.Whole.reduceLabels,
        `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice.pair_width,
        `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice.shares_zero,
        `RampSingleBand.install_direct, `RampSingleBand.terminal_price,
        `UniformDigits.BinaryAngles.speed, `Disk.Binary.Sensor.period_full, `RampTicket.extract, `UniformDigits.Whole.End.base_speed,
        `UniformDigits.Whole.Endpoint.at_speed, `UniformDigits.Whole.Endpoint.speed,
        `ShareTransfer.earlier, `OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice.earlier_mask,
        `Disk.Binary.Initial.length, `Disk.Binary.Sensor.center_lower,
        `Disk.Binary.Sensor.center_upper, `Disk.Binary.Sensor.first_kept_length,
        `Disk.Binary.Sensor.keep_bounds,
        `Disk.Binary.Sensor.symmetric_log, `RampBand.fixed, `RampBand.fixed_apart,
        `RampBand.retained, `RampBand.retained_mem, `RampSingleBand.blocks_ready,
        `RampSingleBand.separate, `RampWindow.Covers, `RampWindow.M_eq, `RampWindow.budgets,
        `RampWindow.counts_tight, `RampWindow.fixed_budget, `RampWindow.length_budget,
        `RampWindow.ranges, `RampWindow.transfer, `RampWindow.whole_cells,
        `RampWindow.wide_reserve,
        `Disk.Binary.grid_mark, `Disk.Binary.gap_ratio, `Disk.Binary.integerCriterion_iff,
        `UniformDigits.Whole.short_window, `RampSingleBand.bad_ready, `RampWindow.Blocks.initial_of_bad,
        `Disk.Binary.initial_of_bad, `Disk.Binary.Intervals.initialTable,
        `Disk.Binary.Intervals.band, `RampBand.retained_length, `RampBand.Reserve,
        `Disk.Binary.Sensor.first_length, `RampSingleBand.spacing, `RampSingleBand.stops, `RampSingleBand.test,
        `RampSingleBand.scan, `RampSingleBand.from_test, `RampSingleBand.fixed_mass,
        `Disk.Binary.Sensor.sampleTest, `Disk.Binary.Sensor.accepts, `RampBand.Rich,
        `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.rational_band,
        `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart.samples,
        `UniformDigits.OneHold.speed, `UniformDigits.OneHold.pad_cover,
        `UniformDigits.OneBox.Layout.speed, `UniformDigits.OneBand.Signal.V,
        `OAI.NumberTheory.ExtendedRiemannHypothesis.finalSite, `Disk.Binary.Sensor.frozen, `RampTicket.top,
        `UniformDigits.Tape.Program.run,`UniformDigits.BinaryCompute.banks,
        `UniformDigits.BinaryCompute.Pair.D,`UniformDigits.BinaryCompute.rawTerms,
        `UniformDigits.BinaryCompute.Raw,`UniformDigits.BinaryView.rawView,
        `UniformDigits.BinaryView.rawMore,`UniformDigits.Tape.Holds.read_error,
        `UniformDigits.Tape.Holds.strip_of_band] do
      if seen.contains unused then throwError "{root} still uses {unused}"
    if seen.contains `OAI.NumberTheory.ExtendedRiemannHypothesis.BinarySensorDepth.Source.speed then
      throwError "{root} still requires a lower speed bound on Source"
    if root != ``RampSingleBand.from_binary_tables && seen.contains `RiemannHypothesis then
      throwError "{root} uses the RH proposition"
    let oldV := seen.contains `UniformDigits.OneBand.Signal.V
    logInfo m!"{root}: {seen.size} declarations including libraries, {required.length} required declarations, axioms {axioms.toList}, Signal.V {oldV}"
