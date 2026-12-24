import RH.Primes.Tests.WholeEnd
import Lean.Util.FoldConsts

/-! Inspect the body (not just the type) of each specified declaration.
Use only the local overlay objects. This module supplies no proof. -/

open Lean Disk.Binary Disk.Binary.Sensor RampWindow.Wide
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open private RampWindow.Wide.cell_mass RampWindow.Wide.single RampWindow.Wide.run
  RampWindow.Wide.doubling RampWindow.Wide.Span.join from RH.Primes.Search.WideSound
open private RampWindow.Wide.eventually_cell from RH.Primes.Search.WideStop
run_cmd do
  let env ← getEnv
  let plan := [
    (``UniformDigits.Whole.checked_at, [``gap_initial, ``Intervals.count_le_cube, ``UniformDigits.Whole.End.Single.no_initial,
      ``RampSingleBand.stepOfGaps, ``spacing_spec]),
    (``gap_initial, [``Intervals.regular, ``gap_mass, ``gap_record, ``gap_length, ``gap_card,
      ``gap_print, ``failed_upper, ``inside]),
    (``gap_print, [``gapTable, ``Restart.liftPair]),
    (``gapTable, [``failed]),
    (``gap_length, [``bad_length]),
    (``gap_mass, [``Intervals.full, ``failed_clear, ``mem_failed, ``pass_iff]),
    (``failed_upper, [``failed_nonempty]),
    (``keptBand_old, [``RampTicket.readRatio_le, ``RampTicket.readRatio_gt]),
    (``UniformDigits.Whole.End.Single.at_sensor, [``UniformDigits.BinaryAngles.bottom_covers,
      ``UniformDigits.Whole.End.Single.nearby]),
    (``UniformDigits.BinaryAngles.bottom_covers, [``UniformDigits.OneBox.Layout.narrow]),
    (``RampSingleBand.stepOfGaps, [``keptBand, ``RampTicket.Step.mk]),
    (``scan_price, [``scan_loss]),
    (``scan_mass, [``scale_x, ``left_eq, ``right_eq]),
    (``scale_x, [``between]),
    (``sound, [``test_iff, ``RampWindow.Wide.run, ``RampWindow.Wide.doubling]),
    (``RampWindow.Wide.doubling, [``RampWindow.Wide.run, ``RampWindow.Wide.single]),
    (``RampWindow.Wide.run, [``RampWindow.Wide.Span.join]),
    (``RampWindow.Wide.single, [``RampWindow.Wide.cell_mass]),
    (``RampWindow.Wide.cell_mass, [``checkCell_iff]),
    (``test, [``scan, ``M, ``unit, ``depth]),
    (``scan, [``row]),
    (``row, [``checkCell]),
    (``checkCell, [``primeProduct]),
    (``primeProduct, [``block]),
    (``stops, [``RampWindow.Wide.eventually_cell]),
    (``RampWindow.Wide.eventually_cell, [``checkCell_iff]),
    (``RampWindow.Wide.succeeds, [``stops]),
    (``spacing_spec, [``sound, ``RampWindow.Wide.succeeds])]
  let mut count : Nat := 0
  for (root, children) in plan do
    let some c := env.find? root | throwError "missing declaration {root}"
    let some body := c.value? (allowOpaque := true) | throwError "missing body {root}"
    let deps := body.getUsedConstantsAsSet
    for n in children do
      unless deps.contains n do throwError "body of {root} lacks direct reference to {n}"
      count := count + 1
      logInfo m!"{root} -> {n}"
  logInfo m!"Verified {count} direct references in {plan.length} bodies."
  -- Lean lifts some proof fields out of a definition. Validate both
  -- edges, requiring all listed children in the very same generated
  -- proof. Do not descend through any other project declaration.
  let nested := [
    (``RampSingleBand.stepOfGaps, "_proof_", [``keptBand_old]),
    (``RampSingleBand.stepOfGaps, "_proof_", [``keptBand_length, ``keptBand_card,
      ``scan_mass, ``scan_price, ``Intervals.count_le]),
    (``RampWindow.Wide.single, "_simp_", [``mem_between]),
    (``RampWindow.Wide.single, "_simp_", [``mem_block]),
    (``stops, "_simp_", [``test_iff]),
    (``scale_x, "_simp_", [``mem_between])]
  for (root, stem, children) in nested do
    let some c := env.find? root | throwError "missing declaration {root}"
    let some body := c.value? (allowOpaque := true) | throwError "missing body {root}"
    let mut found := false
    for aux in body.getUsedConstantsAsSet do
      unless aux.toString.startsWith (root.toString ++ "." ++ stem) do continue
      let some helper := env.find? aux | throwError "missing auxiliary {aux}"
      let some proof := helper.value? (allowOpaque := true) | throwError "missing body {aux}"
      let deps := proof.getUsedConstantsAsSet
      if children.all deps.contains then
        logInfo m!"{root} -> {aux} -> {children}"
        found := true
        break
    unless found do throwError "{root} lacks a generated proof for {children}"
  logInfo m!"Verified {nested.length} generated proof paths."
