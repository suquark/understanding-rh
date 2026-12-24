import RH.RampMainSingle
import RH.RampWitness
import Lean.Util.FoldConsts

open Lean
open Disk.Binary

example : RiemannHypothesis := RampSingleBand.from_binary_tables
#print axioms Disk.Binary.Intervals.regular
#print axioms Disk.Binary.cellHit_unique
#print axioms Disk.Binary.Mix.cover
#print axioms RampWindow.Wide.gap_initial
#print axioms RampSingleBand.from_binary_tables
#print axioms Disk.Binary.shifted_prime_bins
#print axioms Disk.Binary.ordinary_prime_bins

set_option maxHeartbeats 160000000 in
run_cmd do
  let env ← getEnv
  for n in [`RH.Primes.Intervals.DilationHit, `RH.Primes.Rounding.BandLift, `RH.Primes.Rounding.Mesh] do
    if env.header.moduleNames.contains n then throwError "unexpected import {n}"
  let rh := ``RampSingleBand.from_binary_tables
  for root in [rh, ``Disk.Binary.shifted_prime_bins, ``Disk.Binary.ordinary_prime_bins] do
    let mut seen : NameSet := {}
    let mut axioms : NameSet := {}
    let mut stack := #[root]
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some d := env.find? n | throwError "missing declaration {n}"
      if d.isUnsafe || d.isPartial then throwError "non-total declaration {n}"
      match d with
      | .axiomInfo _ =>
        unless [`propext, `Classical.choice, `Quot.sound].contains n do
          throwError "unexpected axiom {n}"
        axioms := axioms.insert n
      | .thmInfo _ | .opaqueInfo _ | .defnInfo _ =>
        if (d.value? (allowOpaque := true)).isNone then throwError "missing body {n}"
      | _ => pure ()
      if d.type.isConstOf `RiemannHypothesis && n != root then
        throwError "{root} uses a previous RH theorem {n}"
      for dep in d.getUsedConstantsAsSet.toList do
        unless seen.contains dep do stack := stack.push dep
    if root != rh && seen.contains `RiemannHypothesis then
      throwError "{root} references the RH proposition"
    for dep in [`RampWindow.Wide.gap_initial,`Disk.Binary.checkScale,`Disk.Binary.Intervals.regular] do
      unless seen.contains dep do throwError "missing entry {dep}"
    for dep in [`Disk.Binary.cell_order,`Disk.Binary.cell_cover,`Disk.Binary.Intervals.printedBand] do
        unless seen.contains dep do throwError "missing cell dependency {dep}"
    logInfo m!"{root} traversed {seen.size} constants, axioms {axioms.toList}"
