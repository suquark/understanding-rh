import RH.RampMainSingle
import RH.RampWitness
import Lean.Util.FoldConsts

open Lean
open Disk.Binary

example : RiemannHypothesis := RampSingleBand.from_binary_tables

#print axioms BinaryUpper.first_bound
#print axioms RampSingleBand.terminal_reserve
#print axioms RampSingleBand.terminal_ratio
#print axioms RampSingleBand.arithmetic_rows
#print axioms RampSingleBand.install_binomial
#print axioms UniformDigits.BinomialRead.Rows.install
#print axioms RampSingleBand.checked
#print axioms RampSingleBand.checked_at
#print axioms RampSingleBand.from_binary_tables
#print axioms Disk.Binary.shifted_prime_bins
#print axioms Disk.Binary.ordinary_prime_bins

set_option maxHeartbeats 120000000 in
run_cmd do
  let env ← getEnv
  let lists := System.FilePath.mk "tools"
  let required := (← IO.FS.lines (lists / "used.txt")).map String.toName
  let blocked := (← IO.FS.lines (lists / "excluded.txt")).map String.toName
  let rh := ``RampSingleBand.from_binary_tables
  for root in [rh, ``RampSingleBand.checked, ``RampSingleBand.checked_at,
       ``Disk.Binary.shifted_prime_bins, ``Disk.Binary.ordinary_prime_bins] do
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
    if root == rh then
      let missing := required.filter (fun n => !seen.contains n)
      unless missing.isEmpty do throwError "missing required entries {missing}"
      logInfo m!"{required.size} required declarations reached"
    else if seen.contains `RiemannHypothesis then
      throwError "{root} references the RH proposition"
    let stale := blocked.filter (fun n => seen.contains n)
    unless stale.isEmpty do throwError "forbidden dependencies {stale}"
    for dep in [``BinaryUpper.first_bound, ``RampSingleBand.terminal_reserve,
        ``RampSingleBand.terminal_ratio, ``RampSingleBand.arithmetic_rows,
        ``RampTerminal.schedule, ``RampSingleBand.install_binomial,
        ``UniformDigits.BinomialRead.Rows.install, ``UniformDigits.BinomialRead.ramp,
        ``UniformDigits.Whole.End.Single.no_initial, ``UniformDigits.Whole.End.Single.charge,
        ``UniformDigits.Whole.End.Single.recovery, ``UniformDigits.BinomialRead.incompatible] do
      unless seen.contains dep do throwError "missing payment dependency {dep}"
    logInfo m!"{root}, {blocked.size} exclusions, {seen.size} constants, {axioms.toList}"
  for (payer,source) in [(``RampSingleBand.terminal_reserve,``BinaryUpper.first_bound),
      (``RampSingleBand.arithmetic_rows,``RampSingleBand.terminal_reserve),
      (``RampSingleBand.arithmetic_rows,``RampSingleBand.terminal_ratio),
      (``RampSingleBand.arithmetic_rows,``RampTerminal.schedule),
      (``RampSingleBand.install_binomial,``RampSingleBand.arithmetic_rows),
      (``RampSingleBand.install_binomial,``UniformDigits.BinomialRead.ramp),
      (``UniformDigits.BinomialRead.Rows.install,``RampSingleBand.install_binomial),
      (``UniformDigits.Whole.End.Single.no_initial,``UniformDigits.BinomialRead.Rows.install),
      (``UniformDigits.Whole.End.Single.no_initial,``UniformDigits.BinomialRead.incompatible)] do
    let some d := env.find? payer | throwError "missing proof {payer}"
    let some body := d.value? (allowOpaque := true) | throwError "missing body {payer}"
    unless body.getUsedConstantsAsSet.contains source do
      throwError "no direct use of {source} in {payer}"
    logInfo m!"{payer} uses {source} directly"
