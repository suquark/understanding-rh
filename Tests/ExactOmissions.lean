import RH.Digits.Comparison.BinaryFanPaid
import RH.Digits.Comparison.WholePaid
import Lean.Util.FoldConsts

/-! Check the two-word derivation used in the integer bound. -/
open UniformDigits

#print axioms BinaryChoice.Omitted.joint
#print axioms BinaryChoice.omitted_two
#print axioms BinaryFanPaid.two
#print axioms Whole.Paid.raw_budget

open Lean UniformDigits BinaryChoice
open OAI.NumberTheory.ExtendedRiemannHypothesis
set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let exactPath := [``BinaryFanPaid.add_missing_exact, ``BinaryInitial.Paid.copy_sum,
    ``BinaryView.missing_held, ``BinaryChoice.omitted_two, ``BinaryChoice.omitted_sum,
    ``Omitted.joint, ``BinaryChoice.external, ``BinaryChoice.exclusive]
  for (root, required, excluded) in [
      (``BinaryFanPaid.two, exactPath,
         [`UniformDigits.BinaryChoice.omitted_width_four,`UniformDigits.BinaryInitial.Paid.copy_list,
          `UniformDigits.BinaryChoice.missing_width,`UniformDigits.BinaryCompute.omitted_card])] do
    let mut pending := #[root]
    let mut seen : NameSet := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some e := env.find? n | throwError "missing declaration {n}"
      if let some i := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[i.toNat]!.toString
        if ["Init.", "Lean.", "Std.", "Mathlib.", "Batteries.", "Qq.", "Aesop."].any
            (fun pref => m.startsWith pref) then continue
      if e.isUnsafe || e.isPartial then throwError "not a total safe declaration {n}"
      for dep in e.getUsedConstantsAsSet.toList do
        unless seen.contains dep do pending := pending.push dep
    for n in required do
      unless seen.contains n do throwError "missing proof step {n}"
    for n in excluded ++ [`sorryAx,`RiemannHypothesis] do
      if seen.contains n then throwError "unexpected proof step {n}"
    let a ← Lean.collectAxioms root
    for n in a do
      unless [`propext,`Classical.choice,`Quot.sound].contains n do
        throwError "unexpected axiom {n}"
    logInfo m!"{root} reached {required.length} required steps, excluded {excluded.length+2} steps, axioms {a}."
