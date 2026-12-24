import RH.Prices.Derivation.OpenData
import RH.Prices.Height.Weights
import RH.Prices.Height.Reserve
import RH.Prices.WireGrid.Direct.DirectFunding
import RH.Prices.WireGrid.Direct.DirectSale
import Lean.Util.FoldConsts
import Lean.Elab.Command

open Lean
open OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

/-! Verify the route from the stock theorem through the actual row inventory,
the binary masks, and the coordinate estimate in the new proof. Check the
integer exit and the costs for denominator clearing and binary wires separately. -/
run_cmd do
  let env ← getEnv
  let h := `OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
  let mods := #[`RH.Prices.Height.Local, `RH.Prices.Height.Masks,
    `RH.Prices.Height.Span, `RH.Prices.Height.Powers, `RH.Prices.Height.Expansion, `RH.Prices.Height.GradedSums,
    `RH.Prices.Height.Weights, `RH.Prices.Height.Reserve, `RH.Prices.WireGrid.Direct.DirectBase,
    `RH.Prices.WireGrid.Direct.DirectFunding, `RH.Prices.WireGrid.Direct.DirectSale,
    `RH.Prices.WireGrid.Direct.DirectRows, `RH.Prices.Derivation.OpenData]
  let routes := [
    (h ++ `stock, [h ++ `inventory, h ++ `inventory.legal, h ++ `kernel_pure,
      h ++ `cash_at, h ++ `PowerBound.explicit_restriction, h ++ `kernel_binary,
      h ++ `fits_act_ordinary, h ++ `act_binary_entry, h ++ `local_masks,
      h ++ `Basis.expand, h ++ `GradedSum.norm, h ++ `GradedSum.collect, h ++ `term_count, h ++ `LocalBound.prod]),
    (h ++ `SpanBound.exit, [h ++ `LocalExpansion.retained_exit, h ++ `row_product_zero]),
    (h ++ `GradedSum.norm, [h ++ `RowBound.add, h ++ `LocalBound.prod, h ++ `LocalBound.comap]),
    (`FiniteStock.Direct.reserve, [h ++ `Reserve.arch, h ++ `Reserve.raw_cost]),
    (`FiniteStock.Direct.of_bit, [`FiniteStock.Direct.plain, h ++ `LocalBound]),
    (`FiniteStock.Direct.of_reserve, [`FiniteStock.Direct.reserve, h ++ `Reserve.raw_cost]),
    (`FiniteStock.Direct.sale_tap, [h ++ `Basis.graded, `FiniteStock.Direct.coefficient, `FiniteStock.Direct.TermFee.join])]
  for (root, expected) in routes do
    let mut q := #[root]
    let mut seen : NameSet := {}
    let mut i := 0
    while i < q.size do
      let n := q[i]!
      i := i+1
      if seen.contains n then continue
      seen := seen.insert n
      let some idx := env.getModuleIdxFor? n | continue
      if !mods.contains env.header.moduleNames[idx.toNat]! then continue
      let some d := env.find? n | throwError "missing declaration {n}"
      let mut deps := d.type.getUsedConstantsAsSet
      if let some b := d.value? (allowOpaque := true) then
        deps := deps.union b.getUsedConstantsAsSet
      for k in deps do
        if k == `sorryAx then throwError "hole in {n}"
        q := q.push k
    for n in expected do
      unless seen.contains n do throwError "{root} does not reach {n}"
      logInfo m!"{root} reaches {n}"
  for short in [`tintList, `twoSigns, `nextDigit, `rowDigits, `SignRows, `SignExpansion,
      `word_signs, `SourceSign, `MaskedSign, `SignIndex, `rowWeight, `groupedSigns, `selectedSign,
      `Columns.stack, `Rows.read, `benign_explicit, `benign_power, `legRate] do
    if env.contains (h ++ short) then throwError "old declaration {short} still present"
  for old in [`RH.Prices.Height.Signs, `RH.Prices.Height.RowDigits] do
    if env.header.moduleNames.contains old then throwError "old module {old} still imported"
    logInfo m!"absent {old}"

#print axioms act_binary_entry
#print axioms PowerBound.explicit_restriction
#print axioms stock
#print axioms SpanBound.exit
#print axioms FiniteStock.Direct.reserve
#print axioms FiniteStock.Direct.of_bit
#print axioms FiniteStock.Direct.sale_tap
#print axioms GradedSum.norm
#print axioms GradedSum.collect
