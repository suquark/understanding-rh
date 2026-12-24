import Supplement.Counting.SquareRepeat
import RH.Tensor.Regroup.Failure
import RH.Tensor.Planar.PatchFinish
import Lean.Util.FoldConsts

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Diagonal Crossing
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height Square Square.Repeat

/-! Verify both descriptions of the obstruction, with the same list cap
and the same height. The main proof uses the signed theorem at every length. -/
#check obstruction
#print axioms obstruction
#check TensorBlocks.Side.multiple
#check all_lengths
#check all_lengths_signed
#check never_passes
#print axioms TensorBlocks.Side.multiple
#print axioms all_lengths
#print axioms all_lengths_signed
#print axioms never_passes

open Lean in
set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let mut queue := #[``all_lengths_signed]
  let mut seen : NameSet := {}
  while !queue.isEmpty do
    let n := queue.back!
    queue := queue.pop
    if seen.contains n then continue
    if n == `sorryAx then throwError "incomplete proof"
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`RH).isPrefixOf mod || [`Supplement.Counting.SquareCounts,`Supplement.Counting.SquareRepeat].contains mod do continue
    seen := seen.insert n
    let some info := env.find? n | throwError "missing {n}"
    if info.isPartial || info.isUnsafe then throwError "unexpected dependency {n}"
    for dep in info.getUsedConstantsAsSet do
      unless seen.contains dep do queue := queue.push dep
  for n in [``all_lengths,``no_length_iff_collision,``determines_iff,``Counts.multisets_iff,
      ``inputNoLength,``Grammar.Mark.failures,``TensorBlocks.Side.multiple,``TensorBlocks.Side.join,
      ``TensorBlocks.Side.from_failures,``TensorBlocks.repeat_products,``TensorBlocks.sparse,
      ``TensorBlocks.parts,``Square.failure_on,``Square.layer_of_test,
      ``Patch.Polygon.Spot.cover,``Patch.Polygon.straighten,
      ``Patch.boundary_division,``Patch.narrow_terms,``Dual.finite_division,
      ``TensorBlocks.finite_lift,``MeshFourier.endpoints,``MeshFourier.nonnegative_total] do
    unless seen.contains n do throwError "unreached {n}"
    logInfo m!"reached {n}"
  for n in [`RiemannHypothesis,`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis] do
    if seen.contains n then throwError "unexpected proof dependency {n}"
  logInfo m!"Checked {seen.size} reachable project declarations."
