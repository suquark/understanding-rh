module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Repeat.Multiples
import RH.Tensor.Regroup.Failure

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor Diagonal WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel

private theorem denom_pos (n : ℕ) : 0 < branchDenom n := Nat.succ_pos _

public def baseD : ℕ := branchDenom (4 * Separator.cutCap (12 * 2^(cutSize+1)))
public def baseR : ℕ := needed cutSize

private theorem baseD_pos : 0 < baseD := denom_pos _
private theorem at_scale : TensorPrice.Square.Failures baseD baseR := Grammar.Mark.failures

public theorem inputD_pos : 0 < 4 * baseD := Nat.mul_pos (by decide : 0 < 4) baseD_pos

/-- The constants are fixed before n. The list and the vanishing
functional use precisely the bounds in the four-site theorem. -/
public theorem inputNoLength (n : ℕ) (hn : 0 < n) :
    ¬ TensorBlocks.Side.Passes (4*baseD) (TensorBlocks.Side.rate baseD baseR+TensorBlocks.Side.rate baseD baseR+8) n :=
  TensorBlocks.Side.never (D:=baseD) (R:=baseR) (n:=n) baseD_pos at_scale hn

public theorem inputFailures : TensorPrice.Square.Failures (4*baseD) (TensorBlocks.Side.rate baseD baseR) :=
  TensorBlocks.Side.on_multiples (D:=4*baseD) (R:=TensorBlocks.Side.rate baseD baseR) inputD_pos inputNoLength

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
