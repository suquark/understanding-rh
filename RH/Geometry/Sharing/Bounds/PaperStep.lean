module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Sharing.Models.PaperTriangle
public import RH.Prices.Station.TrialAffine

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real
open scoped Classical
namespace Certified.Watch
variable {K : Type} [Field K] (Z : Kit K)

namespace Width

theorem trial_reading : Reading (trial Z) where
  res := trial_res Z
  mul := trial_mul Z
  wire a b U _ _ _ hd := trial_wire Z a b U hd

  mix x f g a b ha hb hs _ pos := by
    have ln : 0 < log 2 := log_pos (by norm_num)
    filter_upwards [trial_blend Z x f g ha hb hs.le (mul_pos pos ln)] with p hp
    apply le_of_mul_le_mul_right _ ln
    rw [add_mul,add_mul,mul_assoc,mul_assoc]
    exact hp

end Width
end Certified.Watch
end
