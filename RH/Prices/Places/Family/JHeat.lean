-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Family.JPlane
public import RH.Prices.Rules.Scale
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open Certified.Kit.LocalSheet
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {X : I → Plane}
namespace Heat
variable {a : ℝ} (uv : IsNonarchimedean v) (ha : 0 < a)

include uv ha in
theorem ultra : IsNonarchimedean (fun x => v x ^ a) := by
  intro x y
  rcases le_max_iff.mp (uv x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.nonneg _) h ha.le)
  exact le_max_of_le_right (Real.rpow_le_rpow (v.nonneg _) h ha.le)

def av : AbsoluteValue K ℝ where
  toFun x := v x ^ a
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.nonneg _) (v.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.nonneg _) _
  eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (v.nonneg _), ha.ne']
  add_le' _ _ := (ultra uv ha).add_le (fun _ => Real.rpow_nonneg (v.nonneg _) _)

lemma unheat {x : ℝ} (ht : 0 < a) (h : x ^ a ≤ 1) : x ≤ 1 :=
  le_of_not_gt fun hi => (Real.one_lt_rpow hi ht).not_ge h

lemma heated {x : K} (h : v x ≤ 1) : av uv ha x ≤ 1 :=
  Real.rpow_le_one (v.nonneg _) h ha.le

lemma log_av (x : K) : Real.log (av uv ha x) = a * Real.log (v x) := by
  change Real.log (v x ^ a) = _
  by_cases h : x = 0
  · simp [h,Real.zero_rpow ha.ne']
  exact Real.log_rpow (v.pos h) a

end Heat
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
