module
public import RH.Prices.Places.Sensors.SectorProfile
import all RH.Bounds.PrimePowers.Sensors.ProductFormula

/-! For the reference cost, only the order of the two clauses matters.
A common translation cancels from the reference profile. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation
open Certified.RationalRead.LocalBound.FiniteDemand
open Tent

namespace RampMass

lemma dummy_lower (a : Tent) (c z : ℝ) : (a.lower c).mask.dummy z = a.mask.dummy z := by
  have eq : (a.lower c).mask.dummyProfile = a.mask.dummyProfile := by
    ext P
    rw [dummy_formula, dummy_formula, f_lower, g_lower]
    change max _ _ - (a.row.lower (max c 0)) (P 0) = _
    rw [Line.lower_apply, max_sub_sub_right]
    ring
  unfold Mask.dummy
  rw [eq]

/-- The common displacement pays for all powers. The row and the
other descending lines are lowered by no more than this displacement. -/
lemma prepaid (a : Tent) {p q r : ℝ} (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hqp : q ≤ p) (x : ℝ) :
    (a.lower (r+p)).W x ≤ (a.damp r p q).W x := by
  obtain ⟨f,g⟩ := drops (s:=a) r (hq.trans hqp) hq hqp x
  have h := min_le_min f g
  rw [min_add_add_right, max_eq_left hr] at h
  rw [W_lower, max_eq_left (add_nonneg hr (hq.trans hqp))]
  exact sub_le_iff_le_add.mpr h

end RampMass
end
