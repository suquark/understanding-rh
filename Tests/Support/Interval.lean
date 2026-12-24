-- Modified for the binary construction. See NOTICE.
import RH.Primes.Tests.BinaryEndInteger

/-! The interval formulation of the test at every sufficiently large scale. -/

noncomputable section
open Filter Real MeasureTheory
namespace Disk.Binary

def Arithmetic : Prop :=
  ∀ J : ℕ, 100000 ≤ J → ∀ᶠ t : ℕ in atTop, ∀ e : Fin (C J t) → ℤ,
    (∀ i, -(t:ℤ) ≤ e i ∧ e i < t) → volume (bad J t e) < ENNReal.ofReal cap

theorem integerCriterion_iff : IntegerCriterion ↔ Arithmetic := by
  unfold IntegerCriterion Arithmetic
  simp_rw [checkScale_iff]

end Disk.Binary
