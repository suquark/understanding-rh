import RH.Digits.Splitting.BinaryBoundGeometry
import RH.Digits.Splitting.BinaryBoundCosts
import RH.Digits.Parameters.BinaryChoiceScale

/-! A split along opposite tips has small excess price when the
square of the tip length is the label multiplier. -/

namespace UniformDigits.BinaryBound
open BinaryCompute BinaryChoice
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell)
open scoped Classical
noncomputable section

variable {T T₀ l Z E Q : ℕ} {u : Plane}

theorem tips_pay (S : Finset Plane) (hu : u ≠ 0) {L M₀ : ℕ}
    (h4 : 4 ≤ Q) (hl : L = Q ^ 14) (hsq : L ^ 2 = M₀)
    (hz : Z ≤ Q) (he : 0 < E) (heq : E ≤ Q)
    (ht₀ : 0 < T₀) (hcap : T₀ ≤ 2 ^ Q) (ht : 0 < T) (htop : T ≤ 3 * T₀ * M₀) :
    let A := tips L Z u
    let B := tips L Z (-u)
    let M := 2 * T * M₀
    (Cell.hull (S ∪ A)).width * Real.log M +
      ((Cell.hull (S ∪ B)).width - (Cell.hull S).width) * Real.log ((M : ℝ) + 2 * T) ≤
      (Cell.hull ((S ∪ A) ∪ B)).width * Real.log M + 1 / (E : ℝ) / 4 := by
  have hpos : 0 < Q := by omega
  have hl' : 0 < (L : ℝ) := Nat.cast_pos.mpr (hl.symm ▸ pow_pos hpos 14)
  have hdouble : 2 * (Z : ℝ) ≤ L := by
    have h : 2 * Z ≤ Q ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) hz
    rw [hl]
    exact_mod_cast h.trans (Nat.pow_le_pow_right hpos (by decide : 2 ≤ 14))
  obtain ⟨h0,hsize,hdef⟩ := tips_bounds hu hl' (Nat.cast_nonneg Z) hdouble S
  have ha : (L : ℝ) = (Q : ℝ)^14 := by rw [hl, Nat.cast_pow]
  have hm : M₀ = Q^28 := by rw [← hsq, hl, ← pow_mul]
  rw [hm] at htop ⊢
  refine sub_le_iff_le_add'.mp (fan_pay h4 ht₀ hcap hz he heq ht htop h0 ?_ ?_)
  · rw [← ha]
    exact hsize
  · rw [← ha]
    exact hdef

end
end UniformDigits.BinaryBound
